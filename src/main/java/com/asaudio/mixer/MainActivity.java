package com.asaudio.mixer;

import android.Manifest;
import android.app.Activity;
import android.content.ContentValues;
import android.content.Context;
import android.content.Intent;
import android.content.pm.PackageManager;
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.Paint;
import android.media.AudioAttributes;
import android.media.AudioFormat;
import android.media.AudioRecord;
import android.media.AudioTrack;
import android.media.MediaCodec;
import android.media.MediaExtractor;
import android.media.MediaFormat;
import android.media.MediaRecorder;
import android.net.Uri;
import android.os.Bundle;
import android.os.Handler;
import android.os.Looper;
import android.os.ParcelFileDescriptor;
import android.provider.MediaStore;
import android.view.Gravity;
import android.view.MotionEvent;
import android.view.View;
import android.view.WindowManager;
import android.widget.Button;
import android.widget.HorizontalScrollView;
import android.widget.LinearLayout;
import android.widget.SeekBar;
import android.widget.TextView;
import android.widget.Toast;

import java.io.BufferedOutputStream;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.OutputStream;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.ShortBuffer;
import java.text.SimpleDateFormat;
import java.util.Date;
import java.util.Locale;
import java.util.concurrent.ArrayBlockingQueue;
import java.util.concurrent.TimeUnit;

public class MainActivity extends Activity {

    static final int RATE = 48000;
    static final int FRAMES = 480;           // 10 ms
    static final int CHANNELS = 8;
    static final int REQ_MIC = 100;

    final Channel[] ch = new Channel[CHANNELS];
    volatile float masterGain = 1f;
    volatile float peakL, peakR;
    volatile boolean clip;
    volatile boolean micMonitor = false;
    volatile boolean recordMusic = true;
    volatile boolean running = true;

    final Object recLock = new Object();
    Recorder recorder;
    MicInput mic;
    Thread mixThread;

    final Handler ui = new Handler(Looper.getMainLooper());
    Button micButton, recButton;
    TextView clipView;
    Fader masterFader;

    static class Channel {
        volatile float gain = 1f, pan = 0f, peak = 0f;
        volatile boolean mute, solo, playing;
        final ArrayBlockingQueue<short[]> queue = new ArrayBlockingQueue<>(12);
        Player player;
        Uri uri;
        Button playButton;
        Fader fader;
    }

    @Override
    protected void onCreate(Bundle state) {
        super.onCreate(state);
        getWindow().addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        for (int i = 0; i < CHANNELS; i++) ch[i] = new Channel();
        buildUi();
        mixThread = new Thread(this::mixLoop, "mixer");
        mixThread.start();
        ui.post(refresh);
    }

    @Override
    protected void onDestroy() {
        running = false;
        ui.removeCallbacksAndMessages(null);
        stopMic();
        for (Channel c : ch) stopPlayer(c);
        try { mixThread.join(500); } catch (InterruptedException ignored) { }
        stopRecording();
        super.onDestroy();
    }

    // ---------------- UI ----------------

    int dp(int v) {
        return Math.round(v * getResources().getDisplayMetrics().density);
    }

    Button button(String text) {
        Button b = new Button(this);
        b.setText(text);
        b.setTextSize(11);
        b.setTextColor(Color.WHITE);
        b.setPadding(0, 0, 0, 0);
        b.setMinWidth(0);
        b.setMinimumWidth(0);
        b.setMinHeight(0);
        b.setMinimumHeight(0);
        paint(b, false, Color.GRAY);
        return b;
    }

    void paint(Button b, boolean on, int color) {
        b.setBackgroundColor(on ? color : Color.rgb(55, 60, 68));
    }

    LinearLayout.LayoutParams row(int height) {
        LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(-1, dp(height));
        p.setMargins(0, dp(2), 0, dp(2));
        return p;
    }

    LinearLayout strip(String title) {
        LinearLayout s = new LinearLayout(this);
        s.setOrientation(LinearLayout.VERTICAL);
        s.setBackgroundColor(Color.rgb(30, 33, 39));
        s.setPadding(dp(4), dp(4), dp(4), dp(4));
        TextView t = new TextView(this);
        t.setText(title);
        t.setTextColor(Color.CYAN);
        t.setGravity(Gravity.CENTER);
        s.addView(t);
        return s;
    }

    void buildUi() {
        LinearLayout root = new LinearLayout(this);
        root.setBackgroundColor(Color.rgb(15, 17, 20));

        LinearLayout strips = new LinearLayout(this);
        for (int i = 0; i < CHANNELS; i++) {
            LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(dp(86), -1);
            p.setMargins(dp(2), 0, dp(2), 0);
            strips.addView(channelStrip(i), p);
        }
        HorizontalScrollView scroll = new HorizontalScrollView(this);
        scroll.setFillViewport(true);
        scroll.addView(strips);
        root.addView(scroll, new LinearLayout.LayoutParams(0, -1, 1));

        LinearLayout master = strip("MASTER");
        recButton = button("REC");
        recButton.setOnClickListener(v -> toggleRecording());
        master.addView(recButton, row(34));

        Button musicRec = button("REK MUSIK");
        paint(musicRec, true, Color.rgb(0, 120, 90));
        musicRec.setOnClickListener(v -> {
            recordMusic = !recordMusic;
            paint(musicRec, recordMusic, Color.rgb(0, 120, 90));
        });
        master.addView(musicRec, row(30));

        clipView = new TextView(this);
        clipView.setText("CLIP");
        clipView.setGravity(Gravity.CENTER);
        clipView.setTextColor(Color.DKGRAY);
        master.addView(clipView, row(20));

        masterFader = new Fader(this, true);
        masterFader.listener = g -> masterGain = g;
        master.addView(masterFader, new LinearLayout.LayoutParams(-1, 0, 1));
        root.addView(master, new LinearLayout.LayoutParams(dp(96), -1));

        setContentView(root);
    }

    View channelStrip(int i) {
        Channel c = ch[i];
        String name = i == 0 ? "CH1 MIC" : i == 7 ? "CH8 FX" : "CH" + (i + 1);
        LinearLayout s = strip(name);

        if (i == 0) {
            micButton = button("MIC OFF");
            micButton.setOnClickListener(v -> toggleMic());
            s.addView(micButton, row(30));
            Button mon = button("MONITOR");
            mon.setOnClickListener(v -> {
                micMonitor = !micMonitor;
                paint(mon, micMonitor, Color.rgb(180, 110, 0));
            });
            s.addView(mon, row(30));
        } else {
            Button load = button("PILIH LAGU");
            load.setOnClickListener(v -> {
                Intent in = new Intent(Intent.ACTION_OPEN_DOCUMENT);
                in.addCategory(Intent.CATEGORY_OPENABLE);
                in.setType("audio/*");
                startActivityForResult(in, i);
            });
            s.addView(load, row(30));
            c.playButton = button("PLAY");
            c.playButton.setOnClickListener(v -> {
                if (c.playing) stopPlayer(c);
                else startPlayer(c);
            });
            s.addView(c.playButton, row(30));
        }

        SeekBar pan = new SeekBar(this);
        pan.setMax(100);
        pan.setProgress(50);
        pan.setOnSeekBarChangeListener(new SeekBar.OnSeekBarChangeListener() {
            @Override public void onProgressChanged(SeekBar b, int value, boolean user) {
                c.pan = Math.abs(value - 50) < 4 ? 0f : (value - 50) / 50f;
            }
            @Override public void onStartTrackingTouch(SeekBar b) { }
            @Override public void onStopTrackingTouch(SeekBar b) { }
        });
        s.addView(pan, row(26));

        LinearLayout ms = new LinearLayout(this);
        Button mute = button("M");
        Button solo = button("S");
        mute.setOnClickListener(v -> {
            c.mute = !c.mute;
            paint(mute, c.mute, Color.RED);
        });
        solo.setOnClickListener(v -> {
            c.solo = !c.solo;
            paint(solo, c.solo, Color.rgb(200, 160, 0));
        });
        ms.addView(mute, new LinearLayout.LayoutParams(0, -1, 1));
        ms.addView(solo, new LinearLayout.LayoutParams(0, -1, 1));
        s.addView(ms, row(30));

        c.fader = new Fader(this, false);
        c.fader.listener = g -> c.gain = g;
        s.addView(c.fader, new LinearLayout.LayoutParams(-1, 0, 1));
        return s;
    }

    final Runnable refresh = new Runnable() {
        @Override public void run() {
            for (int i = 0; i < CHANNELS; i++) {
                Channel c = ch[i];
                c.fader.setLevels(c.peak, c.peak);
                c.peak *= 0.7f;
                if (c.playButton != null) {
                    c.playButton.setText(c.playing ? "STOP" : "PLAY");
                    paint(c.playButton, c.playing, Color.rgb(0, 130, 60));
                }
            }
            masterFader.setLevels(peakL, peakR);
            peakL *= 0.7f;
            peakR *= 0.7f;
            clipView.setTextColor(clip ? Color.RED : Color.DKGRAY);
            clip = false;
            ui.postDelayed(this, 60);
        }
    };

    void toast(String text) {
        Toast.makeText(this, text, Toast.LENGTH_LONG).show();
    }

    @Override
    protected void onActivityResult(int request, int result, Intent data) {
        super.onActivityResult(request, result, data);
        if (result != RESULT_OK || data == null || request < 1 || request >= CHANNELS) return;
        stopPlayer(ch[request]);
        ch[request].uri = data.getData();
        toast("Lagu masuk ke CH" + (request + 1));
    }

    // ---------------- Pemutar ----------------

    void startPlayer(Channel c) {
        if (c.uri == null) {
            toast("Pilih lagu dulu");
            return;
        }
        stopPlayer(c);
        c.playing = true;
        c.player = new Player(c, c.uri);
        c.player.start();
    }

    void stopPlayer(Channel c) {
        if (c.player != null) {
            c.player.alive = false;
            try { c.player.join(500); } catch (InterruptedException ignored) { }
            c.player = null;
        }
        c.playing = false;
        c.queue.clear();
    }

    class Player extends Thread {
        volatile boolean alive = true;
        volatile boolean done = false;
        final Channel c;
        final Uri uri;
        short[] block = new short[FRAMES * 2];
        int filled = 0;
        double pos = 0;
        float lastL = 0, lastR = 0;

        Player(Channel c, Uri uri) {
            this.c = c;
            this.uri = uri;
        }

        @Override public void run() {
            MediaExtractor ex = new MediaExtractor();
            MediaCodec codec = null;
            try {
                ex.setDataSource(MainActivity.this, uri, null);
                MediaFormat format = null;
                for (int i = 0; i < ex.getTrackCount(); i++) {
                    MediaFormat f = ex.getTrackFormat(i);
                    if (f.getString(MediaFormat.KEY_MIME).startsWith("audio/")) {
                        ex.selectTrack(i);
                        format = f;
                        break;
                    }
                }
                if (format == null) throw new IOException("bukan file audio");
                int rate = format.getInteger(MediaFormat.KEY_SAMPLE_RATE);
                int count = format.getInteger(MediaFormat.KEY_CHANNEL_COUNT);
                codec = MediaCodec.createDecoderByType(format.getString(MediaFormat.KEY_MIME));
                codec.configure(format, null, null, 0);
                codec.start();

                MediaCodec.BufferInfo info = new MediaCodec.BufferInfo();
                boolean inputEnd = false;
                while (alive) {
                    if (!inputEnd) {
                        int in = codec.dequeueInputBuffer(5000);
                        if (in >= 0) {
                            int size = ex.readSampleData(codec.getInputBuffer(in), 0);
                            if (size < 0) {
                                codec.queueInputBuffer(in, 0, 0, 0,
                                        MediaCodec.BUFFER_FLAG_END_OF_STREAM);
                                inputEnd = true;
                            } else {
                                codec.queueInputBuffer(in, 0, size, ex.getSampleTime(), 0);
                                ex.advance();
                            }
                        }
                    }
                    int out = codec.dequeueOutputBuffer(info, 5000);
                    if (out == MediaCodec.INFO_OUTPUT_FORMAT_CHANGED) {
                        MediaFormat f = codec.getOutputFormat();
                        rate = f.getInteger(MediaFormat.KEY_SAMPLE_RATE);
                        count = f.getInteger(MediaFormat.KEY_CHANNEL_COUNT);
                    } else if (out >= 0) {
                        ByteBuffer buffer = codec.getOutputBuffer(out);
                        buffer.position(info.offset);
                        buffer.limit(info.offset + info.size);
                        ShortBuffer pcm = buffer.order(ByteOrder.nativeOrder()).asShortBuffer();
                        push(pcm, rate, count);
                        codec.releaseOutputBuffer(out, false);
                        if ((info.flags & MediaCodec.BUFFER_FLAG_END_OF_STREAM) != 0) break;
                    }
                }
                if (alive && filled > 0) send();
            } catch (Exception e) {
                ui.post(() -> toast("Gagal memutar: " + e.getMessage()));
            } finally {
                if (codec != null) codec.release();
                ex.release();
                done = true;
            }
        }

        // ubah ke stereo 48 kHz (interpolasi linear)
        void push(ShortBuffer pcm, int rate, int count) {
            int frames = pcm.remaining() / count;
            double step = (double) rate / RATE;
            for (int i = 0; i < frames && alive; i++) {
                float l = pcm.get(i * count);
                float r = count > 1 ? pcm.get(i * count + 1) : l;
                while (pos < 1.0 && alive) {
                    block[filled * 2] = (short) (lastL + (l - lastL) * pos);
                    block[filled * 2 + 1] = (short) (lastR + (r - lastR) * pos);
                    filled++;
                    if (filled == FRAMES) send();
                    pos += step;
                }
                pos -= 1.0;
                lastL = l;
                lastR = r;
            }
        }

        void send() {
            try {
                while (alive && !c.queue.offer(block, 20, TimeUnit.MILLISECONDS)) { }
            } catch (InterruptedException e) {
                alive = false;
            }
            block = new short[FRAMES * 2];
            filled = 0;
        }
    }

    // ---------------- Mic ----------------

    void toggleMic() {
        if (mic != null) {
            stopMic();
        } else if (checkSelfPermission(Manifest.permission.RECORD_AUDIO)
                != PackageManager.PERMISSION_GRANTED) {
            requestPermissions(new String[]{Manifest.permission.RECORD_AUDIO}, REQ_MIC);
        } else {
            startMic();
        }
    }

    @Override
    public void onRequestPermissionsResult(int code, String[] perms, int[] results) {
        if (code == REQ_MIC && results.length > 0
                && results[0] == PackageManager.PERMISSION_GRANTED) startMic();
    }

    void startMic() {
        try {
            int min = AudioRecord.getMinBufferSize(RATE, AudioFormat.CHANNEL_IN_MONO,
                    AudioFormat.ENCODING_PCM_16BIT);
            AudioRecord record = new AudioRecord(MediaRecorder.AudioSource.MIC, RATE,
                    AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT,
                    Math.max(min, FRAMES * 8));
            if (record.getState() != AudioRecord.STATE_INITIALIZED) {
                record.release();
                toast("Mic tidak bisa dibuka");
                return;
            }
            record.startRecording();
            mic = new MicInput(record);
            mic.start();
            micButton.setText("MIC ON");
            paint(micButton, true, Color.RED);
        } catch (Exception e) {
            toast("Mic gagal: " + e.getMessage());
        }
    }

    void stopMic() {
        if (mic == null) return;
        mic.alive = false;
        try { mic.join(500); } catch (InterruptedException ignored) { }
        mic = null;
        ch[0].queue.clear();
        micButton.setText("MIC OFF");
        paint(micButton, false, Color.RED);
    }

    class MicInput extends Thread {
        volatile boolean alive = true;
        final AudioRecord record;

        MicInput(AudioRecord record) {
            this.record = record;
        }

        @Override public void run() {
            short[] mono = new short[FRAMES];
            while (alive) {
                int n = record.read(mono, 0, FRAMES);
                if (n <= 0) break;
                short[] stereo = new short[FRAMES * 2];
                for (int i = 0; i < n; i++) stereo[i * 2] = stereo[i * 2 + 1] = mono[i];
                while (!ch[0].queue.offer(stereo)) ch[0].queue.poll();
            }
            record.stop();
            record.release();
        }
    }

    // ---------------- Mesin mixer ----------------

    void mixLoop() {
        android.os.Process.setThreadPriority(android.os.Process.THREAD_PRIORITY_URGENT_AUDIO);
        int min = AudioTrack.getMinBufferSize(RATE, AudioFormat.CHANNEL_OUT_STEREO,
                AudioFormat.ENCODING_PCM_16BIT);
        AudioTrack out = new AudioTrack.Builder()
                .setAudioAttributes(new AudioAttributes.Builder()
                        .setUsage(AudioAttributes.USAGE_MEDIA)
                        .setContentType(AudioAttributes.CONTENT_TYPE_MUSIC)
                        .build())
                .setAudioFormat(new AudioFormat.Builder()
                        .setSampleRate(RATE)
                        .setChannelMask(AudioFormat.CHANNEL_OUT_STEREO)
                        .setEncoding(AudioFormat.ENCODING_PCM_16BIT)
                        .build())
                .setBufferSizeInBytes(Math.max(min, FRAMES * 4 * 4))
                .setPerformanceMode(AudioTrack.PERFORMANCE_MODE_LOW_LATENCY)
                .build();
        out.play();

        float[] monitor = new float[FRAMES * 2];
        float[] record = new float[FRAMES * 2];
        short[] outPcm = new short[FRAMES * 2];
        short[] recPcm = new short[FRAMES * 2];

        while (running) {
            java.util.Arrays.fill(monitor, 0f);
            java.util.Arrays.fill(record, 0f);
            boolean anySolo = false;
            for (Channel c : ch) anySolo |= c.solo;

            for (int i = 0; i < CHANNELS; i++) {
                Channel c = ch[i];
                short[] block = c.queue.poll();
                if (block == null) {
                    Player p = c.player;
                    if (p != null && p.done) c.playing = false;
                    continue;
                }
                boolean audible = !c.mute && (!anySolo || c.solo);
                float g = audible ? c.gain : 0f;
                float pan = c.pan;
                float gl = g * (pan > 0 ? 1 - pan : 1);
                float gr = g * (pan < 0 ? 1 + pan : 1);
                boolean toOut = i != 0 || micMonitor;
                boolean toRec = i == 0 || recordMusic;
                float peak = 0;
                for (int s = 0; s < FRAMES * 2; s += 2) {
                    float l = block[s] * gl;
                    float r = block[s + 1] * gr;
                    if (toOut) { monitor[s] += l; monitor[s + 1] += r; }
                    if (toRec) { record[s] += l; record[s + 1] += r; }
                    peak = Math.max(peak, Math.max(Math.abs(l), Math.abs(r)));
                }
                c.peak = Math.max(c.peak, peak / 32767f);
            }

            float mg = masterGain;
            float pl = 0, pr = 0;
            for (int s = 0; s < FRAMES * 2; s++) {
                float m = monitor[s] * mg;
                float r = record[s] * mg;
                if (Math.abs(r) > 32767f || Math.abs(m) > 32767f) clip = true;
                outPcm[s] = limit(m);
                recPcm[s] = limit(r);
                float a = Math.max(Math.abs(m), Math.abs(r)) / 32767f;
                if ((s & 1) == 0) pl = Math.max(pl, a);
                else pr = Math.max(pr, a);
            }
            peakL = Math.max(peakL, pl);
            peakR = Math.max(peakR, pr);

            out.write(outPcm, 0, outPcm.length);
            synchronized (recLock) {
                if (recorder != null) recorder.write(recPcm);
            }
        }
        out.stop();
        out.release();
    }

    static short limit(float v) {
        return (short) Math.max(-32768f, Math.min(32767f, v));
    }

    // ---------------- Rekam WAV ----------------

    void toggleRecording() {
        if (recorder != null) {
            stopRecording();
            toast("Tersimpan di folder Music/AS-MIXER");
            return;
        }
        try {
            Recorder r = new Recorder();
            synchronized (recLock) { recorder = r; }
            recButton.setText("STOP REC");
            paint(recButton, true, Color.RED);
        } catch (Exception e) {
            toast("Gagal merekam: " + e.getMessage());
        }
    }

    void stopRecording() {
        Recorder r;
        synchronized (recLock) {
            r = recorder;
            recorder = null;
        }
        if (r == null) return;
        r.close();
        recButton.setText("REC");
        paint(recButton, false, Color.RED);
    }

    class Recorder {
        final Uri uri;
        final ParcelFileDescriptor file;
        final FileOutputStream raw;
        final OutputStream out;
        long bytes = 0;
        boolean failed = false;

        Recorder() throws IOException {
            String name = "MIX_" + new SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US)
                    .format(new Date()) + ".wav";
            ContentValues v = new ContentValues();
            v.put(MediaStore.MediaColumns.DISPLAY_NAME, name);
            v.put(MediaStore.MediaColumns.MIME_TYPE, "audio/wav");
            v.put(MediaStore.MediaColumns.RELATIVE_PATH, "Music/AS-MIXER");
            v.put(MediaStore.MediaColumns.IS_PENDING, 1);
            uri = getContentResolver().insert(MediaStore.Audio.Media.EXTERNAL_CONTENT_URI, v);
            if (uri == null) throw new IOException("tidak bisa membuat file");
            file = getContentResolver().openFileDescriptor(uri, "rw");
            raw = new FileOutputStream(file.getFileDescriptor());
            out = new BufferedOutputStream(raw, 65536);
            out.write(header(0));
        }

        void write(short[] pcm) {
            if (failed) return;
            ByteBuffer b = ByteBuffer.allocate(pcm.length * 2).order(ByteOrder.LITTLE_ENDIAN);
            b.asShortBuffer().put(pcm);
            try {
                out.write(b.array());
                bytes += pcm.length * 2;
            } catch (IOException e) {
                failed = true;
            }
        }

        void close() {
            try {
                out.flush();
                raw.getChannel().position(0);
                raw.write(header((int) bytes));
                raw.close();
                file.close();
            } catch (IOException e) {
                toast("File rekaman bermasalah: " + e.getMessage());
            }
            ContentValues v = new ContentValues();
            v.put(MediaStore.MediaColumns.IS_PENDING, 0);
            getContentResolver().update(uri, v, null, null);
        }

        byte[] header(int data) {
            ByteBuffer h = ByteBuffer.allocate(44).order(ByteOrder.LITTLE_ENDIAN);
            h.put("RIFF".getBytes()).putInt(36 + data).put("WAVE".getBytes());
            h.put("fmt ".getBytes()).putInt(16).putShort((short) 1).putShort((short) 2);
            h.putInt(RATE).putInt(RATE * 4).putShort((short) 4).putShort((short) 16);
            h.put("data".getBytes()).putInt(data);
            return h.array();
        }
    }

    // ---------------- Fader + meter ----------------

    interface GainListener {
        void onGain(float gain);
    }

    static class Fader extends View {
        GainListener listener;
        final boolean stereo;
        float position = 0.75f;              // 0.75 = 0 dB
        float left, right;
        final Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);

        Fader(Context context, boolean stereo) {
            super(context);
            this.stereo = stereo;
        }

        void setLevels(float l, float r) {
            left = Math.min(1f, l);
            right = Math.min(1f, r);
            invalidate();
        }

        @Override protected void onDraw(Canvas canvas) {
            float w = getWidth(), h = getHeight();
            float knob = h * 0.07f;
            float x = w * 0.35f;
            p.setColor(Color.BLACK);
            canvas.drawRect(x - 4, knob, x + 4, h - knob, p);
            meter(canvas, w * 0.68f, w * 0.80f, left, h);
            if (stereo) meter(canvas, w * 0.83f, w * 0.95f, right, h);
            float y = knob + (1 - position) * (h - 2 * knob);
            p.setColor(Color.LTGRAY);
            canvas.drawRect(x - w * 0.25f, y - knob, x + w * 0.25f, y + knob, p);
            p.setColor(Color.RED);
            canvas.drawRect(x - w * 0.25f, y - 2, x + w * 0.25f, y + 2, p);
        }

        void meter(Canvas canvas, float a, float b, float level, float h) {
            p.setColor(Color.rgb(45, 48, 54));
            canvas.drawRect(a, 0, b, h, p);
            float db = level > 0.001f ? (float) (20 * Math.log10(level)) : -60f;
            float amount = Math.max(0f, (db + 60f) / 60f);
            p.setColor(db > -3 ? Color.RED : db > -12 ? Color.YELLOW : Color.GREEN);
            canvas.drawRect(a, h * (1 - amount), b, h, p);
        }

        @Override public boolean onTouchEvent(MotionEvent e) {
            if (e.getAction() == MotionEvent.ACTION_DOWN)
                getParent().requestDisallowInterceptTouchEvent(true);
            float knob = getHeight() * 0.07f;
            position = 1 - (e.getY() - knob) / (getHeight() - 2 * knob);
            position = Math.max(0f, Math.min(1f, position));
            float scaled = position / 0.75f;
            if (listener != null) listener.onGain(scaled * scaled);
            invalidate();
            return true;
        }
    }
}
