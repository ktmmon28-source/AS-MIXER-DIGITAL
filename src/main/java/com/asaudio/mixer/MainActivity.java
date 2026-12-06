package com.asaudio.mixer;

import android.Manifest;
import android.app.Activity;
import android.app.AlertDialog;
import android.content.ContentValues;
import android.content.Context;
import android.content.Intent;
import android.content.SharedPreferences;
import android.content.pm.PackageManager;
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.Paint;
import android.graphics.Path;
import android.graphics.RectF;
import android.graphics.Typeface;
import android.graphics.drawable.GradientDrawable;
import android.graphics.drawable.LayerDrawable;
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
import android.provider.OpenableColumns;
import android.database.Cursor;
import android.text.TextUtils;
import android.widget.FrameLayout;
import android.widget.Button;
import android.widget.HorizontalScrollView;
import android.widget.LinearLayout;
import android.widget.SeekBar;
import android.widget.TextView;
import android.widget.Toast;

import org.json.JSONArray;
import org.json.JSONException;
import org.json.JSONObject;

import org.schabi.newpipe.extractor.InfoItem;
import org.schabi.newpipe.extractor.NewPipe;
import org.schabi.newpipe.extractor.ServiceList;
import org.schabi.newpipe.extractor.StreamingService;
import org.schabi.newpipe.extractor.downloader.Downloader;
import org.schabi.newpipe.extractor.downloader.Request;
import org.schabi.newpipe.extractor.downloader.Response;
import org.schabi.newpipe.extractor.exceptions.ReCaptchaException;
import org.schabi.newpipe.extractor.search.SearchInfo;
import org.schabi.newpipe.extractor.stream.AudioStream;
import org.schabi.newpipe.extractor.stream.DeliveryMethod;
import org.schabi.newpipe.extractor.stream.StreamInfo;
import org.schabi.newpipe.extractor.stream.StreamInfoItem;

import java.io.BufferedOutputStream;
import java.io.ByteArrayOutputStream;
import java.io.InputStream;
import java.net.HttpURLConnection;
import java.net.URL;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.zip.GZIPInputStream;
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
        EqView eqView;
        HistoryView history;
        volatile boolean comp, lim;
        float compEnv, limEnv;               // hanya dipakai thread mixer
        volatile boolean loop, fadedOut;
        volatile String ytPage, ytTitle;     // lagu YouTube (alamat halaman)
        volatile String ytUrl, ytUrlPage;    // alamat audio hasil ekstraksi (hanya di memori)
        volatile long ytUrlAt;
        volatile int reverb, echo;           // kiriman efek 0..100
        Button muteButton, soloButton, compButton, limButton, loadButton;
        SeekBar panBar;
        volatile float fade = 1f, fadeTarget = 1f;
        final int[] eqDb = new int[3];       // bass, mid, treble
        volatile Biquad[] eq;                // null = datar
        final float[][] eqState = new float[3][4];
    }

    static final int[] COLORS = {
            0xFFFF5252, 0xFFFFA726, 0xFFFFEE58, 0xFF66BB6A,
            0xFF26C6DA, 0xFF42A5F5, 0xFFAB47BC, 0xFFEC407A
    };
    static final int MASTER_COLOR = 0xFFECEFF1;

    static final int REQ_PAD = 200;
    static final float FADE_STEP = FRAMES / (3f * RATE);     // fade 3 detik
    static final String[] FX_NAMES = {"TEPUK", "DRUM", "DING", "TEROMPET"};
    final short[][] padData = new short[8][];
    final java.util.concurrent.CopyOnWriteArrayList<Voice> voices =
            new java.util.concurrent.CopyOnWriteArrayList<>();
    final Button[] padButtons = new Button[8];
    TextView[] liveLabels;
    final Uri[] padUri = new Uri[8];
    Button musicRecButton;
    SharedPreferences prefs;
    volatile int reverbSize = 60;            // 0..100
    volatile int echoMs = 300;               // 80..800

    static final int[] MASTER_FREQ = {60, 250, 1000, 4000, 10000};
    final int[] masterDb = new int[5];
    volatile Biquad[] masterEq;              // null = datar
    volatile boolean duckOn, ducking;
    volatile int duckThreshold = -30;        // dB, -50..-10
    volatile int duckDepth = 15;             // dB, 6..30
    volatile float micLevel;
    static final int FFT_SIZE = 2048;
    final float[] scope = new float[FFT_SIZE];
    volatile int scopeAt;
    Button duckButton;
    volatile boolean ytReady;
    static final String UA =
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:128.0) Gecko/20100101 Firefox/128.0";

    static class Voice {
        final short[] data;                  // stereo
        int pos;

        Voice(short[] data) {
            this.data = data;
        }
    }

    @Override
    protected void onCreate(Bundle state) {
        super.onCreate(state);
        getWindow().addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        for (int i = 0; i < CHANNELS; i++) ch[i] = new Channel();
        for (int n = 0; n < FX_NAMES.length; n++) padData[n] = makeEffect(n);
        buildUi();
        prefs = getSharedPreferences("mixer", MODE_PRIVATE);
        restore();
        showSplash();
        mixThread = new Thread(this::mixLoop, "mixer");
        mixThread.start();
        ui.post(refresh);
    }

    @Override
    protected void onPause() {
        save();
        super.onPause();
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
        b.setTextSize(10);
        b.setTypeface(Typeface.DEFAULT_BOLD);
        b.setTextColor(Color.WHITE);
        b.setPadding(0, 0, 0, 0);
        b.setMinWidth(0);
        b.setMinimumWidth(0);
        b.setMinHeight(0);
        b.setMinimumHeight(0);
        b.setStateListAnimator(null);
        paint(b, false, Color.GRAY);
        return b;
    }

    GradientDrawable box(int top, int bottom, int border, int radius) {
        GradientDrawable d = new GradientDrawable(
                GradientDrawable.Orientation.TOP_BOTTOM, new int[]{top, bottom});
        d.setCornerRadius(dp(radius));
        d.setStroke(dp(1), border);
        return d;
    }

    void paint(Button b, boolean on, int color) {
        String state = on + ":" + color;
        if (state.equals(b.getTag())) return;
        b.setTag(state);
        GradientDrawable base = on
                ? box(0xFF4B5362, 0xFF30363F, color, 5)
                : box(0xFF343B46, 0xFF22262E, 0xFF485060, 5);
        GradientDrawable led = box(on ? color : 0xFF12151A, on ? color : 0xFF12151A,
                on ? color : 0xFF12151A, 2);
        LayerDrawable d = new LayerDrawable(new android.graphics.drawable.Drawable[]{base, led});
        d.setLayerSize(1, dp(18), dp(3));
        d.setLayerGravity(1, Gravity.TOP | Gravity.CENTER_HORIZONTAL);
        d.setLayerInsetTop(1, dp(2));
        b.setBackground(d);
        b.setPadding(0, dp(3), 0, 0);
    }

    LinearLayout.LayoutParams row(int height) {
        LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(-1, dp(height));
        p.setMargins(0, dp(2), 0, dp(2));
        return p;
    }

    LinearLayout strip(String title, int color) {
        LinearLayout s = new LinearLayout(this);
        s.setOrientation(LinearLayout.VERTICAL);
        s.setBackground(box(0xFF252A33, 0xFF15181D, 0xFF353C48, 8));
        s.setPadding(dp(4), dp(4), dp(4), dp(4));
        TextView t = new TextView(this);
        t.setText(title);
        t.setTextSize(11);
        t.setTypeface(Typeface.DEFAULT_BOLD);
        t.setTextColor(Color.BLACK);
        t.setGravity(Gravity.CENTER);
        t.setBackground(box(color, color, color, 4));
        s.addView(t, row(18));
        return s;
    }

    void buildUi() {
        LinearLayout root = new LinearLayout(this);
        root.setBackgroundColor(0xFF0A0C0F);
        root.setPadding(dp(3), dp(3), dp(3), dp(3));

        LinearLayout strips = new LinearLayout(this);
        for (int i = 0; i < CHANNELS; i++) {
            LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(dp(98), -1);
            p.setMargins(dp(2), 0, dp(2), 0);
            strips.addView(channelStrip(i), p);
        }
        HorizontalScrollView scroll = new HorizontalScrollView(this);
        scroll.setFillViewport(true);
        scroll.addView(strips);
        root.addView(scroll, new LinearLayout.LayoutParams(0, -1, 1));

        LinearLayout master = strip("MASTER", MASTER_COLOR);
        recButton = button("REC");
        recButton.setOnClickListener(v -> toggleRecording());
        master.addView(recButton, row(30));

        Button musicRec = button("REK MUSIK");
        paint(musicRec, true, Color.rgb(0, 120, 90));
        musicRec.setOnClickListener(v -> {
            recordMusic = !recordMusic;
            paint(musicRec, recordMusic, Color.rgb(0, 120, 90));
        });
        master.addView(musicRec, row(28));
        musicRecButton = musicRec;

        Button scene = button("SCENE");
        paint(scene, true, 0xFF2979FF);
        scene.setOnClickListener(v -> showScenes());
        master.addView(scene, row(30));

        Button live = button("LIVE");
        paint(live, true, 0xFFD500F9);
        live.setOnClickListener(v -> showLive());
        master.addView(live, row(30));

        duckButton = button("DUCK");
        duckButton.setOnClickListener(v -> {
            duckOn = !duckOn;
            paint(duckButton, duckOn, 0xFF00E676);
            if (duckOn && mic == null) toast("Nyalakan MIC di CH1 supaya talkover bekerja");
        });
        Button spec = button("SPEK");
        paint(spec, true, 0xFF00E5FF);
        spec.setOnClickListener(v -> showMaster());
        master.addView(pair(duckButton, spec), row(28));

        clipView = new TextView(this);
        clipView.setText("CLIP");
        clipView.setGravity(Gravity.CENTER);
        clipView.setTextColor(Color.DKGRAY);
        master.addView(clipView, row(18));

        masterFader = new Fader(this, true, MASTER_COLOR);
        masterFader.listener = g -> masterGain = g;
        // kolom master bisa digeser ke atas-bawah supaya tombol bawah tidak terpotong
        master.addView(masterFader, new LinearLayout.LayoutParams(-1, dp(230)));
        android.widget.ScrollView masterScroll = new android.widget.ScrollView(this);
        masterScroll.setVerticalScrollBarEnabled(false);
        masterScroll.addView(master, new FrameLayout.LayoutParams(-1, -2));
        root.addView(masterScroll, new LinearLayout.LayoutParams(dp(96), -1));

        setContentView(root);
    }

    LinearLayout pair(Button a, Button b) {
        LinearLayout line = new LinearLayout(this);
        LinearLayout.LayoutParams left = new LinearLayout.LayoutParams(0, -1, 1);
        left.setMargins(0, 0, dp(2), 0);
        LinearLayout.LayoutParams right = new LinearLayout.LayoutParams(0, -1, 1);
        right.setMargins(dp(2), 0, 0, 0);
        line.addView(a, left);
        line.addView(b, right);
        return line;
    }

    View channelStrip(int i) {
        Channel c = ch[i];
        String name = i == 0 ? "CH1 MIC" : i == 7 ? "CH8 FX" : "CH" + (i + 1);
        LinearLayout s = strip(name, COLORS[i]);

        c.eqView = new EqView(this, c, COLORS[i]);
        c.eqView.setOnClickListener(v -> showEq(i));
        s.addView(c.eqView, row(34));

        c.history = new HistoryView(this, COLORS[i]);
        s.addView(c.history, row(24));

        if (i == 0) {
            micButton = button("MIC OFF");
            micButton.setOnClickListener(v -> toggleMic());
            Button mon = button("MON");
            mon.setOnClickListener(v -> {
                micMonitor = !micMonitor;
                paint(mon, micMonitor, 0xFFFFA000);
            });
            s.addView(pair(micButton, mon), row(28));
        } else {
            Button load = button("LAGU");
            load.setSingleLine(true);
            load.setEllipsize(TextUtils.TruncateAt.END);
            c.loadButton = load;
            load.setOnClickListener(v -> {
                Intent in = new Intent(Intent.ACTION_OPEN_DOCUMENT);
                in.addCategory(Intent.CATEGORY_OPENABLE);
                in.setType("audio/*");
                startActivityForResult(in, i);
            });
            c.playButton = button("PLAY");
            c.playButton.setOnClickListener(v -> {
                if (c.playing) stopPlayer(c);
                else startPlayer(c);
            });
            s.addView(pair(load, c.playButton), row(28));
            if (i == 6) {
                Button yt = button("YT MUSIC");
                paint(yt, true, 0xFFFF1744);
                yt.setOnClickListener(v -> showYt(i));
                s.addView(yt, row(26));
            }
        }

        TextView panText = new TextView(this);
        panText.setText("PAN C");
        panText.setTextSize(9);
        panText.setTextColor(0xFF9AA4B2);
        panText.setGravity(Gravity.CENTER);
        s.addView(panText, new LinearLayout.LayoutParams(-1, -2));

        SeekBar pan = new SeekBar(this);
        c.panBar = pan;
        pan.setMax(100);
        pan.setProgress(50);
        pan.setOnSeekBarChangeListener(new SeekBar.OnSeekBarChangeListener() {
            @Override public void onProgressChanged(SeekBar b, int value, boolean user) {
                c.pan = Math.abs(value - 50) < 4 ? 0f : (value - 50) / 50f;
                int n = Math.round(c.pan * 100);
                panText.setText(n == 0 ? "PAN C" : n < 0 ? "PAN L" + -n : "PAN R" + n);
            }
            @Override public void onStartTrackingTouch(SeekBar b) { }
            @Override public void onStopTrackingTouch(SeekBar b) { }
        });
        s.addView(pan, row(20));

        Button mute = button("MUTE");
        Button solo = button("SOLO");
        c.muteButton = mute;
        c.soloButton = solo;
        mute.setOnClickListener(v -> {
            c.mute = !c.mute;
            paint(mute, c.mute, 0xFFFF1744);
        });
        solo.setOnClickListener(v -> {
            c.solo = !c.solo;
            paint(solo, c.solo, 0xFFFFD600);
        });
        s.addView(pair(mute, solo), row(30));

        Button comp = button("COMP");
        Button lim = button("LIM");
        c.compButton = comp;
        c.limButton = lim;
        comp.setOnClickListener(v -> {
            c.comp = !c.comp;
            paint(comp, c.comp, 0xFF00E5FF);
        });
        lim.setOnClickListener(v -> {
            c.lim = !c.lim;
            paint(lim, c.lim, 0xFFFF6D00);
        });
        s.addView(pair(comp, lim), row(26));

        c.fader = new Fader(this, false, COLORS[i]);
        c.fader.listener = g -> c.gain = g;
        s.addView(c.fader, new LinearLayout.LayoutParams(-1, 0, 1));
        return s;
    }

    // ---------------- EQ ----------------

    void showEq(int index) {
        Channel c = ch[index];
        String[] names = {"BASS 100 Hz", "MID 1 kHz", "TREBLE 8 kHz"};
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.VERTICAL);
        box.setPadding(dp(20), dp(4), dp(20), dp(4));
        SeekBar[] bars = new SeekBar[3];
        for (int band = 0; band < 3; band++) {
            final int b = band;
            TextView label = new TextView(this);
            label.setText(names[b] + "  :  " + signed(c.eqDb[b]));
            SeekBar bar = new SeekBar(this);
            bar.setMax(24);
            bar.setProgress(c.eqDb[b] + 12);
            bar.setOnSeekBarChangeListener(new SeekBar.OnSeekBarChangeListener() {
                @Override public void onProgressChanged(SeekBar sb, int value, boolean user) {
                    c.eqDb[b] = value - 12;
                    label.setText(names[b] + "  :  " + signed(c.eqDb[b]));
                    updateEq(c);
                }
                @Override public void onStartTrackingTouch(SeekBar sb) { }
                @Override public void onStopTrackingTouch(SeekBar sb) { }
            });
            bars[b] = bar;
            box.addView(label);
            box.addView(bar, row(30));
        }
        SeekBar reverb = slider(box, 100, c.reverb, v -> {
            c.reverb = v;
            c.eqView.invalidate();
            return "REVERB CH" + (index + 1) + "  :  " + v + "%";
        });
        SeekBar echo = slider(box, 100, c.echo, v -> {
            c.echo = v;
            c.eqView.invalidate();
            return "ECHO CH" + (index + 1) + "  :  " + v + "%";
        });
        slider(box, 100, reverbSize, v -> {
            reverbSize = v;
            return "Ukuran ruang (semua channel)  :  " + v + "%";
        });
        slider(box, 72, (echoMs - 80) / 10, v -> {
            echoMs = 80 + v * 10;
            return "Jarak echo (semua channel)  :  " + echoMs + " ms";
        });
        android.widget.ScrollView scroll = new android.widget.ScrollView(this);
        scroll.addView(box);
        AlertDialog dialog = new AlertDialog.Builder(this,
                android.R.style.Theme_Material_Dialog_Alert)
                .setTitle("EQ + EFEK CH" + (index + 1))
                .setView(scroll)
                .setPositiveButton("OK", null)
                .setNeutralButton("RESET", null)
                .show();
        // RESET tidak menutup jendela
        dialog.getButton(AlertDialog.BUTTON_NEUTRAL).setOnClickListener(v -> {
            for (SeekBar bar : bars) bar.setProgress(12);
            reverb.setProgress(0);
            echo.setProgress(0);
        });
    }

    interface Slide {
        String change(int value);            // mengembalikan teks label
    }

    SeekBar slider(LinearLayout box, int max, int value, Slide slide) {
        TextView label = new TextView(this);
        SeekBar bar = new SeekBar(this);
        bar.setMax(max);
        bar.setProgress(value);
        label.setText(slide.change(value));
        bar.setOnSeekBarChangeListener(new SeekBar.OnSeekBarChangeListener() {
            @Override public void onProgressChanged(SeekBar sb, int v, boolean user) {
                label.setText(slide.change(v));
            }
            @Override public void onStartTrackingTouch(SeekBar sb) { }
            @Override public void onStopTrackingTouch(SeekBar sb) { }
        });
        box.addView(label);
        box.addView(bar, row(30));
        return bar;
    }

    static String signed(int db) {
        return (db > 0 ? "+" : "") + db + " dB";
    }

    void updateEq(Channel c) {
        boolean flat = c.eqDb[0] == 0 && c.eqDb[1] == 0 && c.eqDb[2] == 0;
        c.eq = flat ? null : new Biquad[]{
                Biquad.lowShelf(100, c.eqDb[0]),
                Biquad.peak(1000, c.eqDb[1]),
                Biquad.highShelf(8000, c.eqDb[2])
        };
        c.eqView.invalidate();
    }

    // filter biquad (rumus RBJ Audio EQ Cookbook)
    static class Biquad {
        final float b0, b1, b2, a1, a2;

        Biquad(double b0, double b1, double b2, double a0, double a1, double a2) {
            this.b0 = (float) (b0 / a0);
            this.b1 = (float) (b1 / a0);
            this.b2 = (float) (b2 / a0);
            this.a1 = (float) (a1 / a0);
            this.a2 = (float) (a2 / a0);
        }

        static Biquad peak(double freq, double db) {
            double a = Math.pow(10, db / 40), w = 2 * Math.PI * freq / RATE;
            double cos = Math.cos(w), alpha = Math.sin(w) / (2 * 0.8);
            return new Biquad(1 + alpha * a, -2 * cos, 1 - alpha * a,
                    1 + alpha / a, -2 * cos, 1 - alpha / a);
        }

        static Biquad lowShelf(double freq, double db) {
            return shelf(freq, db, 1);
        }

        static Biquad highShelf(double freq, double db) {
            return shelf(freq, db, -1);
        }

        static Biquad shelf(double freq, double db, int k) {  // k: 1 = low, -1 = high
            double a = Math.pow(10, db / 40), w = 2 * Math.PI * freq / RATE;
            double cos = Math.cos(w), alpha = Math.sin(w) / 2 * Math.sqrt(2);
            double r = 2 * Math.sqrt(a) * alpha;
            return new Biquad(
                    a * ((a + 1) - k * (a - 1) * cos + r),
                    k * 2 * a * ((a - 1) - k * (a + 1) * cos),
                    a * ((a + 1) - k * (a - 1) * cos - r),
                    (a + 1) + k * (a - 1) * cos + r,
                    k * -2 * ((a - 1) + k * (a + 1) * cos),
                    (a + 1) + k * (a - 1) * cos - r);
        }

        // penguatan filter (dB) pada satu frekuensi
        double response(double freq) {
            double w = 2 * Math.PI * freq / RATE;
            double c1 = Math.cos(w), s1 = Math.sin(w), c2 = Math.cos(2 * w), s2 = Math.sin(2 * w);
            double nr = b0 + b1 * c1 + b2 * c2, ni = b1 * s1 + b2 * s2;
            double dr = 1 + a1 * c1 + a2 * c2, di = a1 * s1 + a2 * s2;
            return 10 * Math.log10((nr * nr + ni * ni) / (dr * dr + di * di));
        }

        // data stereo selang-seling; z menyimpan riwayat kiri dan kanan
        void process(float[] data, float[] z) {
            for (int i = 0; i < data.length; i++) {
                int o = (i & 1) * 2;
                float x = data[i];
                float y = b0 * x + z[o];
                z[o] = b1 * x - a1 * y + z[o + 1];
                z[o + 1] = b2 * x - a2 * y;
                data[i] = y;
            }
        }
    }

    // ---------------- Splash ----------------

    void showSplash() {
        View splash = new View(this) {
            final Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);
            final long start = System.currentTimeMillis();

            @Override protected void onDraw(Canvas canvas) {
                float w = getWidth(), h = getHeight();
                float u = Math.min(w, h);             // ukuran ikut sisi terpendek
                double t = (System.currentTimeMillis() - start) / 1000.0;
                canvas.drawColor(0xFF0A0C0F);
                float step = u * 0.04f;
                for (int i = 0; i < 8; i++) {
                    float level = (float) (0.55 + 0.45 * Math.sin(t * 7 + i * 0.9));
                    float x = w / 2 + (i - 4) * step;
                    p.setColor(COLORS[i]);
                    canvas.drawRect(x + step * 0.15f, h / 2 - u * 0.18f * level,
                            x + step * 0.85f, h / 2, p);
                }
                p.setColor(Color.WHITE);
                p.setTextAlign(Paint.Align.CENTER);
                p.setTypeface(Typeface.DEFAULT_BOLD);
                p.setTextSize(u * 0.08f);
                canvas.drawText("AS MIXER", w / 2, h / 2 + u * 0.12f, p);
                p.setColor(0xFF9AA4B2);
                p.setTextSize(u * 0.035f);
                canvas.drawText("DIGITAL 8 CHANNEL", w / 2, h / 2 + u * 0.19f, p);
                postInvalidateDelayed(16);
            }
        };
        splash.setClickable(true);
        addContentView(splash, new FrameLayout.LayoutParams(-1, -1));
        ui.postDelayed(() -> ((android.view.ViewGroup) splash.getParent()).removeView(splash),
                1800);
    }

    final Runnable refresh = new Runnable() {
        @Override public void run() {
            for (int i = 0; i < CHANNELS; i++) {
                Channel c = ch[i];
                c.fader.setLevels(c.peak, c.peak);
                c.history.add(c.peak);
                c.peak *= 0.7f;
                if (c.playButton != null) {
                    c.playButton.setText(c.playing ? "STOP" : "PLAY");
                    paint(c.playButton, c.playing, Color.rgb(0, 130, 60));
                }
            }
            for (int i = 1; i < CHANNELS; i++) {
                Channel c = ch[i];
                if (c.fadedOut) stopPlayer(c);
                if (liveLabels != null) {
                    liveLabels[i].setText("CH" + (i + 1) + (c.playing ? "  \u25B6" : "  -"));
                }
            }
            paint(duckButton, duckOn, ducking ? 0xFFFFD600 : 0xFF00E676);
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
        if (result != RESULT_OK || data == null) return;
        if (request >= REQ_PAD && request < REQ_PAD + 8) {
            toast("Memuat efek...");
            keepAccess(data.getData());
            new PadLoader(request - REQ_PAD, data.getData()).start();
            return;
        }
        if (request < 1 || request >= CHANNELS) return;
        stopPlayer(ch[request]);
        ch[request].uri = data.getData();
        ch[request].ytPage = null;
        ch[request].ytTitle = null;
        keepAccess(data.getData());
        showSongName(ch[request]);
        save();
        toast("Lagu masuk ke CH" + (request + 1));
    }

    // ---------------- Pemutar ----------------

    void startPlayer(Channel c) {
        if (c.ytPage != null) {
            startYt(c);
            return;
        }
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
        c.fadedOut = false;
        c.fadeTarget = 1f;
        c.fade = 1f;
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
                String scheme = uri.getScheme();
                if ("http".equals(scheme) || "https".equals(scheme)) {
                    ex.setDataSource(uri.toString(),
                            java.util.Collections.singletonMap("User-Agent", UA));
                } else {
                    ex.setDataSource(MainActivity.this, uri, null);
                }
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
                        if ((info.flags & MediaCodec.BUFFER_FLAG_END_OF_STREAM) != 0) {
                            if (c == null || !c.loop) break;
                            ex.seekTo(0, MediaExtractor.SEEK_TO_CLOSEST_SYNC);
                            codec.flush();
                            inputEnd = false;
                        }
                    }
                }
                if (alive && filled > 0) send();
            } catch (Exception e) {
                if (c != null) c.ytUrl = null;     // alamat mungkin kedaluwarsa, ambil ulang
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

    // ---------------- YouTube (tidak resmi, lewat NewPipeExtractor) ----------------

    static class YtSong {
        String title, page, uploader;
        long seconds;
    }

    static class YtDownloader extends Downloader {
        @Override
        public Response execute(Request request) throws IOException, ReCaptchaException {
            HttpURLConnection con = (HttpURLConnection) new URL(request.url()).openConnection();
            con.setConnectTimeout(15000);
            con.setReadTimeout(25000);
            con.setRequestMethod(request.httpMethod());
            con.setRequestProperty("User-Agent", UA);
            for (Map.Entry<String, List<String>> h : request.headers().entrySet()) {
                boolean first = true;
                for (String value : h.getValue()) {
                    if (first) con.setRequestProperty(h.getKey(), value);
                    else con.addRequestProperty(h.getKey(), value);
                    first = false;
                }
            }
            byte[] body = request.dataToSend();
            if (body != null) {
                con.setDoOutput(true);
                try (OutputStream out = con.getOutputStream()) {
                    out.write(body);
                }
            }
            int code = con.getResponseCode();
            if (code == 429) {
                con.disconnect();
                throw new ReCaptchaException("reCaptcha", request.url());
            }
            InputStream in = code >= 400 ? con.getErrorStream() : con.getInputStream();
            String text = "";
            if (in != null) {
                if ("gzip".equalsIgnoreCase(con.getContentEncoding())) {
                    in = new GZIPInputStream(in);
                }
                ByteArrayOutputStream bytes = new ByteArrayOutputStream();
                byte[] buffer = new byte[16384];
                for (int n; (n = in.read(buffer)) > 0; ) bytes.write(buffer, 0, n);
                in.close();
                text = new String(bytes.toByteArray(), java.nio.charset.StandardCharsets.UTF_8);
            }
            Map<String, List<String>> headers = new HashMap<>();
            for (Map.Entry<String, List<String>> h : con.getHeaderFields().entrySet()) {
                if (h.getKey() != null) headers.put(h.getKey(), h.getValue());
            }
            return new Response(code, con.getResponseMessage(), headers, text,
                    con.getURL().toString());
        }
    }

    synchronized void initYt() {
        if (ytReady) return;
        NewPipe.init(new YtDownloader());
        ytReady = true;
    }

    List<YtSong> ytSearch(String query) throws Exception {
        StreamingService yt = ServiceList.YouTube;
        SearchInfo info = SearchInfo.getInfo(yt, yt.getSearchQHFactory().fromQuery(query));
        List<YtSong> list = new ArrayList<>();
        for (InfoItem item : info.getRelatedItems()) {
            if (!(item instanceof StreamInfoItem)) continue;
            StreamInfoItem it = (StreamInfoItem) item;
            YtSong song = new YtSong();
            song.title = it.getName();
            song.page = it.getUrl();
            song.uploader = it.getUploaderName();
            song.seconds = it.getDuration();
            list.add(song);
        }
        return list;
    }

    // alamat audio langsung; kedaluwarsa sekitar 6 jam, jadi diambil ulang tiap PLAY
    String ytStreamUrl(String page) throws Exception {
        StreamInfo info = StreamInfo.getInfo(ServiceList.YouTube, page);
        AudioStream best = null;
        boolean bestM4a = false;
        for (AudioStream a : info.getAudioStreams()) {
            if (a.getDeliveryMethod() != DeliveryMethod.PROGRESSIVE_HTTP || !a.isUrl()) continue;
            boolean m4a = a.getFormat() == org.schabi.newpipe.extractor.MediaFormat.M4A;
            if (best == null || (m4a && !bestM4a)
                    || (m4a == bestM4a && a.getAverageBitrate() > best.getAverageBitrate())) {
                best = a;
                bestM4a = m4a;
            }
        }
        if (best == null) throw new IOException("tidak ada aliran audio");
        return best.getContent();
    }

    // alamat audio berlaku sekitar 6 jam, dipakai ulang maksimal 3 jam
    String cachedYtUrl(Channel c, String page) throws Exception {
        String url = c.ytUrl;
        if (url != null && page.equals(c.ytUrlPage)
                && System.currentTimeMillis() - c.ytUrlAt < 3 * 3600 * 1000L) {
            return url;
        }
        initYt();
        url = ytStreamUrl(page);
        c.ytUrl = url;
        c.ytUrlPage = page;
        c.ytUrlAt = System.currentTimeMillis();
        return url;
    }

    void startYt(Channel c) {
        stopPlayer(c);
        c.playing = true;                    // tombol jadi STOP selama memuat
        final String page = c.ytPage;
        new Thread(() -> {
            try {
                String url = cachedYtUrl(c, page);
                ui.post(() -> {
                    if (!c.playing || c.player != null || !page.equals(c.ytPage)) return;
                    c.uri = Uri.parse(url);
                    c.player = new Player(c, c.uri);
                    c.player.start();
                });
            } catch (Exception e) {
                ui.post(() -> {
                    if (page.equals(c.ytPage)) c.playing = false;
                    toast("Gagal memuat YouTube: " + e.getMessage());
                });
            }
        }, "yt-resolve").start();
    }

    void chooseYt(Channel c, String page, String title) {
        stopPlayer(c);
        c.uri = null;
        c.ytPage = page;
        c.ytTitle = title;
        c.loadButton.setText(title);
        c.ytUrl = null;
        save();
        toast("Siap: " + title + ". Tekan PLAY.");
        // ambil alamat audio sekarang supaya PLAY pertama juga cepat
        new Thread(() -> {
            try {
                cachedYtUrl(c, page);
            } catch (Exception ignored) { }
        }, "yt-prefetch").start();
    }

    static String clock(long seconds) {
        return String.format(Locale.US, "%d:%02d", seconds / 60, seconds % 60);
    }

    void showYt(int index) {
        Channel c = ch[index];
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.VERTICAL);
        box.setPadding(dp(16), dp(8), dp(16), dp(8));

        android.widget.EditText input = new android.widget.EditText(this);
        input.setHint("Judul lagu atau tempel link");
        input.setSingleLine(true);
        input.setTextColor(Color.WHITE);
        input.setHintTextColor(0xFF7C8696);
        box.addView(input);

        Button go = button("CARI / PAKAI LINK");
        paint(go, true, 0xFFFF1744);
        box.addView(go, row(40));
        TextView status = new TextView(this);
        status.setTextColor(0xFF9AA4B2);
        box.addView(status);
        LinearLayout results = new LinearLayout(this);
        results.setOrientation(LinearLayout.VERTICAL);
        box.addView(results);

        android.widget.ScrollView scroll = new android.widget.ScrollView(this);
        scroll.addView(box);
        AlertDialog dialog = new AlertDialog.Builder(this,
                android.R.style.Theme_Material_Dialog_Alert)
                .setTitle("YOUTUBE MUSIC CH" + (index + 1))
                .setView(scroll)
                .setNegativeButton("TUTUP", null)
                .create();

        go.setOnClickListener(v -> {
            String text = input.getText().toString().trim();
            if (text.isEmpty()) return;
            boolean link = text.startsWith("http://") || text.startsWith("https://");
            status.setText("Memuat...");
            results.removeAllViews();
            new Thread(() -> {
                try {
                    initYt();
                    if (link) {
                        StreamInfo info = StreamInfo.getInfo(ServiceList.YouTube, text);
                        String title = info.getName();
                        ui.post(() -> {
                            chooseYt(c, text, title);
                            dialog.dismiss();
                        });
                    } else {
                        List<YtSong> list = ytSearch(text);
                        ui.post(() -> {
                            status.setText(list.isEmpty() ? "Tidak ada hasil"
                                    : "Ketuk lagu untuk dimuat ke CH" + (index + 1));
                            for (YtSong song : list) {
                                Button b = button(song.title + "\n" + song.uploader + "  \u00B7  "
                                        + clock(song.seconds));
                                b.setSingleLine(false);
                                b.setTextSize(11);
                                b.setOnClickListener(x -> {
                                    chooseYt(c, song.page, song.title);
                                    dialog.dismiss();
                                });
                                results.addView(b, row(56));
                            }
                        });
                    }
                } catch (Exception e) {
                    ui.post(() -> status.setText("Gagal: " + e.getMessage()));
                }
            }, "yt-search").start();
        });
        dialog.show();
    }

    // ---------------- Simpan setelan dan scene ----------------

    // izin baca file tetap berlaku setelah aplikasi ditutup
    void keepAccess(Uri uri) {
        try {
            getContentResolver().takePersistableUriPermission(uri,
                    Intent.FLAG_GRANT_READ_URI_PERMISSION);
        } catch (SecurityException ignored) { }
    }

    String fileName(Uri uri) {
        try (Cursor cursor = getContentResolver().query(uri,
                new String[]{OpenableColumns.DISPLAY_NAME}, null, null, null)) {
            if (cursor != null && cursor.moveToFirst()) return cursor.getString(0);
        } catch (Exception ignored) { }
        return null;                         // file hilang atau izin dicabut
    }

    void showSongName(Channel c) {
        String name = c.uri == null ? null : fileName(c.uri);
        c.loadButton.setText(name == null ? "LAGU" : name);
    }

    // posisi fader, pan, tombol, dan EQ semua channel
    String mixState() throws JSONException {
        JSONArray list = new JSONArray();
        for (Channel c : ch) {
            list.put(new JSONObject()
                    .put("pos", c.fader.position)
                    .put("pan", c.panBar.getProgress())
                    .put("mute", c.mute)
                    .put("solo", c.solo)
                    .put("comp", c.comp)
                    .put("lim", c.lim)
                    .put("loop", c.loop)
                    .put("reverb", c.reverb)
                    .put("echo", c.echo)
                    .put("bass", c.eqDb[0])
                    .put("mid", c.eqDb[1])
                    .put("treble", c.eqDb[2]));
        }
        return new JSONObject().put("master", masterFader.position)
                .put("reverbSize", reverbSize).put("echoMs", echoMs)
                .put("duck", duckOn).put("duckTh", duckThreshold).put("duckDepth", duckDepth)
                .put("meq", new JSONArray().put(masterDb[0]).put(masterDb[1])
                        .put(masterDb[2]).put(masterDb[3]).put(masterDb[4]))
                .put("ch", list).toString();
    }

    void applyMix(String text) throws JSONException {
        JSONObject all = new JSONObject(text);
        masterFader.setPosition((float) all.getDouble("master"));
        reverbSize = all.optInt("reverbSize", 60);
        duckOn = all.optBoolean("duck", false);
        duckThreshold = all.optInt("duckTh", -30);
        duckDepth = all.optInt("duckDepth", 15);
        paint(duckButton, duckOn, 0xFF00E676);
        JSONArray meq = all.optJSONArray("meq");
        for (int b = 0; b < 5; b++) masterDb[b] = meq == null ? 0 : meq.optInt(b);
        updateMasterEq();
        echoMs = all.optInt("echoMs", 300);
        JSONArray list = all.getJSONArray("ch");
        for (int i = 0; i < CHANNELS && i < list.length(); i++) {
            Channel c = ch[i];
            JSONObject o = list.getJSONObject(i);
            c.fader.setPosition((float) o.getDouble("pos"));
            c.panBar.setProgress(o.getInt("pan"));
            c.mute = o.getBoolean("mute");
            c.solo = o.getBoolean("solo");
            c.comp = o.getBoolean("comp");
            c.lim = o.getBoolean("lim");
            c.loop = o.getBoolean("loop");
            c.reverb = o.optInt("reverb", 0);
            c.echo = o.optInt("echo", 0);
            c.eqDb[0] = o.getInt("bass");
            c.eqDb[1] = o.getInt("mid");
            c.eqDb[2] = o.getInt("treble");
            updateEq(c);
            paint(c.muteButton, c.mute, 0xFFFF1744);
            paint(c.soloButton, c.solo, 0xFFFFD600);
            paint(c.compButton, c.comp, 0xFF00E5FF);
            paint(c.limButton, c.lim, 0xFFFF6D00);
        }
    }

    void save() {
        SharedPreferences.Editor e = prefs.edit();
        try {
            e.putString("mix", mixState());
        } catch (JSONException ex) {
            toast("Setelan gagal disimpan");
        }
        e.putBoolean("recordMusic", recordMusic);
        for (int i = 1; i < CHANNELS; i++) {
            boolean yt = ch[i].ytPage != null;
            e.putString("song" + i, ch[i].uri == null || yt ? null : ch[i].uri.toString());
            e.putString("yt" + i, ch[i].ytPage);
            e.putString("ytTitle" + i, ch[i].ytTitle);
        }
        for (int n = FX_NAMES.length; n < 8; n++) {
            if (padUri[n] != null) e.putString("pad" + n, padUri[n].toString());
        }
        e.apply();
    }

    // MIC dan MON sengaja tidak dipulihkan, selalu mati saat dibuka
    void restore() {
        try {
            String mix = prefs.getString("mix", null);
            if (mix != null) applyMix(mix);
        } catch (JSONException ex) {
            toast("Setelan lama tidak bisa dibaca");
        }
        recordMusic = prefs.getBoolean("recordMusic", true);
        paint(musicRecButton, recordMusic, Color.rgb(0, 120, 90));
        for (int i = 1; i < CHANNELS; i++) {
            String page = prefs.getString("yt" + i, null);
            if (page != null) {
                ch[i].ytPage = page;
                ch[i].ytTitle = prefs.getString("ytTitle" + i, "YouTube");
                ch[i].loadButton.setText(ch[i].ytTitle);
                continue;
            }
            String song = prefs.getString("song" + i, null);
            if (song == null) continue;
            Uri uri = Uri.parse(song);
            if (fileName(uri) == null) continue;
            ch[i].uri = uri;
            showSongName(ch[i]);
        }
        for (int n = FX_NAMES.length; n < 8; n++) {
            String pad = prefs.getString("pad" + n, null);
            if (pad == null) continue;
            Uri uri = Uri.parse(pad);
            if (fileName(uri) == null) continue;
            padUri[n] = uri;
            PadLoader loader = new PadLoader(n, uri);
            loader.quiet = true;
            loader.start();
        }
    }

    void showScenes() {
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.VERTICAL);
        box.setPadding(dp(16), dp(8), dp(16), dp(8));
        android.widget.ScrollView scroll = new android.widget.ScrollView(this);
        scroll.addView(box);
        AlertDialog dialog = new AlertDialog.Builder(this,
                android.R.style.Theme_Material_Dialog_Alert)
                .setTitle("SCENE")
                .setView(scroll)
                .setPositiveButton("TUTUP", null)
                .create();
        for (int n = 1; n <= 4; n++) {
            final int number = n;
            String key = "scene" + n;
            Button load = button("PANGGIL SCENE " + n);
            paint(load, prefs.contains(key), 0xFF00E676);
            load.setOnClickListener(v -> {
                String data = prefs.getString(key, null);
                if (data == null) {
                    toast("Scene " + number + " masih kosong");
                    return;
                }
                try {
                    applyMix(data);
                    dialog.dismiss();
                } catch (JSONException ex) {
                    toast("Scene rusak, simpan ulang");
                }
            });
            Button store = button("SIMPAN");
            store.setOnClickListener(v -> {
                try {
                    prefs.edit().putString(key, mixState()).apply();
                    paint(load, true, 0xFF00E676);
                    toast("Tersimpan di Scene " + number);
                } catch (JSONException ex) {
                    toast("Gagal menyimpan scene");
                }
            });
            LinearLayout line = new LinearLayout(this);
            LinearLayout.LayoutParams wide = new LinearLayout.LayoutParams(0, -1, 2);
            wide.setMargins(0, 0, dp(6), 0);
            line.addView(load, wide);
            line.addView(store, new LinearLayout.LayoutParams(0, -1, 1));
            box.addView(line, row(40));
        }
        dialog.show();
    }

    // ---------------- Mode LIVE ----------------

    // memuat file efek ke memori, maksimal 10 detik
    class PadLoader extends Player {
        final int pad;
        final java.util.ArrayList<short[]> parts = new java.util.ArrayList<>();
        boolean quiet;

        PadLoader(int pad, Uri uri) {
            super(null, uri);
            this.pad = pad;
        }

        @Override void send() {
            parts.add(block);
            block = new short[FRAMES * 2];
            filled = 0;
            if (parts.size() >= 1000) alive = false;
        }

        @Override public void run() {
            super.run();
            if (parts.isEmpty()) return;
            short[] all = new short[parts.size() * FRAMES * 2];
            for (int i = 0; i < parts.size(); i++) {
                System.arraycopy(parts.get(i), 0, all, i * FRAMES * 2, FRAMES * 2);
            }
            ui.post(() -> {
                padData[pad] = all;
                padUri[pad] = uri;
                save();
                if (padButtons[pad] != null) padButtons[pad].setText("FX " + (pad + 1));
                if (!quiet) toast("Efek masuk ke FX " + (pad + 1));
            });
        }
    }

    void pickPad(int pad) {
        Intent in = new Intent(Intent.ACTION_OPEN_DOCUMENT);
        in.addCategory(Intent.CATEGORY_OPENABLE);
        in.setType("audio/*");
        startActivityForResult(in, REQ_PAD + pad);
    }

    void playPad(int pad) {
        if (padData[pad] == null) {
            pickPad(pad);
            return;
        }
        if (voices.size() >= 8) voices.remove(0);
        voices.add(new Voice(padData[pad]));
    }

    void fadeIn(Channel c) {
        if (!c.playing) {
            if (c.uri == null && c.ytPage == null) {
                toast("Pilih lagu dulu");
                return;
            }
            startPlayer(c);
            c.fade = 0f;
        }
        c.fadedOut = false;
        c.fadeTarget = 1f;
    }

    void fadeOut(Channel c) {
        if (c.playing) c.fadeTarget = 0f;
    }

    void showLive() {
        android.app.Dialog dialog = new android.app.Dialog(this,
                android.R.style.Theme_Material_NoActionBar_Fullscreen);
        LinearLayout page = new LinearLayout(this);
        page.setOrientation(LinearLayout.VERTICAL);
        page.setBackgroundColor(0xFF0A0C0F);
        page.setPadding(dp(8), dp(8), dp(8), dp(8));

        Button close = button("KEMBALI KE MIXER");
        close.setOnClickListener(v -> dialog.dismiss());
        Button stopFx = button("STOP FX");
        paint(stopFx, true, 0xFFFF1744);
        stopFx.setOnClickListener(v -> voices.clear());
        page.addView(pair(close, stopFx), row(40));

        LinearLayout line = null;
        for (int n = 0; n < 8; n++) {
            final int pad = n;
            if (n % 4 == 0) {
                line = new LinearLayout(this);
                page.addView(line, row(70));
            }
            Button b = button(n < FX_NAMES.length ? FX_NAMES[n]
                    : padData[n] == null ? "+ FX " + (n + 1) : "FX " + (n + 1));
            b.setTextSize(13);
            paint(b, true, COLORS[n]);
            b.setOnClickListener(v -> playPad(pad));
            if (n >= FX_NAMES.length) {
                b.setOnLongClickListener(v -> {
                    pickPad(pad);
                    return true;
                });
            }
            padButtons[n] = b;
            LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(0, -1, 1);
            lp.setMargins(dp(3), 0, dp(3), 0);
            line.addView(b, lp);
        }

        TextView hint = new TextView(this);
        hint.setText("Efek lewat fader CH8. Tekan lama FX 5-8 untuk ganti file.");
        hint.setTextColor(0xFF9AA4B2);
        hint.setTextSize(11);
        page.addView(hint, new LinearLayout.LayoutParams(-1, -2));

        TextView[] labels = new TextView[CHANNELS];
        for (int i = 1; i < CHANNELS; i++) {
            Channel c = ch[i];
            LinearLayout r = new LinearLayout(this);
            TextView label = new TextView(this);
            label.setTextColor(COLORS[i]);
            label.setTypeface(Typeface.DEFAULT_BOLD);
            label.setGravity(Gravity.CENTER_VERTICAL);
            labels[i] = label;
            r.addView(label, new LinearLayout.LayoutParams(dp(70), -1));
            Button in = button("FADE IN");
            in.setOnClickListener(v -> fadeIn(c));
            Button out = button("FADE OUT");
            out.setOnClickListener(v -> fadeOut(c));
            Button loop = button("LOOP");
            paint(loop, c.loop, 0xFF00E676);
            loop.setOnClickListener(v -> {
                c.loop = !c.loop;
                paint(loop, c.loop, 0xFF00E676);
            });
            for (Button b : new Button[]{in, out, loop}) {
                LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(0, -1, 1);
                lp.setMargins(dp(3), 0, dp(3), 0);
                r.addView(b, lp);
            }
            page.addView(r, row(36));
        }

        android.widget.ScrollView scroll = new android.widget.ScrollView(this);
        scroll.setBackgroundColor(0xFF0A0C0F);
        scroll.addView(page);
        dialog.setContentView(scroll);
        dialog.setOnDismissListener(d -> {
            liveLabels = null;
            java.util.Arrays.fill(padButtons, null);
        });
        liveLabels = labels;
        dialog.show();
    }

    // efek bawaan dibuat dengan rumus, tidak perlu file
    static short[] makeEffect(int type) {
        java.util.Random random = new java.util.Random(type + 1);
        double seconds = type == 0 ? 3.0 : type == 1 ? 2.5 : type == 2 ? 1.5 : 1.6;
        float[] m = new float[(int) (seconds * RATE)];
        if (type == 0) {                       // tepuk tangan
            for (int k = 0; k < 600; k++) {
                int at = random.nextInt(m.length - 1000);
                float amp = 0.25f + random.nextFloat() * 0.25f;
                float last = 0;
                for (int i = 0; i < 1000; i++) {
                    float noise = random.nextFloat() * 2 - 1;
                    m[at + i] += (noise - last * 0.6f) * amp * (float) Math.exp(-i / 180.0);
                    last = noise;
                }
            }
        } else if (type == 1) {                // drum roll lalu simbal
            int end = (int) (1.4 * RATE);
            for (int at = 0, gap = 4200; at < end; at += gap, gap = Math.max(1800, gap - 150)) {
                float amp = 0.25f + 0.5f * at / end;
                for (int i = 0; i < 3000; i++) {
                    m[at + i] += (random.nextFloat() * 2 - 1) * amp * (float) Math.exp(-i / 600.0);
                }
            }
            float last = 0;
            for (int i = end; i < m.length; i++) {
                float noise = random.nextFloat() * 2 - 1;
                m[i] += (noise - last) * 0.5f * (float) Math.exp(-(i - end) / (0.3 * RATE));
                last = noise;
            }
        } else if (type == 2) {                // ding
            for (int i = 0; i < m.length; i++) {
                double t = (double) i / RATE;
                m[i] = (float) ((0.4 * Math.sin(2 * Math.PI * 1320 * t)
                        + 0.2 * Math.sin(2 * Math.PI * 2640 * t)) * Math.exp(-t * 3.5));
            }
        } else {                               // terompet, tiga tiupan
            for (int i = 0; i < m.length; i++) {
                double t = (double) i / RATE;
                boolean on = t < 0.22 || (t > 0.3 && t < 0.52) || t > 0.6;
                if (!on) continue;
                double v = 0;
                for (double f : new double[]{415, 523}) {
                    for (int h = 1; h <= 6; h++) v += Math.sin(2 * Math.PI * f * h * t) / h;
                }
                double fadeEnd = Math.min(1, (seconds - t) / 0.1);
                m[i] = (float) (v * 0.18 * fadeEnd);
            }
        }
        short[] stereo = new short[m.length * 2];
        for (int i = 0; i < m.length; i++) {
            stereo[i * 2] = stereo[i * 2 + 1] = limit(m[i] * 26000f);
        }
        return stereo;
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

        float[] work = new float[FRAMES * 2];
        float[][] outState = new float[5][4];
        float[][] recState = new float[5][4];
        float duckGain = 1f;
        int duckHold = 0;
        Space outSpace = new Space();        // efek untuk keluaran speaker
        Space recSpace = new Space();        // efek untuk rekaman
        float[] monitor = new float[FRAMES * 2];
        float[] record = new float[FRAMES * 2];
        short[] outPcm = new short[FRAMES * 2];
        short[] recPcm = new short[FRAMES * 2];

        while (running) {
            java.util.Arrays.fill(monitor, 0f);
            java.util.Arrays.fill(record, 0f);
            outSpace.clearInput();
            recSpace.clearInput();
            boolean anySolo = false;
            for (Channel c : ch) anySolo |= c.solo;

            float duckStart = duckGain;

            for (int i = 0; i < CHANNELS; i++) {
                Channel c = ch[i];
                short[] block = c.queue.poll();
                if (i == 0) {
                    // deteksi suara dari mic mentah, lalu tentukan pengecilan musik
                    if (block != null) {
                        int top = 0;
                        for (short v : block) top = Math.max(top, Math.abs(v));
                        micLevel = top / 32767f;
                    } else if (mic == null) {
                        micLevel = 0f;
                        duckHold = 0;
                    }
                    boolean talk = duckOn && micLevel > Math.pow(10, duckThreshold / 20.0);
                    if (talk) duckHold = 80;              // tahan 0,8 detik
                    else if (duckHold > 0) duckHold--;
                    boolean down = duckOn && duckHold > 0;
                    ducking = down;
                    float target = down ? (float) Math.pow(10, -duckDepth / 20.0) : 1f;
                    duckGain = approach(duckGain, target);
                }
                if (c.fade < c.fadeTarget) {
                    c.fade = Math.min(c.fadeTarget, c.fade + FADE_STEP);
                } else if (c.fade > c.fadeTarget) {
                    c.fade = Math.max(c.fadeTarget, c.fade - FADE_STEP);
                    if (c.fade <= 0f) c.fadedOut = true;
                }
                boolean fx = i == CHANNELS - 1 && !voices.isEmpty();
                if (block == null) {
                    Player p = c.player;
                    if (p != null && p.done) c.playing = false;
                    if (!fx) continue;
                }
                boolean audible = !c.mute && (!anySolo || c.solo);
                float g = audible ? c.gain : 0f;
                float pan = c.pan;
                float gl = g * (pan > 0 ? 1 - pan : 1);
                float gr = g * (pan < 0 ? 1 + pan : 1);
                boolean toOut = i != 0 || micMonitor;
                boolean toRec = i == 0 || recordMusic;
                float fade = c.fade;
                boolean music = i > 0 && i < CHANNELS - 1;     // CH2-CH7
                for (int s = 0; s < FRAMES * 2; s++) {
                    float duck = music
                            ? duckStart + (duckGain - duckStart) * s / (FRAMES * 2f) : 1f;
                    work[s] = block == null ? 0 : block[s] * fade * duck;
                }
                if (fx) {
                    for (Voice v : voices) {
                        int n = Math.min(FRAMES * 2, v.data.length - v.pos);
                        for (int s = 0; s < n; s++) work[s] += v.data[v.pos + s];
                        v.pos += n;
                        if (v.pos >= v.data.length) voices.remove(v);
                    }
                }
                Biquad[] eq = c.eq;
                if (eq != null) {
                    for (int b = 0; b < eq.length; b++) eq[b].process(work, c.eqState[b]);
                }
                if (c.comp) c.compEnv = compress(work, c.compEnv);
                if (c.lim) c.limEnv = limiter(work, c.limEnv);
                float rv = c.reverb / 100f, ec = c.echo / 100f;
                float peak = 0;
                for (int s = 0; s < FRAMES * 2; s += 2) {
                    float l = work[s] * gl;
                    float r = work[s + 1] * gr;
                    if (toOut) {
                        monitor[s] += l;
                        monitor[s + 1] += r;
                        outSpace.send(s, l, r, rv, ec);
                    }
                    if (toRec) {
                        record[s] += l;
                        record[s + 1] += r;
                        recSpace.send(s, l, r, rv, ec);
                    }
                    peak = Math.max(peak, Math.max(Math.abs(l), Math.abs(r)));
                }
                c.peak = Math.max(c.peak, peak / 32767f);
            }

            outSpace.mixInto(monitor, reverbSize, echoMs);
            recSpace.mixInto(record, reverbSize, echoMs);

            Biquad[] meqNow = masterEq;
            if (meqNow != null) {
                for (int b = 0; b < meqNow.length; b++) {
                    meqNow[b].process(monitor, outState[b]);
                    meqNow[b].process(record, recState[b]);
                }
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

            int at = scopeAt;
            for (int s = 0; s < FRAMES * 2; s += 2) {
                scope[at] = (outPcm[s] + outPcm[s + 1]) / 65534f;
                at = (at + 1) % FFT_SIZE;
            }
            scopeAt = at;

            out.write(outPcm, 0, outPcm.length);
            synchronized (recLock) {
                if (recorder != null) recorder.write(recPcm);
            }
        }
        out.stop();
        out.release();
    }

    // kompresor: ambang -20 dB, rasio 4:1, attack 5 ms, release 120 ms, makeup +4 dB
    static final float ATTACK = (float) Math.exp(-1.0 / (0.005 * RATE));
    static final float RELEASE = (float) Math.exp(-1.0 / (0.120 * RATE));
    static final float COMP_THRESHOLD = 32767f * 0.1f;
    static final float MAKEUP = 1.585f;
    static final float CEILING = 32767f * 0.5f;      // limiter: batas -6 dB

    static float compress(float[] d, float env) {
        for (int i = 0; i < d.length; i += 2) {
            float in = Math.max(Math.abs(d[i]), Math.abs(d[i + 1]));
            float k = in > env ? ATTACK : RELEASE;
            env = in + k * (env - in);
            float g = MAKEUP;
            if (env > COMP_THRESHOLD) g *= (float) Math.pow(env / COMP_THRESHOLD, -0.75);
            d[i] *= g;
            d[i + 1] *= g;
        }
        return env;
    }

    static float limiter(float[] d, float env) {
        for (int i = 0; i < d.length; i += 2) {
            float in = Math.max(Math.abs(d[i]), Math.abs(d[i + 1]));
            env = Math.max(in, env * RELEASE);
            if (env > CEILING) {
                float g = CEILING / env;
                d[i] *= g;
                d[i + 1] *= g;
            }
        }
        return env;
    }

    static short limit(float v) {
        return (short) Math.max(-32768f, Math.min(32767f, v));
    }

    // turun cepat saat mulai bicara, naik pelan setelah diam
    static float approach(float gain, float target) {
        if (gain > target) return Math.max(target, gain - 0.12f);
        return Math.min(target, gain + 0.015f);
    }

    // ---------------- Master: spektrum, EQ, talkover ----------------

    void updateMasterEq() {
        boolean flat = true;
        for (int db : masterDb) flat &= db == 0;
        if (flat) {
            masterEq = null;
            return;
        }
        masterEq = new Biquad[]{
                Biquad.lowShelf(MASTER_FREQ[0], masterDb[0]),
                Biquad.peak(MASTER_FREQ[1], masterDb[1]),
                Biquad.peak(MASTER_FREQ[2], masterDb[2]),
                Biquad.peak(MASTER_FREQ[3], masterDb[3]),
                Biquad.highShelf(MASTER_FREQ[4], masterDb[4])
        };
    }

    void showMaster() {
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.VERTICAL);
        box.setPadding(dp(16), dp(4), dp(16), dp(4));
        box.addView(new SpectrumView(this), row(130));

        SeekBar[] bars = new SeekBar[5];
        for (int n = 0; n < 5; n++) {
            final int b = n;
            int f = MASTER_FREQ[n];
            String name = f < 1000 ? f + " Hz" : f / 1000 + " kHz";
            bars[n] = slider(box, 24, masterDb[n] + 12, v -> {
                masterDb[b] = v - 12;
                updateMasterEq();
                return "EQ MASTER " + name + "  :  " + signed(masterDb[b]);
            });
        }
        slider(box, 40, duckThreshold + 50, v -> {
            duckThreshold = v - 50;
            return "TALKOVER ambang suara  :  " + duckThreshold + " dB";
        });
        slider(box, 24, duckDepth - 6, v -> {
            duckDepth = v + 6;
            return "TALKOVER musik dikecilkan  :  -" + duckDepth + " dB";
        });

        android.widget.ScrollView scroll = new android.widget.ScrollView(this);
        scroll.addView(box);
        AlertDialog dialog = new AlertDialog.Builder(this,
                android.R.style.Theme_Material_Dialog_Alert)
                .setTitle("MASTER")
                .setView(scroll)
                .setPositiveButton("OK", null)
                .setNeutralButton("EQ DATAR", null)
                .show();
        dialog.getButton(AlertDialog.BUTTON_NEUTRAL).setOnClickListener(v -> {
            for (SeekBar bar : bars) bar.setProgress(12);
        });
    }

    class SpectrumView extends View {
        static final int BANDS = 24;
        final float[] shown = new float[BANDS];
        final float[] re = new float[FFT_SIZE];
        final float[] im = new float[FFT_SIZE];
        final Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);

        SpectrumView(Context context) {
            super(context);
        }

        @Override protected void onDraw(Canvas canvas) {
            float w = getWidth(), h = getHeight();
            p.setColor(0xFF07090C);
            canvas.drawRoundRect(0, 0, w, h, 8, 8, p);

            int start = scopeAt;
            for (int i = 0; i < FFT_SIZE; i++) {
                double window = 0.5 - 0.5 * Math.cos(2 * Math.PI * i / FFT_SIZE);
                re[i] = (float) (scope[(start + i) % FFT_SIZE] * window);
                im[i] = 0f;
            }
            fft(re, im);
            float[] level = bands(re, im, BANDS);
            float step = w / BANDS;
            for (int i = 0; i < BANDS; i++) {
                float now = Math.max(0f, Math.min(1f, (level[i] + 70f) / 70f));
                shown[i] = Math.max(now, shown[i] - 0.04f);
                p.setColor(COLORS[i * COLORS.length / BANDS]);
                canvas.drawRect(i * step + 2, h - shown[i] * (h * 0.8f),
                        (i + 1) * step - 2, h, p);
            }

            double db = micLevel > 0.001f ? 20 * Math.log10(micLevel) : -60;
            p.setTextSize(dp(11));
            p.setColor(ducking ? 0xFFFFD600 : 0xFFCFD6DF);
            String text = mic == null ? "MIC OFF"
                    : String.format(Locale.US, "MIC %.0f dB%s", db,
                    ducking ? "  - TALKOVER AKTIF" : "");
            canvas.drawText(text, dp(6), dp(14), p);
            postInvalidateDelayed(50);
        }
    }

    static void fft(float[] re, float[] im) {
        int n = re.length;
        for (int i = 1, j = 0; i < n; i++) {
            int bit = n >> 1;
            for (; (j & bit) != 0; bit >>= 1) j ^= bit;
            j ^= bit;
            if (i < j) {
                float t = re[i]; re[i] = re[j]; re[j] = t;
                t = im[i]; im[i] = im[j]; im[j] = t;
            }
        }
        for (int len = 2; len <= n; len <<= 1) {
            double angle = -2 * Math.PI / len;
            float wr = (float) Math.cos(angle), wi = (float) Math.sin(angle);
            for (int i = 0; i < n; i += len) {
                float cr = 1, ci = 0;
                for (int k = 0; k < len / 2; k++) {
                    int a = i + k, b = a + len / 2;
                    float xr = re[b] * cr - im[b] * ci, xi = re[b] * ci + im[b] * cr;
                    re[b] = re[a] - xr;
                    im[b] = im[a] - xi;
                    re[a] += xr;
                    im[a] += xi;
                    float next = cr * wr - ci * wi;
                    ci = cr * wi + ci * wr;
                    cr = next;
                }
            }
        }
    }

    // puncak tiap pita (dB), jarak logaritmik 40 Hz - 16 kHz
    static float[] bands(float[] re, float[] im, int count) {
        float[] result = new float[count];
        for (int i = 0; i < count; i++) {
            double lo = 40 * Math.pow(400, (double) i / count);
            double hi = 40 * Math.pow(400, (double) (i + 1) / count);
            int a = (int) Math.round(lo * re.length / RATE);
            int b = Math.max(a + 1, (int) Math.round(hi * re.length / RATE));
            double top = 0;
            for (int k = a; k < b; k++) top = Math.max(top, Math.hypot(re[k], im[k]));
            result[i] = (float) (20 * Math.log10(top / (re.length / 4.0) + 1e-9));
        }
        return result;
    }

    // ---------------- Reverb dan echo ----------------

    static class Comb {
        final float[] line;
        int at;
        float low;

        Comb(int size) {
            line = new float[size];
        }

        float comb(float in, float feedback) {
            float out = line[at];
            low = quiet(out * 0.75f + low * 0.25f);        // peredam nada tinggi
            line[at] = in + low * feedback;
            if (++at == line.length) at = 0;
            return out;
        }

        float allpass(float in) {
            float old = line[at];
            line[at] = quiet(in + old * 0.5f);
            if (++at == line.length) at = 0;
            return old - in;
        }
    }

    // buang angka sangat kecil supaya prosesor tidak terbebani
    static float quiet(float v) {
        return Math.abs(v) < 1e-4f ? 0f : v;
    }

    static class Space {
        final float[] reverbIn = new float[FRAMES * 2];
        final float[] echoIn = new float[FRAMES * 2];
        final Comb[][] combs = new Comb[2][4];
        final Comb[][] passes = new Comb[2][2];
        final float[] delay = new float[RATE * 2];         // 1 detik stereo
        int write;

        Space() {
            int[] c = {1214, 1293, 1390, 1476};
            int[] a = {605, 480};
            for (int side = 0; side < 2; side++) {
                for (int i = 0; i < 4; i++) combs[side][i] = new Comb(c[i] + side * 25);
                for (int i = 0; i < 2; i++) passes[side][i] = new Comb(a[i] + side * 25);
            }
        }

        void clearInput() {
            java.util.Arrays.fill(reverbIn, 0f);
            java.util.Arrays.fill(echoIn, 0f);
        }

        void send(int s, float l, float r, float reverb, float echo) {
            reverbIn[s] += l * reverb;
            reverbIn[s + 1] += r * reverb;
            echoIn[s] += l * echo;
            echoIn[s + 1] += r * echo;
        }

        void mixInto(float[] out, int size, int ms) {
            float feedback = 0.70f + 0.20f * size / 100f;
            int back = ms * RATE / 1000 * 2;
            for (int s = 0; s < FRAMES * 2; s += 2) {
                float in = (reverbIn[s] + reverbIn[s + 1]) * 0.1f;
                for (int side = 0; side < 2; side++) {
                    float wet = 0;
                    for (Comb comb : combs[side]) wet += comb.comb(in, feedback);
                    for (Comb pass : passes[side]) wet = pass.allpass(wet);
                    out[s + side] += wet;

                    int read = (write + side - back + delay.length) % delay.length;
                    float repeat = delay[read];
                    delay[write + side] = quiet(echoIn[s + side] + repeat * 0.4f);
                    out[s + side] += repeat;
                }
                write = (write + 2) % delay.length;
            }
        }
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

    // ---------------- Layar kecil ----------------

    static void screen(Canvas canvas, Paint p, float w, float h) {
        p.setStyle(Paint.Style.FILL);
        p.setColor(0xFF07090C);
        canvas.drawRoundRect(0, 0, w, h, 8, 8, p);
        p.setColor(0xFF222934);
        canvas.drawRect(0, h / 2 - 1, w, h / 2 + 1, p);
    }

    static class EqView extends View {
        final Channel c;
        final int color;
        final Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);
        final Path path = new Path();

        EqView(Context context, Channel c, int color) {
            super(context);
            this.c = c;
            this.color = color;
        }

        @Override protected void onDraw(Canvas canvas) {
            float w = getWidth(), h = getHeight();
            screen(canvas, p, w, h);
            Biquad[] eq = c.eq;
            path.reset();
            for (int i = 0; i <= 60; i++) {
                double freq = 20 * Math.pow(1000, i / 60.0);     // 20 Hz - 20 kHz
                double db = 0;
                if (eq != null) for (Biquad q : eq) db += q.response(freq);
                float x = w * i / 60f;
                float y = (float) (h / 2 - Math.max(-15, Math.min(15, db)) / 15 * h * 0.45);
                if (i == 0) path.moveTo(x, y);
                else path.lineTo(x, y);
            }
            p.setStyle(Paint.Style.STROKE);
            p.setStrokeWidth(3);
            p.setColor(color);
            canvas.drawPath(path, p);
            p.setStyle(Paint.Style.FILL);
            p.setColor(0xFF7C8696);
            p.setTextSize(h * 0.24f);
            canvas.drawText("EQ+FX", 6, h * 0.28f, p);
            String active = (c.reverb > 0 ? "RV " : "") + (c.echo > 0 ? "EC" : "");
            p.setColor(0xFF00E5FF);
            canvas.drawText(active, 6, h * 0.92f, p);
        }
    }

    static class HistoryView extends View {
        final float[] values = new float[48];
        int head = 0;
        final int color;
        final Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);

        HistoryView(Context context, int color) {
            super(context);
            this.color = color;
        }

        void add(float level) {
            values[head] = Math.min(1f, level);
            head = (head + 1) % values.length;
            invalidate();
        }

        @Override protected void onDraw(Canvas canvas) {
            float w = getWidth(), h = getHeight();
            screen(canvas, p, w, h);
            p.setColor(color);
            float step = w / values.length;
            for (int i = 0; i < values.length; i++) {
                float v = values[(head + i) % values.length];
                float half = amount(v) * h * 0.46f;
                canvas.drawRect(i * step, h / 2 - half, i * step + step * 0.7f, h / 2 + half, p);
            }
        }
    }

    // level linear ke posisi 0..1 pada skala -60..0 dB
    static float amount(float level) {
        if (level <= 0.001f) return 0f;
        return Math.max(0f, (float) (20 * Math.log10(level) + 60) / 60f);
    }

    // ---------------- Fader + meter ----------------

    interface GainListener {
        void onGain(float gain);
    }

    static class Fader extends View {
        GainListener listener;
        final boolean stereo;
        final int color;
        float position = 0.75f;              // 0.75 = 0 dB
        float left, right;
        final Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);
        final RectF cap = new RectF();

        Fader(Context context, boolean stereo, int color) {
            super(context);
            this.stereo = stereo;
            this.color = color;
        }

        void setLevels(float l, float r) {
            left = Math.min(1f, l);
            right = Math.min(1f, r);
            invalidate();
        }

        void setPosition(float value) {
            position = Math.max(0f, Math.min(1f, value));
            float scaled = position / 0.75f;
            if (listener != null) listener.onGain(scaled * scaled);
            invalidate();
        }

        // tinggi area fader, sisanya untuk angka dB
        float track() {
            return getHeight() * 0.88f;
        }

        @Override protected void onDraw(Canvas canvas) {
            float w = getWidth(), h = track();
            float knob = h * 0.08f;
            float x = w * 0.72f;

            if (stereo) {
                meter(canvas, w * 0.02f, w * 0.13f, left, h);
                meter(canvas, w * 0.15f, w * 0.26f, right, h);
            } else {
                meter(canvas, w * 0.04f, w * 0.18f, left, h);
            }
            p.setColor(0xFF7C8696);
            p.setTextAlign(Paint.Align.LEFT);
            float text = Math.min(h * 0.055f, w * 0.12f);
            p.setTextSize(text);
            int[] marks = {0, -6, -12, -24, -40, -60};
            for (int m : marks) {
                float y = Math.max(text, Math.min(h, -m / 60f * h + text / 2));
                canvas.drawText(String.valueOf(m), w * (stereo ? 0.29f : 0.22f), y, p);
            }

            p.setColor(0xFF07090C);
            canvas.drawRoundRect(w * 0.47f, 0, w * 0.97f, h, 8, 8, p);
            p.setColor(0xFF000000);
            canvas.drawRoundRect(x - 4, knob, x + 4, h - knob, 4, 4, p);
            p.setColor(0xFF3B4452);
            for (int i = 0; i <= 8; i++) {
                float ty = knob + i / 8f * (h - 2 * knob);
                float len = i == 2 ? w * 0.2f : w * 0.12f;    // garis panjang = 0 dB
                canvas.drawRect(x - len - 6, ty - 1, x - 6, ty + 1, p);
            }

            float y = knob + (1 - position) * (h - 2 * knob);
            cap.set(x - w * 0.19f, y - knob, x + w * 0.19f, y + knob);
            p.setColor(0xFF9099A8);
            canvas.drawRoundRect(cap, 8, 8, p);
            p.setColor(0xFF2A303A);
            for (int i = -2; i <= 2; i++) {
                float gy = y + i * knob * 0.33f;
                canvas.drawRect(cap.left + 5, gy - 1, cap.right - 5, gy + 1, p);
            }
            p.setColor(color == MASTER_COLOR ? 0xFFE53935 : color);
            canvas.drawRect(cap.left, y - 3, cap.right, y + 3, p);

            float scaled = position / 0.75f;
            String db = position <= 0f ? "OFF"
                    : String.format(Locale.US, "%+.1f dB", 40 * Math.log10(scaled));
            p.setColor(color);
            p.setTextAlign(Paint.Align.CENTER);
            p.setTextSize(Math.min(getHeight() * 0.075f, w * 0.15f));
            canvas.drawText(db, w / 2, getHeight() - 4, p);
        }

        // meter model LED, 24 kotak, -60 sampai 0 dB
        void meter(Canvas canvas, float a, float b, float level, float h) {
            int lit = Math.round(amount(level) * 24);
            float cell = h / 24;
            for (int i = 0; i < 24; i++) {
                int on = i >= 23 ? 0xFFFF1744 : i >= 19 ? 0xFFFF9100
                        : i >= 14 ? 0xFFFFEA00 : 0xFF00E676;
                p.setColor(i < lit ? on : 0xFF232830);
                canvas.drawRect(a, h - (i + 1) * cell + 2, b, h - i * cell, p);
            }
        }

        @Override public boolean onTouchEvent(MotionEvent e) {
            if (e.getAction() == MotionEvent.ACTION_DOWN)
                getParent().requestDisallowInterceptTouchEvent(true);
            float knob = track() * 0.08f;
            position = 1 - (e.getY() - knob) / (track() - 2 * knob);
            position = Math.max(0f, Math.min(1f, position));
            float scaled = position / 0.75f;
            if (listener != null) listener.onGain(scaled * scaled);
            invalidate();
            return true;
        }
    }
}
