package com.z.yufengfan.readonly;

import android.Manifest;
import android.app.Activity;
import android.app.Dialog;
import android.bluetooth.BluetoothAdapter;
import android.bluetooth.BluetoothDevice;
import android.bluetooth.BluetoothGatt;
import android.bluetooth.BluetoothGattCallback;
import android.bluetooth.BluetoothGattCharacteristic;
import android.bluetooth.BluetoothGattDescriptor;
import android.bluetooth.BluetoothGattService;
import android.bluetooth.BluetoothManager;
import android.bluetooth.BluetoothProfile;
import android.bluetooth.BluetoothStatusCodes;
import android.bluetooth.le.BluetoothLeScanner;
import android.bluetooth.le.ScanCallback;
import android.bluetooth.le.ScanFilter;
import android.bluetooth.le.ScanResult;
import android.bluetooth.le.ScanSettings;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Context;
import android.content.Intent;
import android.content.SharedPreferences;
import android.content.res.ColorStateList;
import android.content.res.Configuration;
import android.content.pm.PackageManager;
import android.animation.Animator;
import android.animation.AnimatorListenerAdapter;
import android.animation.ArgbEvaluator;
import android.animation.ValueAnimator;
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.Paint;
import android.graphics.Path;
import android.graphics.RectF;
import android.graphics.Typeface;
import android.graphics.drawable.ColorDrawable;
import android.graphics.drawable.GradientDrawable;
import android.os.Build;
import android.os.Bundle;
import android.os.Handler;
import android.os.Looper;
import android.os.ParcelUuid;
import android.os.VibrationEffect;
import android.os.Vibrator;
import android.view.Choreographer;
import android.view.Gravity;
import android.view.MotionEvent;
import android.view.View;
import android.view.ViewGroup;
import android.view.Window;
import android.view.animation.AccelerateDecelerateInterpolator;
import android.view.animation.DecelerateInterpolator;
import android.view.animation.Interpolator;
import android.widget.Button;
import android.widget.CompoundButton;
import android.widget.FrameLayout;
import android.widget.Switch;
import android.widget.LinearLayout;
import android.widget.ScrollView;
import android.widget.TextView;
import android.widget.Toast;

import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Date;
import java.util.List;
import java.util.Locale;
import java.util.UUID;

/**
 * Monitor + control for the YuFeng (誉风土豆) three-fan PLUS BLE cooler.
 * Writes parameter packets to 0xFFF2
 * (5A stop start full warn initial 00 checksum).
 * Public build: the device unlock sequence is NOT included
 * (see UNLOCK_SEQUENCE placeholder below). Devices without a
 * password can be controlled directly; owners of password-set
 * devices may fill in their own sequence and rebuild.
 * Silent preset and one-tap stop are plain parameter writes too,
 * captured 2026-12-19: silent 35/37/68/80/20, stop 68/70/80/85/50
 * (start temp raised far above ambient, so the fans stop; sending
 * any preset afterwards restores normal operation).
 * Controller temperature is decoded from status byte7 with the
 * provisional single-point formula temp = byte7 - 223.2
 * (13.8C <-> 237); slope unverified, needs a second reference point.
 * v1.0 adds: collapsible custom card, long-press drag sliders on
 * the custom numbers, a simulation mode (virtual connection,
 * auto/manual temperature, output/RPM computed from the current
 * parameters, no BLE traffic), and haptic settings (on/off,
 * strength, crisp/soft style, modelled on vivo's touch feedback).
 * v1.0.1 fixes from real-device feedback: shorter/lighter haptics,
 * the custom-card chevron pinned to the right edge in both states,
 * and long-press sliders that stay open after release (absolute
 * positioning, range narrowed to current value +/-30).
 * v1.0.2 fixes from video feedback: slider drag ghosting (old
 * number/bubble values lingering), residual sliders when switching
 * rows, row text overlap after the expand/collapse height
 * animation, and a visible warning-temperature banner (red temp
 * number + banner, real and simulated, buzz in both).
 * v1.0.3: spring-physics animation feel (Motion-style damped
 * spring + UI-Moments-style micro-interactions, hand-written
 * spring interpolator, no new dependency): custom sliders and
 * the warning banner expand/collapse with a slight overshoot,
 * fade and scale/translate instead of v1.0.2's instant show/hide,
 * with generation-guarded cancellation and layer cleanup so the
 * v1.0.1 ghosting cannot come back.
 */
public class MainActivity extends Activity {

    private static final UUID SERVICE_UUID =
            UUID.fromString("0000fff0-0000-1000-8000-00805f9b34fb");
    private static final UUID NOTIFY_CHAR_UUID =
            UUID.fromString("0000fff1-0000-1000-8000-00805f9b34fb");
    private static final UUID WRITE_CHAR_UUID =
            UUID.fromString("0000fff2-0000-1000-8000-00805f9b34fb");
    private static final int[] PRESET_SILENT = {35, 37, 68, 80, 20};
    private static final int[] PRESET_BALANCED = {35, 37, 58, 80, 40};
    private static final int[] PRESET_VIOLENT = {0, 5, 10, 80, 100};
    // One-tap stop (一键关停): captured parameter write, not a
    // separate command. Checksum byte works out to 0x61.
    private static final int[] PARAMS_STOP = {68, 70, 80, 85, 50};
    // 公开版不内置设备解锁序列（占位，默认留空）：
    // - 没有设置密码的设备：留空即可，连接后可直接控制；
    // - 设置了密码的设备：请自行填入你自己设备的解锁序列
    //   （每条指令一个 byte[]，按发送顺序排列），然后重新编译。
    // 例：private static final byte[][] UNLOCK_SEQUENCE = {
    //         new byte[]{...}, new byte[]{...} };
    private static final byte[][] UNLOCK_SEQUENCE = {};
    private static final UUID CCCD_UUID =
            UUID.fromString("00002902-0000-1000-8000-00805f9b34fb");
    private static final String NAME_PREFIX = "YuFZDMZ";
    private static final int REQ_PERMISSIONS = 1001;
    private static final int MAX_LOG_CHARS = 30000;
    private static final long SCAN_TIMEOUT_MS = 30000;

    private final Handler ui = new Handler(Looper.getMainLooper());
    private final SimpleDateFormat timeFmt =
            new SimpleDateFormat("HH:mm:ss.SSS", Locale.US);

    private BluetoothAdapter adapter;
    private BluetoothLeScanner scanner;
    private BluetoothGatt gatt;
    private BluetoothGattCharacteristic notifyChar;
    private BluetoothGattCharacteristic writeChar;
    private boolean unlocked = false;
    private boolean writeBusy = false;
    private final java.util.ArrayDeque<Object[]> writeQueue =
            new java.util.ArrayDeque<>();

    private boolean scanning = false;
    private boolean connected = false;
    private boolean connecting = false;
    private String deviceName = "-";
    private int lastRssi = 0;
    private boolean hasRssi = false;
    private boolean userDisconnect = false;
    private boolean deviceResetPending = false;

    // Dedup guards: on API 33+ both the old and new characteristic callbacks
    // may be delivered for one notification; the device also repeats the
    // same status packet about every 2 seconds.
    private String lastPacketHex = "";
    private long lastPacketAtMs = 0;
    private int repeatCount = 0;

    // Restrained, Apple-inspired palette, two sets following the system
    // light/dark mode. Dark is pure black. Monet (Material You dynamic
    // colour, Android 12+) is used only as a small accent: the status
    // dot, the large current-output number and the Monet switch track.
    // Everything else stays
    // black/white/grey; cards and background never take Monet colour.
    private boolean darkMode = false;
    // Appearance preference: 0 follow system, 1 light, 2 dark.
    private int appearancePref = 0;
    private boolean monetEnabled = true;
    private boolean settingsOpen = false;
    private FrameLayout settingsOverlay;
    private LinearLayout settingsPanel;
    private final Button[] appearanceButtons = new Button[3];
    private TextView settingsInfoView;
    private int colBg, colCard, colText, colSecondary, colTertiary;
    private int colHairline, colAccent, colOnAccent, colTrack, colSoft;
    private int colDanger, colDangerSoft, colMonet;

    // Palette roles, indexed for the light/dark transition (v0.9.1):
    // on an appearance change the view layer is rebuilt with the new
    // palette, then every captured colour is interpolated from the
    // palette currently on screen to the new one over ~300ms.
    private static final int P_BG = 0, P_CARD = 1, P_TEXT = 2,
            P_SECONDARY = 3, P_TERTIARY = 4, P_HAIRLINE = 5,
            P_ACCENT = 6, P_ON_ACCENT = 7, P_TRACK = 8, P_SOFT = 9,
            P_DANGER = 10, P_DANGER_SOFT = 11, P_MONET = 12,
            P_OFF_TRACK = 13;
    // Palette actually on screen right now (equals the target palette
    // except mid-transition, where it holds the interpolated values,
    // so a rapid re-switch starts from what the user sees).
    private int[] displayPalette;
    private int displaySheen;
    private ValueAnimator paletteAnimator;
    private int paletteAnimGeneration = 0;
    // GradientDrawable exposes no stroke-colour getter, so rounded()
    // records stroke colours here for the transition to interpolate.
    private final java.util.WeakHashMap<GradientDrawable, Integer>
            strokeColors = new java.util.WeakHashMap<>();

    private int[] paletteArray() {
        return new int[]{colBg, colCard, colText, colSecondary,
                colTertiary, colHairline, colAccent, colOnAccent,
                colTrack, colSoft, colDanger, colDangerSoft, colMonet,
                darkMode ? Color.rgb(72, 72, 74)        // #48484A
                        : Color.rgb(199, 199, 204)};    // #C7C7CC
    }

    private int sheenColor() {
        return darkMode ? Color.argb(38, 0, 0, 0)
                : Color.argb(42, 255, 255, 255);
    }

    private void resolvePalette() {
        int night = getResources().getConfiguration().uiMode
                & Configuration.UI_MODE_NIGHT_MASK;
        boolean systemDark = night == Configuration.UI_MODE_NIGHT_YES;
        darkMode = appearancePref == 2
                || (appearancePref == 0 && systemDark);
        if (darkMode) {
            colBg = Color.BLACK;                          // #000000 pure black
            colCard = Color.rgb(28, 28, 30);              // #1C1C1E
            colText = Color.rgb(245, 245, 247);           // #F5F5F7
            colSecondary = Color.rgb(152, 152, 159);      // #98989F
            colTertiary = Color.rgb(99, 99, 102);         // #636366
            colHairline = Color.rgb(44, 44, 46);          // #2C2C2E
            colAccent = Color.rgb(245, 245, 247);         // near-white
            colOnAccent = Color.BLACK;
            colTrack = Color.rgb(44, 44, 46);             // #2C2C2E
            colSoft = Color.rgb(44, 44, 46);              // #2C2C2E
            colDanger = Color.rgb(255, 69, 58);           // #FF453A, brightened
            colDangerSoft = Color.rgb(58, 26, 24);        // dark red tint
        } else {
            colBg = Color.rgb(245, 245, 247);             // #F5F5F7
            colCard = Color.WHITE;
            colText = Color.rgb(29, 29, 31);              // #1D1D1F
            colSecondary = Color.rgb(110, 110, 115);
            colTertiary = Color.rgb(174, 174, 178);
            colHairline = Color.rgb(229, 229, 234);
            colAccent = Color.rgb(29, 29, 31);            // near-black, matches icon
            colOnAccent = Color.WHITE;
            colTrack = Color.rgb(233, 233, 235);          // #E9E9EB
            colSoft = Color.rgb(240, 240, 242);           // #F0F0F2
            colDanger = Color.rgb(215, 0, 21);            // restrained red
            colDangerSoft = Color.rgb(253, 236, 236);     // pale red tint
        }
        colMonet = colAccent;
        if (monetEnabled && Build.VERSION.SDK_INT >= 31) {
            try {
                colMonet = getColor(darkMode
                        ? android.R.color.system_accent1_200
                        : android.R.color.system_accent1_600);
            } catch (Exception ignored) {
                colMonet = colAccent;
            }
        }
        Window w = getWindow();
        if (w != null) {
            w.setStatusBarColor(colBg);
            w.setNavigationBarColor(colBg);
            int flags = w.getDecorView().getSystemUiVisibility();
            if (darkMode) {
                flags &= ~View.SYSTEM_UI_FLAG_LIGHT_STATUS_BAR;
                flags &= ~View.SYSTEM_UI_FLAG_LIGHT_NAVIGATION_BAR;
            } else {
                flags |= View.SYSTEM_UI_FLAG_LIGHT_STATUS_BAR;
                flags |= View.SYSTEM_UI_FLAG_LIGHT_NAVIGATION_BAR;
            }
            w.getDecorView().setSystemUiVisibility(flags);
        }
    }

    private TextView statusView;
    private View statusDot;
    private int statusDotColor = Color.GRAY;
    private TextView deviceView;
    private final TextView[] valueViews = new TextView[6];
    private TextView rawView;
    private TextView logView;
    private ScrollView logScroll;
    private LinearLayout logContainer;
    private TextView logToggle;
    private boolean logExpanded = false;
    private Button mainButton;
    private Button unlockButton;
    private Button silentButton;
    private Button balancedButton;
    private Button violentButton;
    private Button stopButton;
    private TextView tempView;
    private TextView warnBanner;
    private Button sendCustomButton;
    private TextView customHint;
    private final TextView[] customViews = new TextView[5];
    private final TextView[] rpmViews = new TextView[3];
    // Fan graphics (v0.8): one code-drawn three-blade fan under each RPM
    // number. Angles / speeds live here, not in the views, so a view-layer
    // rebuild (appearance change, system uiMode, settings panel) keeps
    // the fans turning from exactly where they were.
    private final FanView[] fanViews = new FanView[3];
    private final int[] fanRpm = new int[3];        // real RPM (raw x10)
    private final float[] fanAngle = new float[3];  // degrees, continuous
    private final float[] fanSpeed = new float[3];  // current rev/sec
    private boolean activityResumed = false;
    private boolean fanFrameScheduled = false;
    private long lastFanFrameNs = 0;
    // stop, start, full, warn, initial
    private final int[] customValues = {35, 37, 58, 80, 40};
    private int[] lastParams = null;
    private boolean customSynced = false;

    // v1.0 custom card collapse (default collapsed, persisted).
    private boolean customExpanded = false;
    private LinearLayout customBody;
    private TextView customSummary;
    private TextView customChevron;
    private ValueAnimator customAnim;
    // v1.0 long-press drag sliders under each custom number;
    // v1.0.1: the opened slider stays open after the finger lifts
    // (tap outside it or tap its number again to close), only one
    // is open at a time, and its range is the value at open time
    // +/-30 clamped to the parameter's global range.
    private final LinearLayout[] dragWraps = new LinearLayout[5];
    private final SliderView[] dragSliders = new SliderView[5];
    private final Runnable[] dragTimers = new Runnable[5];
    private final float[] dragStartX = new float[5];
    private final float[] dragStartY = new float[5];
    private final long[] dragDownAtMs = new long[5];
    private final boolean[] dragTouchDown = new boolean[5];
    private final boolean[] dragOpenedThisTouch = new boolean[5];
    private final int[] dragRangeMin = new int[5];
    private final int[] dragRangeMax = new int[5];
    private int openDragIndex = -1;
    // v1.0.3 spring open/close animation per slider wrap. The
    // generation counter makes a cancelled animator's end/cancel
    // listeners no-ops, so interrupting (switching rows, tapping
    // outside mid-animation) can never snap a wrap to a stale
    // state or leave a semi-transparent residue (v1.0.1 ghosting).
    private final ValueAnimator[] dragAnims = new ValueAnimator[5];
    private final int[] dragAnimGen = new int[5];
    private final boolean[] dragWrapShownTarget = new boolean[5];
    // Outside-tap tracking for closing the open slider: a tap (not
    // a scroll) outside the slider and its number closes it.
    private boolean outsideTapCandidate = false;
    private int outsideTapIndex = -1;
    private float outsideTapX = 0f;
    private float outsideTapY = 0f;
    private long outsideTapAtMs = 0;

    // v1.0 simulation mode: virtual connection, no BLE traffic.
    // Session-only (off again after an app restart) so it can never
    // be mistaken for a real connection on launch.
    private boolean simMode = false;
    private boolean simAutoTemp = true;
    private float simTemp = 20f;
    private int simTempDir = 1;
    private int[] simParams = PRESET_BALANCED.clone();
    private boolean simRunning = false;
    private boolean simWarnLatched = false;
    private boolean simTickScheduled = false;
    private LinearLayout simControls;
    private SliderView simTempSlider;
    private Button simAutoButton;
    private Button simManualButton;
    private TextView simHint;
    private SliderView hapticStrengthSlider;
    private String lastSimDisplay = "";

    // v1.0 haptics (vivo-style: switch, strength, crisp/soft).
    private boolean hapticEnabled = true;
    // v1.0.1: default strength lowered to just below middle; a
    // value the user already saved is kept as-is.
    private int hapticStrength = 40;      // 0..100
    private int hapticStyle = 0;          // 0 crisp, 1 soft
    private long lastHapticTickAtMs = 0;
    private boolean warnLatched = false;  // real-temp warning buzz
    // v1.0.2 visible warning state (banner + red temp number),
    // shared by real and simulated temperature; hysteresis: shows
    // at >= warn, hides below warn - 2.
    private boolean warnBannerShown = false;
    private int warnBannerThreshold = 80;
    // v1.0.3 banner slide/fade + temperature colour gradient.
    // warnUiAppliedShown tracks what the views were last told, so
    // the frequent applyWarningUi calls (sim tick, status packets)
    // only animate on an actual show/hide transition.
    private ValueAnimator warnAnim;
    private int warnAnimGen = 0;
    private ValueAnimator tempColorAnim;
    private int tempColorGen = 0;
    private boolean warnUiKnown = false;
    private boolean warnUiAppliedShown = false;
    private int tempDisplayColor = 0;
    private final StringBuilder logBuf = new StringBuilder();

    private final Runnable scanTimeout = new Runnable() {
        @Override public void run() {
            if (scanning) {
                stopScan();
                setStatus("未找到设备");
                log("扫描超时停止");
                updateButton();
            }
        }
    };

    private final Runnable autoReconnect = new Runnable() {
        @Override public void run() {
            if (!simMode && !userDisconnect && !connected && !connecting && !scanning
                    && missingPermissions().isEmpty()) {
                log("自动重新扫描设备");
                startScan();
            }
        }
    };

    private final Runnable rssiPoll = new Runnable() {
        @Override public void run() {
            if (connected && gatt != null) {
                try {
                    gatt.readRemoteRssi();
                } catch (SecurityException ignored) {
                }
                ui.postDelayed(this, 5000);
            }
        }
    };

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        SharedPreferences prefs = getSharedPreferences("settings", MODE_PRIVATE);
        appearancePref = prefs.getInt("appearance", 0);
        monetEnabled = prefs.getBoolean("monet", true);
        customExpanded = prefs.getBoolean("custom_expanded", false);
        hapticEnabled = prefs.getBoolean("haptic_enabled", true);
        hapticStrength = prefs.getInt("haptic_strength", 40);
        hapticStyle = prefs.getInt("haptic_style", 0);
        resolvePalette();
        displayPalette = paletteArray();
        displaySheen = sheenColor();
        statusDotColor = colTertiary;
        buildUi(true);
        BluetoothManager bm =
                (BluetoothManager) getSystemService(Context.BLUETOOTH_SERVICE);
        adapter = (bm != null) ? bm.getAdapter() : null;
        if (adapter == null) {
            setStatus("此设备不支持蓝牙");
            mainButton.setEnabled(false);
        } else {
            setStatus("未连接");
        }
        log("App 启动（控制版 v1.0.3，可发送已确认的控制指令）");
        log("控制器温度为暂定公式：温度 = byte7 − 223.2"
                + "（单点校准 13.8°C↔237，待第二温度点校准）");
        updateButton();
    }

    @Override
    protected void onResume() {
        super.onResume();
        activityResumed = true;
        lastFanFrameNs = 0;
        refreshFanViews();
        ensureFanAnimation();
        if (simMode) startSimTick();
    }

    @Override
    protected void onPause() {
        // Background: stop the fan frame loop to save power. Angles and
        // speeds are kept, so returning resumes without a jump.
        activityResumed = false;
        stopFanAnimation();
        stopSimTick();
        super.onPause();
    }

    @Override
    protected void onDestroy() {
        if (paletteAnimator != null) paletteAnimator.cancel();
        stopFanAnimation();
        ui.removeCallbacks(scanTimeout);
        ui.removeCallbacks(autoReconnect);
        ui.removeCallbacks(rssiPoll);
        stopSimTick();
        stopScanQuietly();
        closeGatt();
        super.onDestroy();
    }

    // System light/dark switch: rebuild only the view layer and restore
    // visible state. GATT connection, parameters and log are untouched.
    @Override
    public void onConfigurationChanged(Configuration newConfig) {
        super.onConfigurationChanged(newConfig);
        rebuildUiPreservingState();
    }

    @Override
    public void onBackPressed() {
        if (settingsOpen) {
            closeSettings();
        } else {
            super.onBackPressed();
        }
    }

    // v1.0.1: while a long-press slider is open, a tap anywhere
    // outside the slider and its number closes it. The gesture is
    // only judged on release: moving past the touch slop (page
    // scrolling) cancels the candidate, so scrolling never closes
    // the slider by accident. The event itself is never consumed,
    // so the tapped control still receives its click.
    @Override
    public boolean dispatchTouchEvent(MotionEvent e) {
        if (openDragIndex >= 0) {
            switch (e.getActionMasked()) {
                case MotionEvent.ACTION_DOWN: {
                    int idx = openDragIndex;
                    outsideTapCandidate =
                            !isTouchInside(dragWraps[idx], e)
                                    && !isTouchInside(customViews[idx], e);
                    outsideTapIndex = idx;
                    outsideTapX = e.getRawX();
                    outsideTapY = e.getRawY();
                    outsideTapAtMs = e.getEventTime();
                    break;
                }
                case MotionEvent.ACTION_MOVE: {
                    if (outsideTapCandidate
                            && (Math.abs(e.getRawX() - outsideTapX) > dp(10)
                            || Math.abs(e.getRawY() - outsideTapY)
                                    > dp(10))) {
                        outsideTapCandidate = false;
                    }
                    break;
                }
                case MotionEvent.ACTION_UP: {
                    // Only close the slider that was open when the
                    // finger went down: a long-press on another
                    // number swaps the open slider mid-gesture and
                    // must not be closed by its own release.
                    if (outsideTapCandidate
                            && openDragIndex == outsideTapIndex
                            && e.getEventTime() - outsideTapAtMs <= 700
                            && Math.abs(e.getRawX() - outsideTapX)
                                    <= dp(10)
                            && Math.abs(e.getRawY() - outsideTapY)
                                    <= dp(10)) {
                        closeDragBar(outsideTapIndex);
                    }
                    outsideTapCandidate = false;
                    break;
                }
                case MotionEvent.ACTION_CANCEL: {
                    outsideTapCandidate = false;
                    break;
                }
                default:
                    break;
            }
        } else {
            outsideTapCandidate = false;
        }
        return super.dispatchTouchEvent(e);
    }

    private boolean isTouchInside(View v, MotionEvent e) {
        if (v == null || v.getVisibility() != View.VISIBLE) return false;
        int[] loc = new int[2];
        v.getLocationOnScreen(loc);
        float x = e.getRawX();
        float y = e.getRawY();
        return x >= loc[0] && x <= loc[0] + v.getWidth()
                && y >= loc[1] && y <= loc[1] + v.getHeight();
    }

    // Rebuild only the view layer (appearance change, system uiMode
    // switch, Monet toggle) and restore visible state. GATT connection,
    // parameters and log are untouched; an open settings panel stays
    // open so colour changes are visible immediately.
    private void rebuildUiPreservingState() {
        final int[] fromPalette = displayPalette != null
                ? displayPalette.clone() : paletteArray();
        final int fromSheen = displaySheen;
        final String status = statusView != null
                ? statusView.getText().toString() : "未连接";
        final String device = deviceView != null
                ? deviceView.getText().toString() : "尚未发现设备";
        final String[] values = new String[valueViews.length];
        for (int i = 0; i < valueViews.length; i++) {
            values[i] = valueViews[i] != null
                    ? valueViews[i].getText().toString() : "--";
        }
        final String[] rpms = new String[rpmViews.length];
        for (int i = 0; i < rpmViews.length; i++) {
            rpms[i] = rpmViews[i] != null
                    ? rpmViews[i].getText().toString() : "--";
        }
        final String temp = tempView != null
                ? tempView.getText().toString() : "--";
        final String raw = rawView != null
                ? rawView.getText().toString() : "等待数据包…";
        final boolean wasLogExpanded = logExpanded;
        resolvePalette();
        statusDotColor = (connected || scanning || connecting)
                ? colMonet : colTertiary;
        buildUi(false);
        statusView.setText(status);
        deviceView.setText(device);
        for (int i = 0; i < values.length; i++) {
            if (!"--".equals(values[i])) {
                valueViews[i].setText(values[i]);
                valueViews[i].setTextSize(i == 5 ? 44 : 30);
                valueViews[i].setTypeface(Typeface.create(
                        "sans-serif-medium", Typeface.NORMAL));
                valueViews[i].setTextColor(i == 5 ? colMonet : colText);
            }
        }
        for (int i = 0; i < rpms.length; i++) {
            if (!"--".equals(rpms[i])) {
                rpmViews[i].setText(rpms[i]);
                rpmViews[i].setTextColor(colText);
            }
        }
        if (!"--".equals(temp) && connected) {
            tempView.setText(temp);
            tempView.setTextSize(40);
            tempView.setTypeface(Typeface.create(
                    "sans-serif-medium", Typeface.NORMAL));
            tempView.setTextColor(colText);
        }
        applyWarningUi(false);
        rawView.setText(raw);
        logView.setText(logBuf.toString());
        if (wasLogExpanded) {
            logExpanded = true;
            logToggle.setText("隐藏");
            logContainer.setVisibility(View.VISIBLE);
        }
        refreshCustomUi();
        refreshSegmented();
        if (simMode) updateSimUi();
        updateButton();
        updateScanningPulse();
        startPaletteTransition(fromPalette, fromSheen);
    }

    // ------------------------------------------------- palette transition

    // One captured colour slot on one view, recorded right after a
    // rebuild (so targets are the new palette's colours).
    private class ColorBinding {
        View view;
        boolean hasText;
        int textTarget;
        GradientDrawable gradient;
        int fillTarget;
        Integer strokeTarget;
        ColorDrawable colorDrawable;
        int bgTarget;
        boolean isSwitch;
    }

    private void captureColorBindings(View v, List<ColorBinding> out) {
        ColorBinding b = new ColorBinding();
        b.view = v;
        if (v instanceof TextView) {
            b.hasText = true;
            b.textTarget = ((TextView) v).getCurrentTextColor();
        }
        android.graphics.drawable.Drawable bg = v.getBackground();
        if (bg instanceof GradientDrawable) {
            b.gradient = (GradientDrawable) bg.mutate();
            ColorStateList fill = b.gradient.getColor();
            b.fillTarget = fill != null
                    ? fill.getDefaultColor() : Color.TRANSPARENT;
            b.strokeTarget = strokeColors.get(bg);
            if (b.strokeTarget == null) {
                b.strokeTarget = strokeColors.get(b.gradient);
            }
        } else if (bg instanceof ColorDrawable) {
            b.colorDrawable = (ColorDrawable) bg.mutate();
            b.bgTarget = b.colorDrawable.getColor();
        }
        b.isSwitch = v instanceof Switch;
        out.add(b);
        if (v instanceof ViewGroup) {
            ViewGroup group = (ViewGroup) v;
            for (int i = 0; i < group.getChildCount(); i++) {
                captureColorBindings(group.getChildAt(i), out);
            }
        }
    }

    // Map a target colour to its interpolated counterpart. Roles that
    // share a colour in the target palette (e.g. track/soft/hairline
    // in dark) start from the first matching role; their starting
    // greys differ by a few units, which is not visible in 300ms.
    // Colours outside the palette (transparent, scrim, switch thumb
    // white in dark) stay as they are.
    private int mapPaletteColor(int target, int[] to, int[] cur) {
        for (int i = 0; i < to.length; i++) {
            if (to[i] == target) return cur[i];
        }
        return target;
    }

    private void applyPaletteFrame(int[] cur, int sheen, int[] to,
                                   List<ColorBinding> bindings) {
        displayPalette = cur;
        displaySheen = sheen;
        for (ColorBinding b : bindings) {
            if (b.hasText) {
                ((TextView) b.view).setTextColor(
                        mapPaletteColor(b.textTarget, to, cur));
            }
            if (b.gradient != null) {
                b.gradient.setColor(
                        mapPaletteColor(b.fillTarget, to, cur));
                if (b.strokeTarget != null) {
                    b.gradient.setStroke(Math.max(1, dp(1) / 2),
                            mapPaletteColor(b.strokeTarget, to, cur));
                }
            } else if (b.colorDrawable != null) {
                b.colorDrawable.setColor(
                        mapPaletteColor(b.bgTarget, to, cur));
            }
            if (b.isSwitch) {
                int[][] states = new int[][]{
                        new int[]{android.R.attr.state_checked},
                        new int[]{-android.R.attr.state_checked}};
                Switch sw = (Switch) b.view;
                sw.setTrackTintList(new ColorStateList(states,
                        new int[]{cur[P_MONET], cur[P_OFF_TRACK]}));
                sw.setThumbTintList(new ColorStateList(states,
                        new int[]{cur[P_ON_ACCENT], Color.WHITE}));
            }
        }
        Window w = getWindow();
        if (w != null) {
            w.setStatusBarColor(cur[P_BG]);
            w.setNavigationBarColor(cur[P_BG]);
            int flags = w.getDecorView().getSystemUiVisibility();
            double lum = (0.299 * Color.red(cur[P_BG])
                    + 0.587 * Color.green(cur[P_BG])
                    + 0.114 * Color.blue(cur[P_BG])) / 255.0;
            if (lum > 0.5) {
                flags |= View.SYSTEM_UI_FLAG_LIGHT_STATUS_BAR;
                flags |= View.SYSTEM_UI_FLAG_LIGHT_NAVIGATION_BAR;
            } else {
                flags &= ~View.SYSTEM_UI_FLAG_LIGHT_STATUS_BAR;
                flags &= ~View.SYSTEM_UI_FLAG_LIGHT_NAVIGATION_BAR;
            }
            w.getDecorView().setSystemUiVisibility(flags);
        }
        // Fan blades/centre/sheen read displayPalette, so they follow
        // the same interpolation; angles and BLE state are untouched.
        refreshFanViews();
        for (SliderView sv : dragSliders) {
            if (sv != null) sv.invalidate();
        }
        if (simTempSlider != null) simTempSlider.invalidate();
        if (hapticStrengthSlider != null) {
            hapticStrengthSlider.invalidate();
        }
    }

    // ~300ms colour interpolation from the palette on screen to the
    // new target palette. Rapid re-switching cancels the running
    // animation (generation guard keeps its end listener from
    // snapping to the old target) and starts from the intermediate
    // colours captured in displayPalette, so nothing flashes and no
    // intermediate colour is left behind.
    private void startPaletteTransition(final int[] from,
                                        final int fromSheen) {
        final int[] to = paletteArray();
        final int toSheen = sheenColor();
        final int gen = ++paletteAnimGeneration;
        if (paletteAnimator != null) {
            paletteAnimator.cancel();
            paletteAnimator = null;
        }
        View content = findViewById(android.R.id.content);
        if (content == null
                || (Arrays.equals(from, to) && fromSheen == toSheen)) {
            displayPalette = to;
            displaySheen = toSheen;
            return;
        }
        final List<ColorBinding> bindings = new ArrayList<>();
        captureColorBindings(content, bindings);
        // Apply the starting colours synchronously so the rebuilt
        // (new-palette) tree never flashes before the first frame.
        applyPaletteFrame(from.clone(), fromSheen, to, bindings);
        final ArgbEvaluator evaluator = new ArgbEvaluator();
        ValueAnimator anim = ValueAnimator.ofFloat(0f, 1f);
        anim.setDuration(300);
        anim.setInterpolator(new AccelerateDecelerateInterpolator());
        anim.addUpdateListener(new ValueAnimator.AnimatorUpdateListener() {
            @Override public void onAnimationUpdate(ValueAnimator a) {
                float f = a.getAnimatedFraction();
                int[] cur = new int[to.length];
                for (int i = 0; i < to.length; i++) {
                    cur[i] = (Integer) evaluator.evaluate(f, from[i], to[i]);
                }
                int sheen = (Integer) evaluator.evaluate(
                        f, fromSheen, toSheen);
                applyPaletteFrame(cur, sheen, to, bindings);
            }
        });
        anim.addListener(new AnimatorListenerAdapter() {
            @Override public void onAnimationEnd(Animator animation) {
                if (gen != paletteAnimGeneration) return;
                paletteAnimator = null;
                // Land exactly on the target palette.
                applyPaletteFrame(to, toSheen, to, bindings);
            }
        });
        paletteAnimator = anim;
        anim.start();
    }

    // ------------------------------------------------------------------ UI

    private TextView makeText(String text, float sp, int color, boolean bold) {
        TextView tv = new TextView(this);
        tv.setText(text);
        tv.setTextSize(sp);
        tv.setTextColor(color);
        tv.setLineSpacing(0, 1.15f);
        if (bold) tv.setTypeface(Typeface.create("sans-serif-medium",
                Typeface.NORMAL));
        return tv;
    }

    private GradientDrawable rounded(int fill, int stroke, float radiusDp) {
        GradientDrawable d = new GradientDrawable();
        d.setShape(GradientDrawable.RECTANGLE);
        d.setColor(fill);
        d.setCornerRadius(dp(Math.round(radiusDp)));
        if (stroke != 0) {
            d.setStroke(Math.max(1, dp(1) / 2), stroke);
            strokeColors.put(d, stroke);
        }
        return d;
    }

    private LinearLayout card() {
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.VERTICAL);
        box.setBackground(rounded(colCard, colHairline, 20));
        box.setElevation(dp(1));
        int p = dp(20);
        box.setPadding(p, dp(18), p, dp(18));
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        lp.topMargin = dp(14);
        box.setLayoutParams(lp);
        return box;
    }

    private View hairline() {
        View v = new View(this);
        v.setBackgroundColor(colHairline);
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, Math.max(1, dp(1) / 2));
        lp.topMargin = dp(14);
        lp.bottomMargin = dp(14);
        v.setLayoutParams(lp);
        return v;
    }

    private void addPressFeedback(final View v) {
        v.setOnTouchListener(new View.OnTouchListener() {
            @Override public boolean onTouch(View view, MotionEvent e) {
                if (e.getAction() == MotionEvent.ACTION_DOWN) {
                    hapticClick();
                    view.animate().scaleX(0.98f).scaleY(0.98f).alpha(0.88f)
                            .setDuration(120)
                            .setInterpolator(new DecelerateInterpolator())
                            .start();
                } else if (e.getAction() == MotionEvent.ACTION_UP
                        || e.getAction() == MotionEvent.ACTION_CANCEL) {
                    view.animate().scaleX(1f).scaleY(1f).alpha(1f)
                            .setDuration(260)
                            .setInterpolator(SPRING)
                            .start();
                }
                return false;
            }
        });
    }

    private void entrance(View v, int index) {
        v.setAlpha(0f);
        v.setTranslationY(dp(14));
        // v1.0.2: explicitly drop any hardware layer the alpha
        // animation created once it ends, so later child updates
        // (slider numbers/bubbles) never paint into a stale layer
        // and leave ghost values behind.
        v.animate().alpha(1f).translationY(0f)
                .setStartDelay(60L * index)
                .setDuration(560)
                .setInterpolator(SPRING_SOFT)
                .withEndAction(new Runnable() {
                    @Override public void run() {
                        v.setAlpha(1f);
                        v.setTranslationY(0f);
                        v.setLayerType(View.LAYER_TYPE_NONE, null);
                        v.invalidate();
                    }
                })
                .start();
    }

    private LinearLayout valueCell(String label, int index) {
        LinearLayout cell = new LinearLayout(this);
        cell.setOrientation(LinearLayout.VERTICAL);
        cell.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        cell.addView(makeText(label, 13, colSecondary, false));
        TextView value = makeText("--", 22, colTertiary, false);
        value.setPadding(0, dp(2), 0, 0);
        valueViews[index] = value;
        cell.addView(value);
        return cell;
    }

    // ------------------------------------------------- spring motion
    // Hand-written damped-spring interpolator (Motion-style spring
    // physics; no AndroidX dependency in this project). zeta 0.75
    // gives a slight ~3% overshoot that settles by t=1, so height
    // animations push neighbouring rows a touch too far and then
    // land, instead of stopping dead like a plain ease-out.
    private static class SpringInterpolator implements Interpolator {
        private final double zeta;
        private final double omega;
        SpringInterpolator(double zeta, double omega) {
            this.zeta = zeta;
            this.omega = omega;
        }
        @Override public float getInterpolation(float t) {
            if (t <= 0f) return 0f;
            if (t >= 1f) return 1f;
            double wd = omega * Math.sqrt(1.0 - zeta * zeta);
            double decay = Math.exp(-zeta * omega * t);
            double f = 1.0 - decay * (Math.cos(wd * t)
                    + zeta / Math.sqrt(1.0 - zeta * zeta)
                    * Math.sin(wd * t));
            return (float) f;
        }
    }

    private static final Interpolator SPRING =
            new SpringInterpolator(0.75, 11.0);
    private static final Interpolator SPRING_SOFT =
            new SpringInterpolator(0.85, 11.0);

    private static float clamp01(float f) {
        return Math.max(0f, Math.min(1f, f));
    }

    // Cancel every animator that references views from the current
    // view layer. Called at the top of buildUi so a rebuild
    // (appearance change) never leaves an animator driving a
    // detached view or snapping the new layer to a stale state.
    private void cancelViewAnimators() {
        for (int i = 0; i < dragAnims.length; i++) {
            dragAnimGen[i]++;
            if (dragAnims[i] != null) {
                dragAnims[i].cancel();
                dragAnims[i] = null;
            }
        }
        warnAnimGen++;
        if (warnAnim != null) {
            warnAnim.cancel();
            warnAnim = null;
        }
        tempColorGen++;
        if (tempColorAnim != null) {
            tempColorAnim.cancel();
            tempColorAnim = null;
        }
        if (customAnim != null) {
            customAnim.cancel();
            customAnim = null;
        }
        warnUiKnown = false;
    }

    private void buildUi(boolean animate) {
        cancelViewAnimators();
        ScrollView root = new ScrollView(this);
        root.setBackgroundColor(colBg);
        root.setFillViewport(true);
        LinearLayout col = new LinearLayout(this);
        col.setOrientation(LinearLayout.VERTICAL);
        col.setPadding(dp(20), dp(28), dp(20), dp(36));
        root.addView(col);
        List<View> sections = new ArrayList<>();

        // Header: eyebrow, large title, quiet subtitle, gear at top right.
        LinearLayout header = new LinearLayout(this);
        header.setOrientation(LinearLayout.HORIZONTAL);
        LinearLayout headerText = new LinearLayout(this);
        headerText.setOrientation(LinearLayout.VERTICAL);
        headerText.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        headerText.addView(makeText("誉风土豆 · 三风扇 PLUS", 13, colSecondary, true));
        TextView title = makeText("风扇控制", 34, colText, true);
        title.setPadding(0, dp(4), 0, 0);
        headerText.addView(title);
        TextView subtitle = makeText("查看状态，并可发送解锁、模式与温控参数指令",
                15, colSecondary, false);
        subtitle.setPadding(0, dp(6), 0, dp(6));
        headerText.addView(subtitle);
        header.addView(headerText);
        TextView gear = makeText("\u2699", 26, colSecondary, false);
        gear.setGravity(Gravity.CENTER);
        gear.setPadding(dp(10), dp(2), dp(2), dp(10));
        gear.setContentDescription("设置");
        gear.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { openSettings(); }
        });
        addPressFeedback(gear);
        header.addView(gear);
        col.addView(header);
        sections.add(header);

        // Status card: dot + status, device details secondary.
        LinearLayout statusCard = card();
        LinearLayout statusRow = new LinearLayout(this);
        statusRow.setOrientation(LinearLayout.HORIZONTAL);
        statusRow.setGravity(Gravity.CENTER_VERTICAL);
        statusDot = new View(this);
        GradientDrawable dot = new GradientDrawable();
        dot.setShape(GradientDrawable.OVAL);
        dot.setColor(statusDotColor);
        statusDot.setBackground(dot);
        LinearLayout.LayoutParams dotLp = new LinearLayout.LayoutParams(dp(9), dp(9));
        dotLp.rightMargin = dp(10);
        statusDot.setLayoutParams(dotLp);
        statusRow.addView(statusDot);
        statusView = makeText("未连接", 17, colText, true);
        statusView.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        statusRow.addView(statusView);
        statusCard.addView(statusRow);
        deviceView = makeText("尚未发现设备", 14, colSecondary, false);
        deviceView.setPadding(dp(19), dp(6), 0, 0);
        statusCard.addView(deviceView);
        col.addView(statusCard);
        sections.add(statusCard);

        // Hero card: current output and controller temperature as the
        // two large primary numbers side by side, with the three fan
        // speeds beneath. Clear hierarchy, black accent; Monet colour
        // stays on the current-output number only.
        LinearLayout heroCard = card();
        // v1.0.2 warning banner at the top of the hero card: pale
        // red fill / red text in light mode, dark red fill / bright
        // red text in dark mode (colDangerSoft/colDanger). Shown
        // while temperature is at/over the warning parameter.
        warnBanner = makeText("", 14, colDanger, true);
        warnBanner.setBackground(rounded(colDangerSoft, 0, 12));
        warnBanner.setPadding(dp(14), dp(10), dp(14), dp(10));
        warnBanner.setText("已达警告温度 " + warnBannerThreshold + "°C");
        warnBanner.setVisibility(
                warnBannerShown ? View.VISIBLE : View.GONE);
        warnBanner.setAlpha(1f);
        warnBanner.setTranslationY(0f);
        warnBanner.setLayerType(View.LAYER_TYPE_NONE, null);
        warnUiAppliedShown = warnBannerShown;
        warnUiKnown = true;
        LinearLayout.LayoutParams bannerLp =
                new LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.MATCH_PARENT,
                        LinearLayout.LayoutParams.WRAP_CONTENT);
        bannerLp.bottomMargin = dp(14);
        heroCard.addView(warnBanner, bannerLp);
        LinearLayout heroRow = new LinearLayout(this);
        heroRow.setOrientation(LinearLayout.HORIZONTAL);
        LinearLayout outputCell = new LinearLayout(this);
        outputCell.setOrientation(LinearLayout.VERTICAL);
        outputCell.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        outputCell.addView(makeText("当前输出", 13, colSecondary, true));
        TextView heroValue = makeText("--", 44, colTertiary, true);
        heroValue.setPadding(0, dp(4), 0, 0);
        heroValue.setSingleLine(true);
        valueViews[5] = heroValue;
        outputCell.addView(heroValue);
        heroRow.addView(outputCell);
        LinearLayout tempCell = new LinearLayout(this);
        tempCell.setOrientation(LinearLayout.VERTICAL);
        tempCell.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        tempCell.addView(makeText("控制器温度", 13, colSecondary, true));
        tempView = makeText("--", 40, colTertiary, true);
        tempDisplayColor = colTertiary;
        tempView.setPadding(0, dp(4), 0, 0);
        tempView.setSingleLine(true);
        tempCell.addView(tempView);
        heroRow.addView(tempCell);
        heroCard.addView(heroRow);
        heroCard.addView(hairline());
        heroCard.addView(makeText("风扇转速", 13, colSecondary, true));
        LinearLayout rpmRow = new LinearLayout(this);
        rpmRow.setOrientation(LinearLayout.HORIZONTAL);
        rpmRow.setPadding(0, dp(10), 0, 0);
        for (int i = 0; i < 3; i++) {
            LinearLayout cell = new LinearLayout(this);
            cell.setOrientation(LinearLayout.VERTICAL);
            cell.setLayoutParams(new LinearLayout.LayoutParams(
                    0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
            cell.addView(makeText("风扇 " + (i + 1) + " · RPM", 13, colSecondary, false));
            rpmViews[i] = makeText("--", 20, colTertiary, false);
            rpmViews[i].setSingleLine(true);
            cell.addView(rpmViews[i]);
            // Fan graphic directly under the RPM number, left-aligned
            // with the label/number column.
            fanViews[i] = new FanView(this, i);
            fanViews[i].setContentDescription("风扇 " + (i + 1) + " 图形");
            LinearLayout.LayoutParams fanLp = new LinearLayout.LayoutParams(
                    dp(60), dp(60));
            fanLp.topMargin = dp(8);
            fanLp.gravity = Gravity.START;
            cell.addView(fanViews[i], fanLp);
            rpmRow.addView(cell);
        }
        heroCard.addView(rpmRow);
        heroCard.addView(buildSimControls());
        col.addView(heroCard);
        sections.add(heroCard);

        // Main parameters: grouped card, two-column grid, hairline separators.
        LinearLayout paramCard = card();
        paramCard.addView(makeText("温控参数", 13, colSecondary, true));
        LinearLayout row1 = new LinearLayout(this);
        row1.setOrientation(LinearLayout.HORIZONTAL);
        row1.setPadding(0, dp(14), 0, 0);
        row1.addView(valueCell("启动温度", 0));
        row1.addView(valueCell("全速温度", 1));
        paramCard.addView(row1);
        paramCard.addView(hairline());
        LinearLayout row2 = new LinearLayout(this);
        row2.setOrientation(LinearLayout.HORIZONTAL);
        row2.addView(valueCell("停机温度", 2));
        row2.addView(valueCell("警告温度", 3));
        paramCard.addView(row2);
        paramCard.addView(hairline());
        LinearLayout row3 = new LinearLayout(this);
        row3.setOrientation(LinearLayout.HORIZONTAL);
        row3.addView(valueCell("初始输出", 4));
        View spacer = new View(this);
        spacer.setLayoutParams(new LinearLayout.LayoutParams(0, 1, 1f));
        row3.addView(spacer);
        paramCard.addView(row3);
        col.addView(paramCard);
        sections.add(paramCard);

        // Mode card: silent / balanced / violent presets (all captured
        // parameter writes), plus unlock and one-tap stop below.
        LinearLayout modeCard = card();
        modeCard.addView(makeText("模式", 13, colSecondary, true));
        LinearLayout modeRow = new LinearLayout(this);
        modeRow.setOrientation(LinearLayout.HORIZONTAL);
        modeRow.setBackground(rounded(colTrack, 0, 12));
        modeRow.setPadding(dp(3), dp(3), dp(3), dp(3));
        LinearLayout.LayoutParams trackLp = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, dp(50));
        trackLp.topMargin = dp(14);
        silentButton = makeSegmentButton("静音");
        silentButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                sendParams(PRESET_SILENT, "静音模式");
            }
        });
        balancedButton = makeSegmentButton("均衡");
        balancedButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                sendParams(PRESET_BALANCED, "均衡模式");
            }
        });
        violentButton = makeSegmentButton("暴力");
        violentButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { confirmViolent(); }
        });
        modeRow.addView(silentButton, new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.MATCH_PARENT, 1f));
        modeRow.addView(balancedButton, new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.MATCH_PARENT, 1f));
        modeRow.addView(violentButton, new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.MATCH_PARENT, 1f));
        modeCard.addView(modeRow, trackLp);
        LinearLayout actionRow = new LinearLayout(this);
        actionRow.setOrientation(LinearLayout.HORIZONTAL);
        LinearLayout.LayoutParams actionLp = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, dp(50));
        actionLp.topMargin = dp(12);
        unlockButton = makeControlButton("解锁设备", false);
        unlockButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { sendUnlockOnly(); }
        });
        LinearLayout.LayoutParams unlockLp = new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.MATCH_PARENT, 1f);
        unlockLp.rightMargin = dp(6);
        actionRow.addView(unlockButton, unlockLp);
        // One-tap stop: restrained red — pale red fill, red text —
        // in keeping with the black/white palette.
        stopButton = makeControlButton("一键关停", false);
        stopButton.setTextColor(colDanger);
        stopButton.setBackground(rounded(colDangerSoft, 0, 14));
        stopButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { confirmStop(); }
        });
        LinearLayout.LayoutParams stopLp = new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.MATCH_PARENT, 1f);
        stopLp.leftMargin = dp(6);
        actionRow.addView(stopButton, stopLp);
        modeCard.addView(actionRow, actionLp);
        col.addView(modeCard);
        sections.add(modeCard);

        // Custom card (v1.0): collapsible. Collapsed shows only the
        // title row with a parameter summary; expanded holds the
        // sync action, five steppers (long-press a number to drag),
        // validation hint and send. Default collapsed, persisted.
        LinearLayout customCard = card();
        LinearLayout customHeader = new LinearLayout(this);
        customHeader.setOrientation(LinearLayout.HORIZONTAL);
        customHeader.setGravity(Gravity.CENTER_VERTICAL);
        customHeader.setPadding(0, dp(2), 0, dp(2));
        TextView customTitle = makeText("自定义", 15, colText, true);
        customHeader.addView(customTitle);
        // Flexible spacer: the summary (collapsed only) and the
        // chevron stay pinned to the right edge in both states, so
        // hiding the summary on expand never moves the chevron
        // (v1.0.1; in v1.0 it jumped next to the title).
        View customSpacer = new View(this);
        customSpacer.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        customHeader.addView(customSpacer);
        customSummary = makeText("", 13, colSecondary, false);
        customSummary.setGravity(Gravity.END);
        customSummary.setPadding(dp(12), 0, dp(4), 0);
        customSummary.setVisibility(
                customExpanded ? View.GONE : View.VISIBLE);
        customHeader.addView(customSummary);
        customChevron = makeText("\u203a", 22, colSecondary, false);
        customChevron.setGravity(Gravity.CENTER);
        customChevron.setLayoutParams(new LinearLayout.LayoutParams(
                dp(28), LinearLayout.LayoutParams.WRAP_CONTENT));
        customChevron.setRotation(customExpanded ? 90f : 0f);
        customHeader.addView(customChevron);
        customHeader.setContentDescription("展开或收起自定义");
        customHeader.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                toggleCustomExpanded();
            }
        });
        addPressFeedback(customHeader);
        customCard.addView(customHeader);
        customBody = new LinearLayout(this);
        customBody.setOrientation(LinearLayout.VERTICAL);
        customBody.setVisibility(
                customExpanded ? View.VISIBLE : View.GONE);
        LinearLayout syncRow = new LinearLayout(this);
        syncRow.setOrientation(LinearLayout.HORIZONTAL);
        syncRow.setGravity(Gravity.CENTER_VERTICAL);
        syncRow.setPadding(0, dp(8), 0, 0);
        TextView dragHint = makeText("长按数字打开滑杆，点外面收起", 13,
                colSecondary, false);
        dragHint.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        syncRow.addView(dragHint);
        TextView syncBtn = makeText("同步当前值", 14, colAccent, false);
        syncBtn.setPadding(dp(12), dp(6), 0, dp(6));
        syncBtn.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { syncCustomFromLast(); }
        });
        addPressFeedback(syncBtn);
        syncRow.addView(syncBtn);
        customBody.addView(syncRow);
        String[] labels = {"停机温度", "启动温度", "全速温度", "警告温度", "初始输出"};
        String[] units = {"°C", "°C", "°C", "°C", "%"};
        for (int i = 0; i < 5; i++) {
            if (i > 0) customBody.addView(hairline());
            customBody.addView(stepperRow(labels[i], units[i], i));
        }
        customHint = makeText("", 13, colSecondary, false);
        customHint.setPadding(0, dp(12), 0, 0);
        customBody.addView(customHint);
        sendCustomButton = makeControlButton("发送参数", true);
        sendCustomButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                sendParams(customValues.clone(), "自定义参数");
            }
        });
        LinearLayout.LayoutParams sendLp = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, dp(52));
        sendLp.topMargin = dp(14);
        customBody.addView(sendCustomButton, sendLp);
        customCard.addView(customBody);
        col.addView(customCard);
        sections.add(customCard);
        refreshCustomUi();

        // Primary action.
        mainButton = new Button(this);
        mainButton.setTextSize(17);
        mainButton.setTypeface(Typeface.create("sans-serif-medium",
                Typeface.NORMAL));
        mainButton.setAllCaps(false);
        mainButton.setStateListAnimator(null);
        mainButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                onMainButton();
            }
        });
        addPressFeedback(mainButton);
        LinearLayout.LayoutParams bp = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, dp(54));
        bp.topMargin = dp(22);
        col.addView(mainButton, bp);
        sections.add(mainButton);

        // Raw data: visually quieter, secondary.
        LinearLayout rawCard = card();
        rawCard.addView(makeText("原始数据", 13, colSecondary, true));
        rawView = makeText("等待数据包…", 12, colSecondary, false);
        rawView.setTypeface(Typeface.MONOSPACE);
        rawView.setPadding(0, dp(10), 0, 0);
        rawCard.addView(rawView);
        col.addView(rawCard);
        sections.add(rawCard);

        // Log: collapsed by default to keep the page calm.
        LinearLayout logCard = card();
        LinearLayout logHeader = new LinearLayout(this);
        logHeader.setOrientation(LinearLayout.HORIZONTAL);
        logHeader.setGravity(Gravity.CENTER_VERTICAL);
        TextView logTitle = makeText("数据包日志", 15, colText, true);
        logTitle.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        logHeader.addView(logTitle);
        logToggle = makeText("显示", 15, colAccent, false);
        logToggle.setPadding(dp(12), dp(6), 0, dp(6));
        logHeader.addView(logToggle);
        logCard.addView(logHeader);

        logContainer = new LinearLayout(this);
        logContainer.setOrientation(LinearLayout.VERTICAL);
        logContainer.setVisibility(View.GONE);
        logScroll = new ScrollView(this);
        logView = makeText("", 11, colSecondary, false);
        logView.setTypeface(Typeface.MONOSPACE);
        logView.setPadding(0, dp(12), 0, dp(4));
        logScroll.addView(logView);
        logContainer.addView(logScroll, new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, dp(220)));
        TextView copyBtn = makeText("复制日志", 15, colAccent, false);
        copyBtn.setGravity(Gravity.CENTER);
        copyBtn.setPadding(0, dp(12), 0, dp(2));
        copyBtn.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                ClipboardManager cm = (ClipboardManager)
                        getSystemService(Context.CLIPBOARD_SERVICE);
                if (cm != null) {
                    cm.setPrimaryClip(ClipData.newPlainText(
                            "yufeng-log", logBuf.toString()));
                    Toast.makeText(MainActivity.this, "日志已复制",
                            Toast.LENGTH_SHORT).show();
                }
            }
        });
        addPressFeedback(copyBtn);
        logContainer.addView(copyBtn);
        logCard.addView(logContainer);
        logHeader.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                toggleLog();
            }
        });
        addPressFeedback(logHeader);
        col.addView(logCard);
        sections.add(logCard);

        TextView footer = makeText("控制版 v1.0.3", 12, colTertiary, false);
        footer.setGravity(Gravity.CENTER);
        footer.setPadding(0, dp(24), 0, 0);
        col.addView(footer);
        sections.add(footer);

        FrameLayout frame = new FrameLayout(this);
        frame.setBackgroundColor(colBg);
        frame.addView(root, new FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT));
        if (settingsOpen) {
            frame.addView(buildSettingsOverlay(false),
                    new FrameLayout.LayoutParams(
                            FrameLayout.LayoutParams.MATCH_PARENT,
                            FrameLayout.LayoutParams.MATCH_PARENT));
        } else {
            settingsOverlay = null;
            settingsPanel = null;
        }
        setContentView(frame);
        if (animate) {
            for (int i = 0; i < sections.size(); i++) {
                entrance(sections.get(i), i);
            }
        }
        // New fan views (first build or view-layer rebuild) take the
        // current palette/angles; the frame loop, if it should be
        // running, continues onto them without dropping BLE state.
        refreshFanViews();
        ensureFanAnimation();
    }


    // ------------------------------------------------------- fan graphics

    // Visual speed mapping: real RPM -> rev/sec for display only.
    // 18,000 RPM -> 2 rev/sec, 9,610 RPM -> ~1.07 rev/sec, 0 -> still.
    private float fanTargetSpeed(int index) {
        if (!connected || fanRpm[index] <= 0) return 0f;
        return Math.min(fanRpm[index], 18000) / 9000f;
    }

    private void refreshFanViews() {
        boolean monetApplied = monetEnabled
                && Build.VERSION.SDK_INT >= 31;
        // Colours come from the palette on screen, so mid-transition
        // the fans interpolate with everything else instead of
        // snapping to the target palette on the next fan frame.
        int[] pal = displayPalette != null
                ? displayPalette : paletteArray();
        for (int i = 0; i < 3; i++) {
            if (fanViews[i] == null) continue;
            boolean spinning = connected
                    && (fanRpm[i] > 0 || fanSpeed[i] > 0.02f);
            int blade = !spinning ? pal[P_TERTIARY]
                    : (darkMode ? pal[P_TEXT] : pal[P_ACCENT]);
            // Centre dot: Monet accent when actually applied, otherwise
            // the contrasting black/white so it stays visible on the
            // blade; quiet grey while disconnected.
            int centre = !connected ? pal[P_TERTIARY]
                    : (monetApplied ? pal[P_MONET] : pal[P_ON_ACCENT]);
            int highlight = displaySheen != 0
                    ? displaySheen : sheenColor();
            fanViews[i].setColours(blade, centre, highlight);
            fanViews[i].invalidate();
        }
    }

    private final Choreographer.FrameCallback fanFrameCallback =
            new Choreographer.FrameCallback() {
        @Override public void doFrame(long frameTimeNs) {
            fanFrameScheduled = false;
            if (!activityResumed || !connected) {
                lastFanFrameNs = 0;
                return;
            }
            float dt = lastFanFrameNs == 0 ? 0f
                    : (frameTimeNs - lastFanFrameNs) / 1_000_000_000f;
            lastFanFrameNs = frameTimeNs;
            if (dt > 0.05f) dt = 0.05f;  // cap hitches, no angle jumps
            boolean keepGoing = false;
            for (int i = 0; i < 3; i++) {
                float target = fanTargetSpeed(i);
                if (dt > 0f) {
                    // Exponential approach (tau ~0.45s): speed changes
                    // ease in/out instead of snapping every packet.
                    float k = 1f - (float) Math.exp(-dt / 0.45f);
                    fanSpeed[i] += (target - fanSpeed[i]) * k;
                    if (target == 0f && fanSpeed[i] < 0.01f) {
                        fanSpeed[i] = 0f;
                    }
                    fanAngle[i] = (fanAngle[i]
                            + fanSpeed[i] * 360f * dt) % 360f;
                }
                if (target > 0f || fanSpeed[i] > 0f) keepGoing = true;
                if (fanViews[i] != null) fanViews[i].invalidate();
            }
            refreshFanViews();
            if (keepGoing) {
                ensureFanAnimation();
            } else {
                lastFanFrameNs = 0;
            }
        }
    };

    private void ensureFanAnimation() {
        if (fanFrameScheduled || !activityResumed || !connected) return;
        boolean needed = false;
        for (int i = 0; i < 3; i++) {
            if (fanTargetSpeed(i) > 0f || fanSpeed[i] > 0f) needed = true;
        }
        if (!needed) return;
        fanFrameScheduled = true;
        Choreographer.getInstance().postFrameCallback(fanFrameCallback);
    }

    private void stopFanAnimation() {
        Choreographer.getInstance()
                .removeFrameCallback(fanFrameCallback);
        fanFrameScheduled = false;
        lastFanFrameNs = 0;
    }

    // Disconnect: fans go grey and still at once, frame loop stops.
    // Angles are kept so reconnecting does not snap the blades.
    private void resetFansForDisconnect() {
        for (int i = 0; i < 3; i++) {
            fanRpm[i] = 0;
            fanSpeed[i] = 0f;
        }
        stopFanAnimation();
        ui.post(new Runnable() {
            @Override public void run() { refreshFanViews(); }
        });
    }

    // Code-drawn three-blade fan matching the app icon: matte blades,
    // flat centre, slight inner sheen for a hint of depth. Drawn in
    // unit coordinates and scaled, so light/dark/Monet recolouring is
    // just a paint change.
    private class FanView extends View {
        private final int index;
        private final Paint bladePaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint sheenPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint centrePaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Path bladePath = new Path();

        FanView(Context context, int index) {
            super(context);
            this.index = index;
            bladePaint.setStyle(Paint.Style.FILL);
            sheenPaint.setStyle(Paint.Style.FILL);
            centrePaint.setStyle(Paint.Style.FILL);
            // One broad curved blade pointing up, leaning clockwise;
            // rotated copies at 120/240 degrees form the three blades.
            bladePath.moveTo(-0.10f, -0.08f);
            bladePath.cubicTo(-0.40f, -0.34f, -0.32f, -0.80f,
                    0.04f, -0.97f);
            bladePath.cubicTo(0.40f, -0.94f, 0.50f, -0.56f,
                    0.35f, -0.27f);
            bladePath.cubicTo(0.24f, -0.09f, 0.10f, -0.02f, 0f, 0f);
            bladePath.close();
        }

        void setColours(int blade, int centre, int sheen) {
            bladePaint.setColor(blade);
            centrePaint.setColor(centre);
            sheenPaint.setColor(sheen);
        }

        @Override
        protected void onDraw(Canvas canvas) {
            super.onDraw(canvas);
            float cx = getWidth() / 2f;
            float cy = getHeight() / 2f;
            float r = Math.min(cx, cy) - dp(2);
            if (r <= 0) return;
            for (int k = 0; k < 3; k++) {
                canvas.save();
                canvas.translate(cx, cy);
                canvas.rotate(fanAngle[index] + k * 120f);
                canvas.scale(r, r);
                canvas.drawPath(bladePath, bladePaint);
                // Smaller, slightly rotated copy as a soft sheen.
                canvas.save();
                canvas.rotate(-7f);
                canvas.scale(0.76f, 0.76f);
                canvas.drawPath(bladePath, sheenPaint);
                canvas.restore();
                canvas.restore();
            }
            // Flat centre hub in blade colour, small Monet/contrast dot.
            canvas.drawCircle(cx, cy, r * 0.17f, bladePaint);
            canvas.drawCircle(cx, cy, r * 0.06f, centrePaint);
        }
    }

    // ------------------------------------------------------------ settings

    private void openSettings() {
        if (settingsOpen) return;
        settingsOpen = true;
        ViewGroup frame = (ViewGroup) getWindow().getDecorView()
                .findViewById(android.R.id.content);
        // content view is our FrameLayout (first child)
        ViewGroup rootFrame = (ViewGroup) frame.getChildAt(0);
        rootFrame.addView(buildSettingsOverlay(true),
                new FrameLayout.LayoutParams(
                        FrameLayout.LayoutParams.MATCH_PARENT,
                        FrameLayout.LayoutParams.MATCH_PARENT));
    }

    private void closeSettings() {
        if (!settingsOpen || settingsOverlay == null) {
            settingsOpen = false;
            return;
        }
        settingsOpen = false;
        final FrameLayout overlay = settingsOverlay;
        final LinearLayout panel = settingsPanel;
        settingsOverlay = null;
        settingsPanel = null;
        if (panel != null) {
            panel.animate().translationY(panel.getHeight())
                    .setDuration(300)
                    .setInterpolator(SPRING_SOFT)
                    .start();
        }
        overlay.animate().alpha(0f).setDuration(260)
                .withEndAction(new Runnable() {
                    @Override public void run() {
                        ViewGroup parent = (ViewGroup) overlay.getParent();
                        if (parent != null) parent.removeView(overlay);
                    }
                }).start();
    }

    // Monet switch colours (v0.7.1): replace the system Switch default
    // teal. On-track uses colMonet, which is already the Monet accent1
    // shade (600 light / 200 dark) when Monet is on and Android 12+,
    // and falls back to the black/white accent otherwise. Off-track is
    // grey. Thumb contrasts with the track in every state. The panel
    // is rebuilt on appearance/Monet changes, so tints always follow
    // the current palette.
    private void styleMonetSwitch(Switch sw) {
        int offTrack = darkMode
                ? Color.rgb(72, 72, 74)       // #48484A
                : Color.rgb(199, 199, 204);   // #C7C7CC
        int[][] states = new int[][]{
                new int[]{android.R.attr.state_checked},
                new int[]{-android.R.attr.state_checked}};
        sw.setTrackTintList(new ColorStateList(states,
                new int[]{colMonet, offTrack}));
        sw.setThumbTintList(new ColorStateList(states,
                new int[]{colOnAccent, Color.WHITE}));
    }

    private FrameLayout buildSettingsOverlay(boolean animateIn) {
        FrameLayout overlay = new FrameLayout(this);
        overlay.setBackgroundColor(Color.argb(90, 0, 0, 0));
        overlay.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { closeSettings(); }
        });

        LinearLayout panel = new LinearLayout(this);
        panel.setOrientation(LinearLayout.VERTICAL);
        GradientDrawable panelBg = new GradientDrawable();
        panelBg.setShape(GradientDrawable.RECTANGLE);
        panelBg.setColor(colCard);
        float r = dp(24);
        panelBg.setCornerRadii(new float[]{r, r, r, r, 0, 0, 0, 0});
        panel.setBackground(panelBg);
        panel.setPadding(dp(22), dp(10), dp(22), dp(22));
        panel.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { /* consume */ }
        });

        // Drag handle + swipe-down to close.
        View handle = new View(this);
        GradientDrawable handleBg = new GradientDrawable();
        handleBg.setShape(GradientDrawable.RECTANGLE);
        handleBg.setColor(colTertiary);
        handleBg.setCornerRadius(dp(3));
        handle.setBackground(handleBg);
        LinearLayout.LayoutParams handleLp = new LinearLayout.LayoutParams(
                dp(40), dp(5));
        handleLp.gravity = Gravity.CENTER_HORIZONTAL;
        handleLp.bottomMargin = dp(8);
        panel.addView(handle, handleLp);
        attachSwipeDown(panel);

        LinearLayout headRow = new LinearLayout(this);
        headRow.setOrientation(LinearLayout.HORIZONTAL);
        headRow.setGravity(Gravity.CENTER_VERTICAL);
        TextView headTitle = makeText("设置", 20, colText, true);
        headTitle.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        headRow.addView(headTitle);
        TextView closeBtn = makeText("\u2715", 18, colSecondary, false);
        closeBtn.setGravity(Gravity.CENTER);
        closeBtn.setPadding(dp(12), dp(6), dp(2), dp(6));
        closeBtn.setContentDescription("关闭设置");
        closeBtn.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { closeSettings(); }
        });
        addPressFeedback(closeBtn);
        headRow.addView(closeBtn);
        panel.addView(headRow);

        ScrollView scroll = new ScrollView(this);
        LinearLayout body = new LinearLayout(this);
        body.setOrientation(LinearLayout.VERTICAL);
        scroll.addView(body);
        panel.addView(scroll, new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f));

        // Appearance segmented control.
        TextView appearanceLabel = makeText("外观", 13, colSecondary, true);
        appearanceLabel.setPadding(0, dp(16), 0, 0);
        body.addView(appearanceLabel);
        LinearLayout appearanceRow = new LinearLayout(this);
        appearanceRow.setOrientation(LinearLayout.HORIZONTAL);
        appearanceRow.setBackground(rounded(colTrack, 0, 12));
        appearanceRow.setPadding(dp(3), dp(3), dp(3), dp(3));
        String[] appearanceNames = {"跟随系统", "浅色", "深色"};
        for (int i = 0; i < 3; i++) {
            final int index = i;
            Button b = makeSegmentButton(appearanceNames[i]);
            b.setTextSize(15);
            b.setOnClickListener(new View.OnClickListener() {
                @Override public void onClick(View v) {
                    if (appearancePref == index) return;
                    appearancePref = index;
                    getSharedPreferences("settings", MODE_PRIVATE).edit()
                            .putInt("appearance", index).apply();
                    rebuildUiPreservingState();
                }
            });
            appearanceButtons[i] = b;
            styleSegment(b, appearancePref == i);
            appearanceRow.addView(b, new LinearLayout.LayoutParams(
                    0, LinearLayout.LayoutParams.MATCH_PARENT, 1f));
        }
        LinearLayout.LayoutParams appearanceLp = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, dp(48));
        appearanceLp.topMargin = dp(10);
        body.addView(appearanceRow, appearanceLp);

        body.addView(hairline());

        // Monet toggle.
        LinearLayout monetRow = new LinearLayout(this);
        monetRow.setOrientation(LinearLayout.HORIZONTAL);
        monetRow.setGravity(Gravity.CENTER_VERTICAL);
        LinearLayout monetText = new LinearLayout(this);
        monetText.setOrientation(LinearLayout.VERTICAL);
        monetText.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        monetText.addView(makeText("莫奈取色", 16, colText, false));
        monetText.addView(makeText("点缀色跟随壁纸", 13, colSecondary, false));
        monetRow.addView(monetText);
        Switch monetSwitch = new Switch(this);
        monetSwitch.setShowText(false);
        monetSwitch.setChecked(monetEnabled);
        styleMonetSwitch(monetSwitch);
        monetSwitch.setOnCheckedChangeListener(
                new CompoundButton.OnCheckedChangeListener() {
                    @Override public void onCheckedChanged(
                            CompoundButton buttonView, boolean isChecked) {
                        if (monetEnabled == isChecked) return;
                        monetEnabled = isChecked;
                        getSharedPreferences("settings", MODE_PRIVATE).edit()
                                .putBoolean("monet", isChecked).apply();
                        rebuildUiPreservingState();
                    }
                });
        monetRow.addView(monetSwitch);
        body.addView(monetRow);

        body.addView(hairline());

        // Simulation mode toggle (v1.0): virtual connection with
        // auto/manual temperature; turning it on disconnects the
        // real BLE device, off restores the real scan state.
        LinearLayout simRow = new LinearLayout(this);
        simRow.setOrientation(LinearLayout.HORIZONTAL);
        simRow.setGravity(Gravity.CENTER_VERTICAL);
        LinearLayout simText = new LinearLayout(this);
        simText.setOrientation(LinearLayout.VERTICAL);
        simText.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        simText.addView(makeText("模拟模式", 16, colText, false));
        simText.addView(makeText("设备不在身边时预览效果",
                13, colSecondary, false));
        simRow.addView(simText);
        Switch simSwitch = new Switch(this);
        simSwitch.setShowText(false);
        simSwitch.setChecked(simMode);
        styleMonetSwitch(simSwitch);
        simSwitch.setOnCheckedChangeListener(
                new CompoundButton.OnCheckedChangeListener() {
                    @Override public void onCheckedChanged(
                            CompoundButton buttonView, boolean isChecked) {
                        setSimMode(isChecked);
                    }
                });
        simRow.addView(simSwitch);
        body.addView(simRow);

        body.addView(hairline());

        // Haptics (v1.0), modelled on vivo's touch-feedback page:
        // master switch, strength slider (low-high), crisp/soft style.
        body.addView(makeText("触感反馈", 13, colSecondary, true));
        LinearLayout hapticRow = new LinearLayout(this);
        hapticRow.setOrientation(LinearLayout.HORIZONTAL);
        hapticRow.setGravity(Gravity.CENTER_VERTICAL);
        hapticRow.setPadding(0, dp(10), 0, 0);
        LinearLayout hapticText = new LinearLayout(this);
        hapticText.setOrientation(LinearLayout.VERTICAL);
        hapticText.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        hapticText.addView(makeText("触感反馈", 16, colText, false));
        hapticText.addView(makeText("点击、滑动和长按操作有振动反馈",
                13, colSecondary, false));
        hapticRow.addView(hapticText);
        final LinearLayout hapticDetail = new LinearLayout(this);
        hapticDetail.setOrientation(LinearLayout.VERTICAL);
        hapticDetail.setAlpha(hapticEnabled ? 1f : 0.4f);
        Switch hapticSwitch = new Switch(this);
        hapticSwitch.setShowText(false);
        hapticSwitch.setChecked(hapticEnabled);
        styleMonetSwitch(hapticSwitch);
        hapticSwitch.setOnCheckedChangeListener(
                new CompoundButton.OnCheckedChangeListener() {
                    @Override public void onCheckedChanged(
                            CompoundButton buttonView, boolean isChecked) {
                        hapticEnabled = isChecked;
                        getSharedPreferences("settings", MODE_PRIVATE)
                                .edit().putBoolean("haptic_enabled",
                                        isChecked).apply();
                        hapticDetail.setAlpha(isChecked ? 1f : 0.4f);
                        if (isChecked) hapticClick();
                    }
                });
        hapticRow.addView(hapticSwitch);
        body.addView(hapticRow);

        TextView strengthLabel = makeText("触感强度", 13,
                colSecondary, true);
        strengthLabel.setPadding(0, dp(18), 0, 0);
        hapticDetail.addView(strengthLabel);
        LinearLayout strengthEnds = new LinearLayout(this);
        strengthEnds.setOrientation(LinearLayout.HORIZONTAL);
        TextView lowText = makeText("低", 14, colText, false);
        lowText.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        strengthEnds.addView(lowText);
        strengthEnds.addView(makeText("高", 14, colText, false));
        strengthEnds.setPadding(0, dp(8), 0, 0);
        hapticDetail.addView(strengthEnds);
        hapticStrengthSlider = new SliderView(this, 0, 100,
                hapticStrength, "");
        hapticStrengthSlider.setListener(new SliderListener() {
            private int lastTick = -1;
            @Override public void onValue(float v, boolean fromUser) {
                hapticStrength = Math.round(v);
                getSharedPreferences("settings", MODE_PRIVATE).edit()
                        .putInt("haptic_strength", hapticStrength)
                        .apply();
                int bucket = hapticStrength / 10;
                if (fromUser && bucket != lastTick) {
                    lastTick = bucket;
                    hapticTick();
                }
            }
            @Override public void onRelease(float v) {
                hapticClick();
            }
        });
        hapticDetail.addView(hapticStrengthSlider,
                new LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.MATCH_PARENT, dp(56)));

        TextView styleLabel = makeText("触感风格", 13,
                colSecondary, true);
        styleLabel.setPadding(0, dp(14), 0, 0);
        hapticDetail.addView(styleLabel);
        LinearLayout styleRow = new LinearLayout(this);
        styleRow.setOrientation(LinearLayout.HORIZONTAL);
        styleRow.setBackground(rounded(colTrack, 0, 12));
        styleRow.setPadding(dp(3), dp(3), dp(3), dp(3));
        final Button[] styleButtons = new Button[2];
        String[] styleNames = {"清脆", "柔和"};
        for (int i = 0; i < 2; i++) {
            final int index = i;
            Button b = makeSegmentButton(styleNames[i]);
            b.setTextSize(15);
            b.setOnClickListener(new View.OnClickListener() {
                @Override public void onClick(View v) {
                    hapticStyle = index;
                    getSharedPreferences("settings", MODE_PRIVATE)
                            .edit().putInt("haptic_style", index)
                            .apply();
                    styleSegment(styleButtons[0], hapticStyle == 0);
                    styleSegment(styleButtons[1], hapticStyle == 1);
                    hapticClick();
                }
            });
            styleButtons[i] = b;
            styleSegment(b, hapticStyle == i);
            styleRow.addView(b, new LinearLayout.LayoutParams(
                    0, LinearLayout.LayoutParams.MATCH_PARENT, 1f));
        }
        LinearLayout.LayoutParams styleLp = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, dp(48));
        styleLp.topMargin = dp(10);
        hapticDetail.addView(styleRow, styleLp);
        body.addView(hapticDetail);

        body.addView(hairline());

        // Device info.
        body.addView(makeText("设备信息", 13, colSecondary, true));
        settingsInfoView = makeText("", 15, colText, false);
        settingsInfoView.setPadding(0, dp(10), 0, 0);
        settingsInfoView.setLineSpacing(0, 1.5f);
        body.addView(settingsInfoView);
        refreshSettingsInfo();

        TextView version = makeText("誉风土豆风扇控制 v1.0.3", 12,
                colTertiary, false);
        version.setGravity(Gravity.CENTER);
        version.setPadding(0, dp(26), 0, dp(2));
        body.addView(version);

        int panelHeight = (int) (getResources().getDisplayMetrics()
                .heightPixels * 0.82f);
        FrameLayout.LayoutParams panelLp = new FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT, panelHeight);
        panelLp.gravity = Gravity.BOTTOM;
        overlay.addView(panel, panelLp);

        settingsOverlay = overlay;
        settingsPanel = panel;
        if (animateIn) {
            overlay.setAlpha(0f);
            overlay.animate().alpha(1f).setDuration(240).start();
            panel.setTranslationY(panelHeight);
            panel.animate().translationY(0f).setDuration(420)
                    .setInterpolator(SPRING_SOFT).start();
        }
        return overlay;
    }

    private void attachSwipeDown(final LinearLayout panel) {
        panel.setOnTouchListener(new View.OnTouchListener() {
            private float startY = -1f;
            private float dragY = 0f;
            @Override public boolean onTouch(View v, MotionEvent e) {
                switch (e.getActionMasked()) {
                    case MotionEvent.ACTION_DOWN:
                        startY = e.getRawY();
                        dragY = 0f;
                        return false;
                    case MotionEvent.ACTION_MOVE:
                        if (startY < 0) return false;
                        dragY = Math.max(0f, e.getRawY() - startY);
                        // Only drag from the top area of the panel so
                        // inner scrolling still works.
                        if (e.getY() - dragY > dp(72) && dragY < dp(8)) {
                            return false;
                        }
                        if (dragY > dp(8)) {
                            panel.setTranslationY(dragY);
                            return true;
                        }
                        return false;
                    case MotionEvent.ACTION_UP:
                    case MotionEvent.ACTION_CANCEL:
                        if (dragY > dp(90)) {
                            closeSettings();
                        } else if (dragY > 0) {
                            panel.animate().translationY(0f)
                                    .setDuration(320)
                                    .setInterpolator(SPRING)
                                    .start();
                        }
                        startY = -1f;
                        dragY = 0f;
                        return false;
                    default:
                        return false;
                }
            }
        });
    }

    private void refreshSettingsInfo() {
        if (settingsInfoView == null) return;
        ui.post(new Runnable() {
            @Override public void run() {
                if (settingsInfoView == null) return;
                if (!connected && !connecting) {
                    settingsInfoView.setText("未连接");
                    settingsInfoView.setTextColor(colSecondary);
                    return;
                }
                String mode = "未知";
                if (lastParams != null) {
                    if (Arrays.equals(lastParams, PRESET_SILENT)) {
                        mode = "静音";
                    } else if (Arrays.equals(lastParams, PRESET_BALANCED)) {
                        mode = "均衡";
                    } else if (Arrays.equals(lastParams, PRESET_VIOLENT)) {
                        mode = "暴力";
                    } else if (Arrays.equals(lastParams, PARAMS_STOP)) {
                        mode = "已关停";
                    } else {
                        mode = "自定义";
                    }
                }
                String rssi = hasRssi ? (lastRssi + " dBm") : "-- dBm";
                settingsInfoView.setTextColor(colText);
                settingsInfoView.setText("设备名  " + deviceName
                        + "\n连接状态  " + (simMode ? "模拟模式（虚拟连接）"
                                : connected ? "已连接" : "连接中")
                        + "\n信号强度  " + rssi
                        + "\n当前模式  " + mode);
            }
        });
    }

    private Button makeControlButton(String text, boolean primary) {
        Button b = new Button(this);
        b.setText(text);
        b.setTextSize(16);
        b.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        b.setAllCaps(false);
        b.setStateListAnimator(null);
        b.setTextColor(primary ? colOnAccent : colText);
        b.setBackground(primary ? rounded(colAccent, 0, 14)
                : rounded(colSoft, 0, 14));
        addPressFeedback(b);
        return b;
    }

    private Button makeSegmentButton(String text) {
        Button b = new Button(this);
        b.setText(text);
        b.setTextSize(16);
        b.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        b.setAllCaps(false);
        b.setStateListAnimator(null);
        b.setTextColor(colSecondary);
        b.setBackground(rounded(Color.TRANSPARENT, 0, 10));
        addPressFeedback(b);
        return b;
    }

    // Selected segment gets a black capsule; selection follows the
    // parameters the device last reported (preset match), else none
    // (custom values, or the one-tap-stop parameters).
    private void refreshSegmented() {
        if (silentButton == null || balancedButton == null
                || violentButton == null) return;
        boolean sil = lastParams != null
                && Arrays.equals(lastParams, PRESET_SILENT);
        boolean bal = lastParams != null
                && Arrays.equals(lastParams, PRESET_BALANCED);
        boolean vio = lastParams != null
                && Arrays.equals(lastParams, PRESET_VIOLENT);
        styleSegment(silentButton, sil);
        styleSegment(balancedButton, bal);
        styleSegment(violentButton, vio);
    }

    private void styleSegment(Button b, boolean selected) {
        b.setTextColor(selected ? colOnAccent : colSecondary);
        b.setBackground(rounded(selected ? colAccent : Color.TRANSPARENT,
                0, 10));
    }

    private Button makeStepperButton(String text) {
        Button b = new Button(this);
        b.setText(text);
        b.setTextSize(20);
        b.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        b.setAllCaps(false);
        b.setStateListAnimator(null);
        b.setTextColor(colText);
        GradientDrawable circle = new GradientDrawable();
        circle.setShape(GradientDrawable.OVAL);
        circle.setColor(colSoft);
        b.setBackground(circle);
        b.setPadding(0, 0, 0, 0);
        addPressFeedback(b);
        return b;
    }

    // One custom parameter row (v1.0, reworked in v1.0.1):
    // - value + steppers for fine adjustment, plus a slider hidden
    // under the number that fades in on a ~400ms long-press of the
    // number and then STAYS open after the finger lifts, so it can
    // be dragged at leisure. Tapping outside it or tapping its
    // number again closes it; opening another closes this one.
    // The slider is absolute (tap the track, the thumb jumps
    // there), its range is the value at open time +/-30 clamped to
    // 0-120 / 0-100, it ticks haptically per unit, blocks page
    // scrolling while dragged, and never widens at the ends.
    // Nothing is sent until 发送参数 is tapped, as before.
    private LinearLayout stepperRow(String label, final String unit,
                                    final int index) {
        LinearLayout container = new LinearLayout(this);
        container.setOrientation(LinearLayout.VERTICAL);
        LinearLayout row = new LinearLayout(this);
        row.setOrientation(LinearLayout.HORIZONTAL);
        row.setGravity(Gravity.CENTER_VERTICAL);
        row.setPadding(0, dp(6), 0, dp(6));
        TextView name = makeText(label, 15, colText, false);
        name.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        row.addView(name);
        Button minus = makeStepperButton("\u2212");
        minus.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { stepCustom(index, -1); }
        });
        row.addView(minus, new LinearLayout.LayoutParams(dp(40), dp(40)));
        customViews[index] = makeText("--", 19, colText, true);
        customViews[index].setGravity(Gravity.CENTER);
        // v1.0.2: opaque card-colour background + no layer, so a
        // changed number fully repaints its bounds instead of
        // leaving the old digits ghosting over the transparent
        // parent (seen in Z's video while dragging).
        customViews[index].setBackgroundColor(colCard);
        customViews[index].setLayerType(View.LAYER_TYPE_NONE, null);
        customViews[index].setContentDescription(label + "，长按拖动调整");
        attachLongPressDrag(customViews[index], index);
        row.addView(customViews[index],
                new LinearLayout.LayoutParams(dp(72),
                        LinearLayout.LayoutParams.WRAP_CONTENT));
        Button plus = makeStepperButton("+");
        plus.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { stepCustom(index, 1); }
        });
        row.addView(plus, new LinearLayout.LayoutParams(dp(40), dp(40)));
        container.addView(row);
        dragWraps[index] = new LinearLayout(this);
        dragWraps[index].setOrientation(LinearLayout.VERTICAL);
        dragWraps[index].setBackgroundColor(colCard);
        dragWraps[index].setLayerType(View.LAYER_TYPE_NONE, null);
        dragWraps[index].setAlpha(1f);
        dragWraps[index].setTranslationY(0f);
        int max = (index == 4) ? 100 : 120;
        // Restore an already-open slider across view-layer rebuilds
        // (appearance change) with the range it was opened with.
        boolean restoreOpen = openDragIndex == index;
        int rangeMin = restoreOpen ? dragRangeMin[index] : 0;
        int rangeMax = restoreOpen ? dragRangeMax[index] : max;
        dragWraps[index].setVisibility(
                restoreOpen ? View.VISIBLE : View.GONE);
        dragWrapShownTarget[index] = restoreOpen;
        dragSliders[index] = new SliderView(this, rangeMin, rangeMax,
                customValues[index], unit);
        dragSliders[index].setTouchable(true);
        dragSliders[index].setShowMinMax(true);
        dragSliders[index].setListener(new SliderListener() {
            @Override public void onValue(float value, boolean fromUser) {
                int v = Math.round(value);
                if (v != customValues[index]) {
                    customValues[index] = v;
                    refreshCustomUi();
                    hapticTick();
                }
            }
            @Override public void onRelease(float value) {
                // Stays open (v1.0.1); nothing to do on release.
            }
        });
        dragWraps[index].addView(dragSliders[index],
                new LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.MATCH_PARENT, dp(72)));
        container.addView(dragWraps[index]);
        return container;
    }

    // Long-press a number (~400ms) to open its slider; the slider
    // then stays open after release (v1.0.1). A short tap on the
    // number of the already-open slider closes it. Moving before
    // the long-press fires cancels it, so page scrolling starting
    // on a number still works (the ScrollView intercepts and this
    // view receives ACTION_CANCEL).
    private void attachLongPressDrag(final TextView number,
                                     final int index) {
        number.setOnTouchListener(new View.OnTouchListener() {
            @Override public boolean onTouch(View v, MotionEvent e) {
                switch (e.getActionMasked()) {
                    case MotionEvent.ACTION_DOWN: {
                        dragTouchDown[index] = true;
                        dragOpenedThisTouch[index] = false;
                        dragStartX[index] = e.getRawX();
                        dragStartY[index] = e.getRawY();
                        dragDownAtMs[index] = e.getEventTime();
                        if (dragTimers[index] != null) {
                            ui.removeCallbacks(dragTimers[index]);
                        }
                        dragTimers[index] = new Runnable() {
                            @Override public void run() {
                                if (!dragTouchDown[index]) return;
                                dragOpenedThisTouch[index] = true;
                                if (openDragIndex != index) {
                                    openDragBar(index);
                                    hapticLongPress();
                                }
                            }
                        };
                        ui.postDelayed(dragTimers[index], 400);
                        return true;
                    }
                    case MotionEvent.ACTION_MOVE: {
                        if (!dragOpenedThisTouch[index]
                                && (Math.abs(e.getRawX()
                                        - dragStartX[index]) > dp(10)
                                || Math.abs(e.getRawY()
                                        - dragStartY[index]) > dp(10))) {
                            if (dragTimers[index] != null) {
                                ui.removeCallbacks(dragTimers[index]);
                            }
                        }
                        return true;
                    }
                    case MotionEvent.ACTION_UP: {
                        dragTouchDown[index] = false;
                        if (dragTimers[index] != null) {
                            ui.removeCallbacks(dragTimers[index]);
                        }
                        // Short tap on the open slider's own number
                        // closes it. A release right after the
                        // long-press opened it must not.
                        boolean tap = !dragOpenedThisTouch[index]
                                && e.getEventTime()
                                        - dragDownAtMs[index] < 400
                                && Math.abs(e.getRawX()
                                        - dragStartX[index]) <= dp(10)
                                && Math.abs(e.getRawY()
                                        - dragStartY[index]) <= dp(10);
                        if (tap && openDragIndex == index) {
                            closeDragBar(index);
                        }
                        return true;
                    }
                    case MotionEvent.ACTION_CANCEL: {
                        dragTouchDown[index] = false;
                        if (dragTimers[index] != null) {
                            ui.removeCallbacks(dragTimers[index]);
                        }
                        return true;
                    }
                    default:
                        return false;
                }
            }
        });
    }

    // Open one slider (closing any other): range is the current
    // value +/-30 clamped to the parameter's global range, end
    // labels show that actual range, and dragging to an end does
    // not widen it.
    // v1.0.3: show/hide is a spring height animation (~300ms,
    // slight overshoot) with fade, rise and a small scale on the
    // slider (bubble/thumb micro-interaction), replacing
    // v1.0.2's instant show/hide which felt hard. The v1.0.1
    // ghosting came from a fade-out left semi-transparent while
    // the next slider opened; here every wrap animates its own
    // height in its own row (opaque card-colour background, full
    // repaint), interruptions cancel through a generation guard,
    // and the end state always resets alpha/translation/scale,
    // drops any hardware layer and settles height to
    // WRAP_CONTENT, so no residue can linger.

    // Instant settle (rebuild / custom-card toggle): cancel any
    // running animation and snap to a clean end state.
    private void settleDragWrap(int index, boolean shown) {
        dragAnimGen[index]++;
        if (dragAnims[index] != null) {
            dragAnims[index].cancel();
            dragAnims[index] = null;
        }
        dragWrapShownTarget[index] = shown;
        LinearLayout wrap = dragWraps[index];
        if (wrap == null) return;
        wrap.animate().cancel();
        wrap.setVisibility(shown ? View.VISIBLE : View.GONE);
        wrap.setAlpha(1f);
        wrap.setTranslationY(0f);
        wrap.setLayerType(View.LAYER_TYPE_NONE, null);
        wrap.getLayoutParams().height =
                ViewGroup.LayoutParams.WRAP_CONTENT;
        if (dragSliders[index] != null) {
            dragSliders[index].setScaleX(1f);
            dragSliders[index].setScaleY(1f);
            dragSliders[index].setLayerType(
                    View.LAYER_TYPE_NONE, null);
            dragSliders[index].invalidate();
        }
        wrap.requestLayout();
        wrap.invalidate();
    }

    // Force every slider wrap except keepIndex fully hidden with
    // no animation residue. Used when the custom card itself
    // expands/collapses, where a running slider animation would
    // fight the card height animation.
    private void normalizeDragWraps(int keepIndex) {
        for (int i = 0; i < dragWraps.length; i++) {
            if (i == keepIndex) continue;
            if (dragWraps[i] == null) continue;
            settleDragWrap(i, false);
        }
    }

    // v1.0.2: if the custom-card height animation is still
    // running (or was interrupted) when a slider opens/closes,
    // the body kept an explicit height smaller than its content
    // and the lower rows overlapped. Settle to WRAP_CONTENT so
    // every row always gets its real height.
    private void settleCustomBodyHeight() {
        if (customAnim != null) {
            customAnim.cancel();
            customAnim = null;
        }
        if (customBody != null && customExpanded) {
            customBody.setVisibility(View.VISIBLE);
            customBody.setAlpha(1f);
            customBody.setLayerType(View.LAYER_TYPE_NONE, null);
            customBody.getLayoutParams().height =
                    ViewGroup.LayoutParams.WRAP_CONTENT;
            customBody.requestLayout();
        }
    }

    private void animateDragWrap(final int index, final boolean show) {
        final LinearLayout wrap = dragWraps[index];
        if (wrap == null) return;
        if (dragWrapShownTarget[index] == show
                && dragAnims[index] != null) {
            return;  // already heading to this state
        }
        dragWrapShownTarget[index] = show;
        final int gen = ++dragAnimGen[index];
        if (dragAnims[index] != null) {
            dragAnims[index].cancel();
            dragAnims[index] = null;
        }
        wrap.animate().cancel();
        final SliderView slider = dragSliders[index];
        final int targetH = dp(72);
        final int startH = wrap.getVisibility() == View.VISIBLE
                ? (wrap.getLayoutParams().height >= 0
                        ? wrap.getLayoutParams().height
                        : Math.max(0, wrap.getHeight()))
                : 0;
        final float startAlpha = wrap.getVisibility() == View.VISIBLE
                ? wrap.getAlpha() : 0f;
        final float startTrans = wrap.getVisibility() == View.VISIBLE
                ? wrap.getTranslationY() : dp(8);
        final float startScale = slider != null
                ? slider.getScaleX() : 1f;
        if (show) wrap.setVisibility(View.VISIBLE);
        wrap.setLayerType(View.LAYER_TYPE_NONE, null);
        if (slider != null) {
            slider.setLayerType(View.LAYER_TYPE_NONE, null);
        }
        ValueAnimator anim = ValueAnimator.ofFloat(0f, 1f);
        anim.setDuration(show ? 320 : 280);
        anim.setInterpolator(SPRING);
        anim.addUpdateListener(new ValueAnimator.AnimatorUpdateListener() {
            @Override public void onAnimationUpdate(ValueAnimator a) {
                if (gen != dragAnimGen[index]) return;
                float eased = a.getAnimatedFraction();
                float clamped = clamp01(eased);
                int endH = show ? targetH : 0;
                int h = Math.round(startH + (endH - startH) * eased);
                wrap.getLayoutParams().height = Math.max(0, h);
                wrap.setAlpha(startAlpha
                        + ((show ? 1f : 0f) - startAlpha) * clamped);
                float endTrans = show ? 0f : -dp(6);
                wrap.setTranslationY(startTrans
                        + (endTrans - startTrans) * eased);
                if (slider != null) {
                    if (slider.getWidth() > 0) {
                        slider.setPivotX(slider.getWidth() / 2f);
                        slider.setPivotY(dp(36));
                    }
                    float endScale = show ? 1f : 0.97f;
                    float scale = startScale
                            + (endScale - startScale) * clamped;
                    slider.setScaleX(scale);
                    slider.setScaleY(scale);
                    slider.invalidate();
                }
                wrap.requestLayout();
                wrap.invalidate();
            }
        });
        anim.addListener(new AnimatorListenerAdapter() {
            @Override public void onAnimationEnd(Animator a) {
                if (gen != dragAnimGen[index]) return;
                dragAnims[index] = null;
                settleDragWrap(index, show);
            }
            @Override public void onAnimationCancel(Animator a) {
                // A newer animation (or an instant settle) owns
                // this wrap now; its generation guard decides.
                if (gen != dragAnimGen[index]) return;
                dragAnims[index] = null;
                settleDragWrap(index, show);
            }
        });
        dragAnims[index] = anim;
        anim.start();
    }

    private void openDragBar(int index) {
        // Switching rows: the old slider springs shut in its own
        // row while the new one springs open (v1.0.3), instead of
        // v1.0.2's instant swap.
        for (int i = 0; i < dragWraps.length; i++) {
            if (i != index && dragWraps[i] != null
                    && (dragWrapShownTarget[i]
                            || dragAnims[i] != null)) {
                animateDragWrap(i, false);
            }
        }
        int globalMax = (index == 4) ? 100 : 120;
        dragRangeMin[index] = Math.max(0, customValues[index] - 30);
        dragRangeMax[index] = Math.min(globalMax,
                customValues[index] + 30);
        openDragIndex = index;
        if (dragWraps[index] == null) return;
        if (dragSliders[index] != null) {
            dragSliders[index].setRange(dragRangeMin[index],
                    dragRangeMax[index], customValues[index]);
            dragSliders[index].invalidate();
        }
        settleCustomBodyHeight();
        animateDragWrap(index, true);
    }

    private void closeDragBar(final int index) {
        if (openDragIndex == index) openDragIndex = -1;
        if (dragWraps[index] == null) return;
        settleCustomBodyHeight();
        animateDragWrap(index, false);
    }

    private void stepCustom(int index, int delta) {
        int max = (index == 4) ? 100 : 120;
        customValues[index] = Math.max(0,
                Math.min(max, customValues[index] + delta));
        refreshCustomUi();
    }

    private boolean customValid() {
        return customValues[0] <= customValues[1]
                && customValues[1] < customValues[2]
                && customValues[2] <= customValues[3];
    }

    private void refreshCustomUi() {
        String[] units = {"°C", "°C", "°C", "°C", "%"};
        for (int i = 0; i < 5; i++) {
            if (customViews[i] != null) {
                String text = customValues[i] + units[i];
                if (!text.equals(
                        customViews[i].getText().toString())) {
                    customViews[i].setText(text);
                }
                customViews[i].invalidate();
            }
            if (dragSliders[i] != null) {
                // If the open slider's value was moved outside its
                // range by something other than dragging it (sync,
                // first status packet), recentre the range on the
                // new value. Dragging itself clamps inside the
                // range, so ends never widen while dragging.
                if (i == openDragIndex
                        && (customValues[i] < dragRangeMin[i]
                        || customValues[i] > dragRangeMax[i])) {
                    int globalMax = (i == 4) ? 100 : 120;
                    dragRangeMin[i] = Math.max(0, customValues[i] - 30);
                    dragRangeMax[i] = Math.min(globalMax,
                            customValues[i] + 30);
                    dragSliders[i].setRange(dragRangeMin[i],
                            dragRangeMax[i], customValues[i]);
                } else {
                    dragSliders[i].setValue(customValues[i]);
                }
                dragSliders[i].invalidate();
            }
        }
        if (customSummary != null) {
            customSummary.setText(String.format(Locale.US,
                    "%d/%d/%d/%d°C · %d%%", customValues[0],
                    customValues[1], customValues[2], customValues[3],
                    customValues[4]));
        }
        boolean ok = customValid();
        if (customHint != null) {
            customHint.setText(ok ? "温度顺序：停机 ≤ 启动 < 全速 ≤ 警告"
                    : "请调整温度顺序：停机 ≤ 启动 < 全速 ≤ 警告");
            customHint.setTextColor(ok ? colSecondary : colDanger);
        }
        updateControlButtons();
    }

    private void syncCustomFromLast() {
        if (lastParams == null) {
            Toast.makeText(this, "尚未收到当前参数", Toast.LENGTH_SHORT).show();
            return;
        }
        System.arraycopy(lastParams, 0, customValues, 0, 5);
        customSynced = true;
        refreshCustomUi();
        log("自定义值已同步当前参数");
    }

    private void updateControlButtons() {
        boolean ready = controlReady();
        Button[] buttons = {unlockButton, silentButton, balancedButton,
                violentButton, stopButton};
        for (Button b : buttons) {
            if (b != null) {
                b.setEnabled(ready);
                b.setAlpha(ready ? 1f : 0.4f);
            }
        }
        if (sendCustomButton != null) {
            boolean en = ready && customValid();
            sendCustomButton.setEnabled(en);
            sendCustomButton.setAlpha(en ? 1f : 0.4f);
        }
    }

    // Confirmation dialog in the app's own style (v0.9.1): 20dp
    // rounded card matching the main cards, background/title/body
    // follow light/dark, no system teal buttons. Cancel is grey;
    // the positive button takes the caller's colour (accent for
    // violent mode, danger red for one-tap stop).
    private Button makeDialogButton(String text, int color, boolean bold) {
        Button b = new Button(this);
        b.setText(text);
        b.setTextSize(16);
        if (bold) {
            b.setTypeface(Typeface.create(
                    "sans-serif-medium", Typeface.NORMAL));
        }
        b.setAllCaps(false);
        b.setStateListAnimator(null);
        b.setTextColor(color);
        b.setBackground(rounded(Color.TRANSPARENT, 0, 10));
        b.setMinWidth(dp(72));
        b.setPadding(dp(16), dp(10), dp(16), dp(10));
        addPressFeedback(b);
        return b;
    }

    private void showConfirmDialog(String title, String message,
                                   String positiveText,
                                   int positiveColor,
                                   final Runnable action) {
        final Dialog dialog = new Dialog(this);
        dialog.requestWindowFeature(Window.FEATURE_NO_TITLE);
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.VERTICAL);
        box.setBackground(rounded(colCard, colHairline, 20));
        box.setPadding(dp(24), dp(22), dp(24), dp(14));
        box.addView(makeText(title, 19, colText, true));
        TextView body = makeText(message, 16, colSecondary, false);
        body.setPadding(0, dp(10), 0, 0);
        box.addView(body);
        LinearLayout row = new LinearLayout(this);
        row.setOrientation(LinearLayout.HORIZONTAL);
        row.setGravity(Gravity.END);
        row.setPadding(0, dp(18), 0, 0);
        Button cancel = makeDialogButton("取消", colSecondary, false);
        cancel.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { dialog.dismiss(); }
        });
        row.addView(cancel);
        Button positive = makeDialogButton(
                positiveText, positiveColor, true);
        positive.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                dialog.dismiss();
                action.run();
            }
        });
        row.addView(positive);
        box.addView(row);
        dialog.setContentView(box);
        Window w = dialog.getWindow();
        if (w != null) {
            w.setBackgroundDrawable(
                    new ColorDrawable(Color.TRANSPARENT));
            int screenWidth = getResources().getDisplayMetrics()
                    .widthPixels;
            w.setLayout(Math.min(dp(340), screenWidth - dp(48)),
                    ViewGroup.LayoutParams.WRAP_CONTENT);
        }
        dialog.show();
    }

    private void confirmViolent() {
        if (!controlReady()) {
            Toast.makeText(this, "请先连接设备", Toast.LENGTH_SHORT).show();
            return;
        }
        showConfirmDialog("切换到暴力模式？", "风扇会立即全速转动。",
                "确认", colAccent, new Runnable() {
                    @Override public void run() {
                        sendParams(PRESET_VIOLENT, "暴力模式");
                    }
                });
    }

    private void confirmStop() {
        if (!controlReady()) {
            Toast.makeText(this, "请先连接设备", Toast.LENGTH_SHORT).show();
            return;
        }
        showConfirmDialog("一键关停？",
                "风扇将停止转动，参数会被改写，点任意模式可恢复。",
                "关停", colDanger, new Runnable() {
                    @Override public void run() {
                        sendParams(PARAMS_STOP, "一键关停");
                    }
                });
    }


    // ------------------------------------------- v1.0: collapse / sim /
    // ------------------------------------------- haptics / sliders

    private boolean controlReady() {
        return simMode || (connected && writeChar != null);
    }

    // Custom card expand/collapse with a height animation; the
    // chevron rotates and the summary shows only while collapsed.
    private void toggleCustomExpanded() {
        customExpanded = !customExpanded;
        getSharedPreferences("settings", MODE_PRIVATE).edit()
                .putBoolean("custom_expanded", customExpanded).apply();
        if (customChevron != null) {
            customChevron.animate()
                    .rotation(customExpanded ? 90f : 0f)
                    .setDuration(320)
                    .setInterpolator(SPRING)
                    .start();
        }
        if (customSummary != null) {
            customSummary.setVisibility(
                    customExpanded ? View.GONE : View.VISIBLE);
        }
        if (customBody == null) return;
        normalizeDragWraps(openDragIndex);
        if (customAnim != null) customAnim.cancel();
        final LinearLayout body = customBody;
        if (customExpanded) {
            body.setVisibility(View.VISIBLE);
            int width = getResources().getDisplayMetrics().widthPixels
                    - dp(80);
            body.measure(View.MeasureSpec.makeMeasureSpec(
                            width, View.MeasureSpec.AT_MOST),
                    View.MeasureSpec.makeMeasureSpec(
                            0, View.MeasureSpec.UNSPECIFIED));
            final int target = body.getMeasuredHeight();
            body.getLayoutParams().height = 0;
            body.setAlpha(0.35f);
            body.requestLayout();
            customAnim = ValueAnimator.ofInt(0, target);
            customAnim.setDuration(380);
            customAnim.setInterpolator(SPRING_SOFT);
            customAnim.addUpdateListener(
                    new ValueAnimator.AnimatorUpdateListener() {
                        @Override public void onAnimationUpdate(
                                ValueAnimator a) {
                            // Spring overshoot pushes rows below a
                            // touch too far, then settles.
                            body.getLayoutParams().height = Math.max(0,
                                    (Integer) a.getAnimatedValue());
                            body.setAlpha(0.35f + 0.65f
                                    * clamp01(a.getAnimatedFraction()));
                            body.requestLayout();
                        }
                    });
            customAnim.addListener(new AnimatorListenerAdapter() {
                @Override public void onAnimationEnd(Animator a) {
                    customAnim = null;
                    body.setAlpha(1f);
                    body.setLayerType(View.LAYER_TYPE_NONE, null);
                    body.getLayoutParams().height =
                            ViewGroup.LayoutParams.WRAP_CONTENT;
                    body.requestLayout();
                    body.invalidate();
                }
                @Override public void onAnimationCancel(Animator a) {
                    // Interrupted expand must not leave an explicit
                    // height behind (rows would overlap, v1.0.2).
                    if (customExpanded) {
                        body.setVisibility(View.VISIBLE);
                    }
                    body.setAlpha(1f);
                    body.setLayerType(View.LAYER_TYPE_NONE, null);
                    body.getLayoutParams().height =
                            ViewGroup.LayoutParams.WRAP_CONTENT;
                    body.requestLayout();
                    body.invalidate();
                }
            });
            customAnim.start();
        } else {
            final int start = body.getHeight();
            if (start <= 0) {
                body.setVisibility(View.GONE);
                return;
            }
            customAnim = ValueAnimator.ofInt(start, 0);
            customAnim.setDuration(340);
            customAnim.setInterpolator(SPRING_SOFT);
            customAnim.addUpdateListener(
                    new ValueAnimator.AnimatorUpdateListener() {
                        @Override public void onAnimationUpdate(
                                ValueAnimator a) {
                            body.getLayoutParams().height = Math.max(0,
                                    (Integer) a.getAnimatedValue());
                            body.setAlpha(1f - 0.65f
                                    * clamp01(a.getAnimatedFraction()));
                            body.requestLayout();
                        }
                    });
            customAnim.addListener(new AnimatorListenerAdapter() {
                @Override public void onAnimationEnd(Animator a) {
                    customAnim = null;
                    if (!customExpanded) {
                        body.setVisibility(View.GONE);
                    }
                    body.setAlpha(1f);
                    body.setLayerType(View.LAYER_TYPE_NONE, null);
                    body.getLayoutParams().height =
                            ViewGroup.LayoutParams.WRAP_CONTENT;
                    body.requestLayout();
                    body.invalidate();
                }
                @Override public void onAnimationCancel(Animator a) {
                    body.setAlpha(1f);
                    body.setLayerType(View.LAYER_TYPE_NONE, null);
                    body.getLayoutParams().height =
                            ViewGroup.LayoutParams.WRAP_CONTENT;
                    body.setVisibility(customExpanded
                            ? View.VISIBLE : View.GONE);
                    body.requestLayout();
                    body.invalidate();
                }
            });
            customAnim.start();
        }
    }

    // -------------------------------------------------------- haptics

    private float hapticFactor() {
        return 0.25f + 0.75f * (hapticStrength / 100f);
    }

    private void vibrateOneShot(long durationMs, int amplitude) {
        if (!hapticEnabled) return;
        try {
            Vibrator v = (Vibrator) getSystemService(
                    Context.VIBRATOR_SERVICE);
            if (v == null || !v.hasVibrator()) return;
            v.vibrate(VibrationEffect.createOneShot(durationMs,
                    Math.max(1, Math.min(255, amplitude))));
        } catch (Exception ignored) {
        }
    }

    private void vibrateWaveform(long[] timings, int[] amplitudes) {
        if (!hapticEnabled) return;
        try {
            Vibrator v = (Vibrator) getSystemService(
                    Context.VIBRATOR_SERVICE);
            if (v == null || !v.hasVibrator()) return;
            for (int i = 0; i < amplitudes.length; i++) {
                amplitudes[i] = Math.max(0,
                        Math.min(255, amplitudes[i]));
            }
            v.vibrate(VibrationEffect.createWaveform(
                    timings, amplitudes, -1));
        } catch (Exception ignored) {
        }
    }

    // Crisp = short and sharp; soft = ramped and gentler. The
    // strength slider scales both duration and amplitude.
    // v1.0.1: everything shortened/lightened after real-device
    // feedback that v1.0 felt "off" — drag ticks are now ~8ms
    // crisp / half-amplitude soft, clicks are shorter, and
    // connect/disconnect/warning stay recognisable without
    // dragging on. Ticks are also throttled so a fast drag reads
    // as separate detents instead of one continuous buzz.
    private void hapticClick() {
        float f = hapticFactor();
        if (hapticStyle == 0) {
            vibrateOneShot(Math.round(7 + 7 * f),
                    Math.round(55 + 70 * f));
        } else {
            long d = Math.round(24 + 20 * f);
            int amp = Math.round(32 + 48 * f);
            vibrateWaveform(new long[]{0, d / 2, d / 2},
                    new int[]{0, amp / 2, amp});
        }
    }

    private void hapticTick() {
        long now = System.currentTimeMillis();
        if (now - lastHapticTickAtMs < 40) return;
        lastHapticTickAtMs = now;
        float f = hapticFactor();
        if (hapticStyle == 0) {
            // ~8ms at the default strength.
            vibrateOneShot(Math.round(5 + 5 * f),
                    Math.round(32 + 52 * f));
        } else {
            // Ramped, about half the v1.0 amplitude.
            long d = Math.round(16 + 12 * f);
            int amp = Math.round(18 + 30 * f);
            vibrateWaveform(new long[]{0, d / 2, d / 2},
                    new int[]{0, amp / 2, amp});
        }
    }

    private void hapticLongPress() {
        float f = hapticFactor();
        if (hapticStyle == 0) {
            vibrateOneShot(Math.round(12 + 10 * f),
                    Math.round(85 + 80 * f));
        } else {
            long d = Math.round(34 + 24 * f);
            int amp = Math.round(45 + 60 * f);
            vibrateWaveform(new long[]{0, d / 2, d / 2},
                    new int[]{0, amp / 2, amp});
        }
    }

    private void hapticConnect() {
        float f = hapticFactor();
        if (hapticStyle == 0) {
            vibrateOneShot(Math.round(18 + 16 * f),
                    Math.round(105 + 90 * f));
        } else {
            long d = Math.round(42 + 30 * f);
            int amp = Math.round(65 + 80 * f);
            vibrateWaveform(new long[]{0, d / 2, d / 2},
                    new int[]{0, amp / 2, amp});
        }
    }

    private void hapticDisconnect() {
        float f = hapticFactor();
        long d = Math.round((hapticStyle == 0 ? 10 : 20)
                + 10 * f);
        int amp = Math.round(75 + 80 * f);
        vibrateWaveform(new long[]{0, d, 70, d},
                new int[]{0, amp, 0, amp});
    }

    private void hapticWarn() {
        float f = hapticFactor();
        long d = Math.round(45 + 35 * f);
        int amp = Math.round(150 + 90 * f);
        vibrateWaveform(new long[]{0, d, 60, d, 60, d},
                new int[]{0, amp, 0, amp, 0, amp});
    }

    // ----------------------------------------------------- simulation

    private LinearLayout buildSimControls() {
        simControls = new LinearLayout(this);
        simControls.setOrientation(LinearLayout.VERTICAL);
        simControls.setVisibility(simMode ? View.VISIBLE : View.GONE);
        simControls.addView(hairline());
        LinearLayout row = new LinearLayout(this);
        row.setOrientation(LinearLayout.HORIZONTAL);
        row.setGravity(Gravity.CENTER_VERTICAL);
        TextView label = makeText("模拟温度", 13, colSecondary, true);
        label.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
        row.addView(label);
        LinearLayout track = new LinearLayout(this);
        track.setOrientation(LinearLayout.HORIZONTAL);
        track.setBackground(rounded(colTrack, 0, 12));
        track.setPadding(dp(3), dp(3), dp(3), dp(3));
        simAutoButton = makeSegmentButton("自动");
        simAutoButton.setTextSize(14);
        simAutoButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                setSimAutoTemp(true);
            }
        });
        simManualButton = makeSegmentButton("手动");
        simManualButton.setTextSize(14);
        simManualButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                setSimAutoTemp(false);
            }
        });
        track.addView(simAutoButton, new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.MATCH_PARENT, 1f));
        track.addView(simManualButton, new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.MATCH_PARENT, 1f));
        row.addView(track, new LinearLayout.LayoutParams(dp(168), dp(42)));
        simControls.addView(row);
        simTempSlider = new SliderView(this, 0, 90, simTemp, "°C");
        simTempSlider.setShowMinMax(true);
        simTempSlider.setListener(new SliderListener() {
            private int lastTick = Integer.MIN_VALUE;
            @Override public void onValue(float v, boolean fromUser) {
                if (simAutoTemp) return;
                simTemp = v;
                int rounded = Math.round(v);
                if (fromUser && rounded != lastTick) {
                    lastTick = rounded;
                    hapticTick();
                }
                updateSimUi();
            }
            @Override public void onRelease(float v) {
                log("[模拟] 手动温度 " + Math.round(v) + "°C");
            }
        });
        LinearLayout.LayoutParams sliderLp = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, dp(72));
        sliderLp.topMargin = dp(6);
        simControls.addView(simTempSlider, sliderLp);
        simHint = makeText("", 13, colSecondary, false);
        simControls.addView(simHint);
        refreshSimControls();
        return simControls;
    }

    private void refreshSimControls() {
        if (simAutoButton != null) {
            styleSegment(simAutoButton, simAutoTemp);
        }
        if (simManualButton != null) {
            styleSegment(simManualButton, !simAutoTemp);
        }
        if (simTempSlider != null) {
            simTempSlider.setTouchable(!simAutoTemp);
            simTempSlider.setAlpha(simAutoTemp ? 0.55f : 1f);
            simTempSlider.setValue(simTemp);
        }
        if (simHint != null) {
            simHint.setText(simAutoTemp
                    ? "自动循环 20–70°C，输出与转速按当前参数计算"
                    : "拖动滑杆设定温度，输出与转速按当前参数计算");
        }
    }

    private void setSimAutoTemp(boolean auto) {
        if (simAutoTemp == auto) return;
        simAutoTemp = auto;
        log("[模拟] 温度模式：" + (auto ? "自动循环" : "手动"));
        refreshSimControls();
        updateSimUi();
    }

    private void setSimMode(boolean on) {
        if (simMode == on) return;
        if (on) {
            // Real BLE fully out of the way first.
            stopScan();
            ui.removeCallbacks(autoReconnect);
            ui.removeCallbacks(rssiPoll);
            userDisconnect = true;
            if (gatt != null) {
                try {
                    gatt.disconnect();
                } catch (Exception ignored) {
                }
            }
            closeGatt();
            simMode = true;
            connected = true;
            connecting = false;
            scanning = false;
            unlocked = true;
            deviceName = "模拟设备";
            hasRssi = false;
            simParams = (lastParams != null)
                    ? lastParams.clone() : PRESET_BALANCED.clone();
            lastParams = simParams.clone();
            if (!customSynced) {
                System.arraycopy(simParams, 0, customValues, 0, 5);
                customSynced = true;
            }
            simRunning = false;
            hideWarning();
            lastSimDisplay = "";
            if (simControls != null) {
                simControls.setVisibility(View.VISIBLE);
            }
            refreshSimControls();
            refreshCustomUi();
            refreshSegmented();
            setStatus("模拟模式 · 已连接");
            if (deviceView != null) {
                deviceView.setText("模拟设备 · 虚拟连接（不使用蓝牙）");
            }
            log("[模拟] 模拟模式开启，虚拟连接成功"
                    + "（真实蓝牙已断开，不发送任何指令）");
            log("[模拟] 警告温度在模拟下同样显示横幅并振动");
            hapticConnect();
            updateSimUi();
            startSimTick();
            updateButton();
            refreshSettingsInfo();
        } else {
            simMode = false;
            stopSimTick();
            connected = false;
            connecting = false;
            unlocked = false;
            lastParams = null;
            customSynced = false;
            deviceName = "-";
            hasRssi = false;
            if (simControls != null) {
                simControls.setVisibility(View.GONE);
            }
            resetFansForDisconnect();
            clearLiveValues();
            setStatus("未连接");
            if (deviceView != null) {
                deviceView.setText("尚未发现设备");
            }
            log("[模拟] 模拟模式关闭，恢复真实扫描状态");
            refreshSegmented();
            updateButton();
            refreshSettingsInfo();
        }
    }

    // v1.0.2 visible warning: banner at the top of the hero card
    // plus the temperature number in red while temperature is
    // at/over the warning parameter; hides below warn - 2 (same
    // hysteresis as the buzz). Real and simulated alike, no
    // dialog. Safe to call from the BLE callback thread.
    private void updateWarningState(final double tempC,
                                    final int warn) {
        if (Looper.myLooper() != Looper.getMainLooper()) {
            ui.post(new Runnable() {
                @Override public void run() {
                    updateWarningState(tempC, warn);
                }
            });
            return;
        }
        if (tempC >= warn) {
            warnBannerThreshold = warn;
            warnBannerShown = true;
        } else if (tempC < warn - 2) {
            warnBannerShown = false;
        }
        applyWarningUi(true);
    }

    // v1.0.3: banner springs in/out (height + slide + fade, card
    // height follows smoothly, bottom margin grows with it so
    // nothing jumps) and the temperature number cross-fades
    // between text colour and danger red over ~300ms. Only an
    // actual show/hide transition animates; repeat calls with the
    // same state just refresh the threshold text. animate=false
    // settles instantly (view-layer rebuild).
    private int measureWarnBannerHeight() {
        if (warnBanner == null) return dp(40);
        View parent = (View) warnBanner.getParent();
        int width = 0;
        if (parent != null && parent.getWidth() > 0) {
            width = parent.getWidth() - parent.getPaddingLeft()
                    - parent.getPaddingRight();
        }
        if (width <= 0) {
            width = getResources().getDisplayMetrics().widthPixels
                    - dp(80);
        }
        warnBanner.measure(View.MeasureSpec.makeMeasureSpec(
                        Math.max(dp(80), width),
                        View.MeasureSpec.AT_MOST),
                View.MeasureSpec.makeMeasureSpec(
                        0, View.MeasureSpec.UNSPECIFIED));
        return Math.max(dp(1), warnBanner.getMeasuredHeight());
    }

    private void settleWarnBanner(boolean shown) {
        warnAnimGen++;
        if (warnAnim != null) {
            warnAnim.cancel();
            warnAnim = null;
        }
        if (warnBanner == null) return;
        warnBanner.animate().cancel();
        warnBanner.setVisibility(shown ? View.VISIBLE : View.GONE);
        warnBanner.setAlpha(1f);
        warnBanner.setTranslationY(0f);
        warnBanner.setLayerType(View.LAYER_TYPE_NONE, null);
        LinearLayout.LayoutParams lp =
                (LinearLayout.LayoutParams) warnBanner.getLayoutParams();
        if (lp != null) {
            lp.height = ViewGroup.LayoutParams.WRAP_CONTENT;
            lp.bottomMargin = dp(14);
        }
        warnBanner.requestLayout();
        warnBanner.invalidate();
    }

    private void animateWarnBanner(final boolean show) {
        if (warnBanner == null) return;
        final TextView banner = warnBanner;
        final int gen = ++warnAnimGen;
        if (warnAnim != null) {
            warnAnim.cancel();
            warnAnim = null;
        }
        banner.animate().cancel();
        final LinearLayout.LayoutParams lp =
                (LinearLayout.LayoutParams) banner.getLayoutParams();
        final int targetH = measureWarnBannerHeight();
        final int startH = banner.getVisibility() == View.VISIBLE
                ? (lp != null && lp.height >= 0 ? lp.height
                        : Math.max(0, banner.getHeight()))
                : 0;
        final float startAlpha =
                banner.getVisibility() == View.VISIBLE
                        ? banner.getAlpha() : 0f;
        final float startTrans =
                banner.getVisibility() == View.VISIBLE
                        ? banner.getTranslationY() : -dp(10);
        if (show) banner.setVisibility(View.VISIBLE);
        banner.setLayerType(View.LAYER_TYPE_NONE, null);
        ValueAnimator anim = ValueAnimator.ofFloat(0f, 1f);
        anim.setDuration(show ? 340 : 300);
        anim.setInterpolator(SPRING);
        anim.addUpdateListener(new ValueAnimator.AnimatorUpdateListener() {
            @Override public void onAnimationUpdate(ValueAnimator a) {
                if (gen != warnAnimGen) return;
                float eased = a.getAnimatedFraction();
                float clamped = clamp01(eased);
                int endH = show ? targetH : 0;
                int h = Math.max(0,
                        Math.round(startH + (endH - startH) * eased));
                if (lp != null) {
                    lp.height = h;
                    // Margin follows the visible fraction so the
                    // card grows/shrinks without a jump.
                    float frac = targetH > 0
                            ? clamp01(h / (float) targetH) : clamped;
                    lp.bottomMargin = Math.round(dp(14) * frac);
                }
                banner.setAlpha(startAlpha
                        + ((show ? 1f : 0f) - startAlpha) * clamped);
                float endTrans = show ? 0f : -dp(8);
                banner.setTranslationY(startTrans
                        + (endTrans - startTrans) * eased);
                banner.requestLayout();
                banner.invalidate();
            }
        });
        anim.addListener(new AnimatorListenerAdapter() {
            @Override public void onAnimationEnd(Animator a) {
                if (gen != warnAnimGen) return;
                warnAnim = null;
                settleWarnBanner(show);
            }
            @Override public void onAnimationCancel(Animator a) {
                if (gen != warnAnimGen) return;
                warnAnim = null;
                settleWarnBanner(show);
            }
        });
        warnAnim = anim;
        anim.start();
    }

    private void cancelTempColorAnim() {
        tempColorGen++;
        if (tempColorAnim != null) {
            tempColorAnim.cancel();
            tempColorAnim = null;
        }
    }

    private void animateTempColor(final int to) {
        if (tempView == null) return;
        final TextView tv = tempView;
        final int from = tempDisplayColor != 0
                ? tempDisplayColor : tv.getCurrentTextColor();
        if (from == to && tempColorAnim == null) {
            tempDisplayColor = to;
            tv.setTextColor(to);
            return;
        }
        final int gen = ++tempColorGen;
        if (tempColorAnim != null) {
            tempColorAnim.cancel();
            tempColorAnim = null;
        }
        final ArgbEvaluator evaluator = new ArgbEvaluator();
        ValueAnimator anim = ValueAnimator.ofFloat(0f, 1f);
        anim.setDuration(300);
        anim.setInterpolator(new AccelerateDecelerateInterpolator());
        anim.addUpdateListener(new ValueAnimator.AnimatorUpdateListener() {
            @Override public void onAnimationUpdate(ValueAnimator a) {
                if (gen != tempColorGen) return;
                int c = (Integer) evaluator.evaluate(
                        clamp01(a.getAnimatedFraction()), from, to);
                tempDisplayColor = c;
                tv.setTextColor(c);
                tv.invalidate();
            }
        });
        anim.addListener(new AnimatorListenerAdapter() {
            @Override public void onAnimationEnd(Animator a) {
                if (gen != tempColorGen) return;
                tempColorAnim = null;
                tempDisplayColor = to;
                tv.setTextColor(to);
                tv.invalidate();
            }
            @Override public void onAnimationCancel(Animator a) {
                if (gen != tempColorGen) return;
                tempColorAnim = null;
            }
        });
        tempColorAnim = anim;
        anim.start();
    }

    private void applyWarningUi(boolean animate) {
        boolean changed = !warnUiKnown
                || warnUiAppliedShown != warnBannerShown;
        warnUiAppliedShown = warnBannerShown;
        warnUiKnown = true;
        if (warnBanner != null) {
            warnBanner.setText(
                    "已达警告温度 " + warnBannerThreshold + "°C");
            if (animate && changed) {
                animateWarnBanner(warnBannerShown);
            } else if (!animate) {
                settleWarnBanner(warnBannerShown);
            } else if (warnAnim == null
                    && warnBanner.getVisibility()
                            != (warnBannerShown
                                    ? View.VISIBLE : View.GONE)) {
                settleWarnBanner(warnBannerShown);
            }
            warnBanner.invalidate();
        }
        if (tempView != null
                && !"--".equals(tempView.getText().toString())) {
            int target = warnBannerShown ? colDanger : colText;
            if (animate && changed) {
                animateTempColor(target);
            } else if (!animate) {
                cancelTempColorAnim();
                tempDisplayColor = target;
                tempView.setTextColor(target);
            }
            tempView.invalidate();
        }
    }

    private void hideWarning() {
        warnBannerShown = false;
        warnLatched = false;
        simWarnLatched = false;
        applyWarningUi(true);
    }

    private void clearLiveValues() {
        hideWarning();
        for (int i = 0; i < valueViews.length; i++) {
            if (valueViews[i] != null) {
                valueViews[i].setText("--");
                valueViews[i].setTextSize(i == 5 ? 44 : 22);
                valueViews[i].setTextColor(colTertiary);
            }
        }
        for (int i = 0; i < rpmViews.length; i++) {
            if (rpmViews[i] != null) {
                rpmViews[i].setText("--");
                rpmViews[i].setTextColor(colTertiary);
            }
        }
        if (tempView != null) {
            cancelTempColorAnim();
            tempDisplayColor = colTertiary;
            tempView.setText("--");
            tempView.setTextColor(colTertiary);
        }
        if (rawView != null) rawView.setText("等待数据包…");
    }

    private final Runnable simTick = new Runnable() {
        @Override public void run() {
            simTickScheduled = false;
            if (!simMode) return;
            if (simAutoTemp) {
                simTemp += simTempDir * 0.12f;  // ~0.6C per second
                if (simTemp >= 70f) {
                    simTemp = 70f;
                    simTempDir = -1;
                } else if (simTemp <= 20f) {
                    simTemp = 20f;
                    simTempDir = 1;
                }
            }
            updateSimUi();
            if (activityResumed) startSimTick();
        }
    };

    private void startSimTick() {
        if (!simMode || simTickScheduled) return;
        simTickScheduled = true;
        ui.postDelayed(simTick, 200);
    }

    private void stopSimTick() {
        ui.removeCallbacks(simTick);
        simTickScheduled = false;
    }

    // Simulated output curve from the current parameters:
    // at/below stop -> 0; between stop and start the fans keep
    // running at initial output if they were already running
    // (hysteresis approximation); start..full ramps initial -> 100;
    // at/above full -> 100. RPM ~ output% x 180, small per-fan spread.
    private void updateSimUi() {
        if (!simMode) return;
        int[] p = simParams;
        float t = simTemp;
        float out;
        if (t <= p[0]) {
            out = 0f;
            simRunning = false;
        } else if (t < p[1]) {
            out = simRunning ? p[4] : 0f;
        } else if (t < p[2]) {
            float f = (t - p[1]) / (float) Math.max(1, p[2] - p[1]);
            out = p[4] + (100f - p[4]) * f;
            simRunning = true;
        } else {
            out = 100f;
            simRunning = true;
        }
        if (out > 0f) simRunning = true;
        int outInt = Math.round(out);
        if (t >= p[3] && !simWarnLatched) {
            simWarnLatched = true;
            hapticWarn();
            log("[模拟] 温度已达警告温度 " + p[3] + "°C");
        } else if (t < p[3] - 2) {
            simWarnLatched = false;
        }
        updateWarningState(t, p[3]);
        if (simTempSlider != null && simAutoTemp) {
            simTempSlider.setValue(simTemp);
        }
        String display = String.format(Locale.US,
                "%.1f|%d|%d,%d,%d,%d,%d", t, outInt,
                p[0], p[1], p[2], p[3], p[4]);
        if (display.equals(lastSimDisplay)) return;
        lastSimDisplay = display;
        String[] paramTexts = {p[1] + "°C", p[2] + "°C", p[0] + "°C",
                p[3] + "°C", p[4] + "%", outInt + "%"};
        for (int i = 0; i < valueViews.length; i++) {
            TextView tv = valueViews[i];
            if (tv == null) continue;
            if (!paramTexts[i].equals(tv.getText().toString())) {
                tv.setText(paramTexts[i]);
            }
            tv.setTextSize(i == 5 ? 44 : 30);
            tv.setTextColor(i == 5 ? colMonet : colText);
            tv.setTypeface(Typeface.create(
                    "sans-serif-medium", Typeface.NORMAL));
        }
        if (tempView != null) {
            tempView.setText(String.format(Locale.US, "%.1f°C", t));
            tempView.setTextSize(40);
            if (tempColorAnim == null) {
                tempDisplayColor =
                        warnBannerShown ? colDanger : colText;
                tempView.setTextColor(tempDisplayColor);
            }
            tempView.setTypeface(Typeface.create(
                    "sans-serif-medium", Typeface.NORMAL));
        }
        float[] spread = {1.0f, 0.98f, 1.02f};
        for (int i = 0; i < 3; i++) {
            int rpm = Math.round(out * 180f * spread[i] / 10f) * 10;
            fanRpm[i] = rpm;
            if (rpmViews[i] != null) {
                rpmViews[i].setText(
                        String.format(Locale.US, "%,d", rpm));
                rpmViews[i].setTextColor(colText);
            }
        }
        if (rawView != null) {
            rawView.setText(String.format(Locale.US,
                    "[模拟] 温度 %.1f°C · 输出 %d%%"
                            + "\n[模拟] 参数 停机 %d / 启动 %d / 全速 %d"
                            + " / 警告 %d / 初始 %d%%"
                            + "\n模拟模式不发送蓝牙指令",
                    t, outInt, p[0], p[1], p[2], p[3], p[4]));
        }
        refreshFanViews();
        ensureFanAnimation();
        refreshSegmented();
    }

    // -------------------------------------------------------- sliders

    private interface SliderListener {
        void onValue(float value, boolean fromUser);
        void onRelease(float value);
    }

    // Code-drawn slider in the app palette: rounded track, black/
    // white fill for the travelled part, round thumb, and a value
    // bubble above the thumb so the finger never hides the number.
    // Always absolute: tapping the track jumps the thumb there and
    // dragging continues from that point. Used for the custom
    // long-press sliders (range set per open), sim temperature and
    // haptic strength.
    private class SliderView extends View {
        private float min;
        private float max;
        private final String unit;
        private float value;
        private boolean touchable = true;
        private boolean showMinMax = false;
        private SliderListener listener;
        private final Paint paint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint textPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final RectF rect = new RectF();

        SliderView(Context context, float min, float max,
                   float value, String unit) {
            super(context);
            this.min = min;
            this.max = max;
            this.unit = unit;
            this.value = clamp(value);
            setLayerType(View.LAYER_TYPE_NONE, null);
            textPaint.setTypeface(Typeface.create(
                    "sans-serif-medium", Typeface.NORMAL));
        }

        private float clamp(float v) {
            return Math.max(min, Math.min(max, v));
        }

        void setValue(float v) {
            float c = clamp(v);
            if (c != value) {
                value = c;
                invalidate();
            }
        }

        // Re-range in place (custom sliders open at value +/-30);
        // the end labels drawn from min/max follow automatically.
        void setRange(float newMin, float newMax, float v) {
            min = newMin;
            max = newMax;
            value = clamp(v);
            invalidate();
        }

        void setTouchable(boolean t) { touchable = t; }
        void setShowMinMax(boolean s) { showMinMax = s; }
        void setListener(SliderListener l) { listener = l; }

        private float fraction() {
            return max <= min ? 0f : (value - min) / (max - min);
        }

        @Override
        public boolean onTouchEvent(MotionEvent e) {
            if (!touchable) return false;
            float padX = dp(16);
            float usable = Math.max(1f, getWidth() - 2 * padX);
            switch (e.getActionMasked()) {
                case MotionEvent.ACTION_DOWN:
                case MotionEvent.ACTION_MOVE: {
                    ViewGroup parent = (ViewGroup) getParent();
                    if (parent != null) {
                        parent.requestDisallowInterceptTouchEvent(true);
                    }
                    float f = (e.getX() - padX) / usable;
                    f = Math.max(0f, Math.min(1f, f));
                    float v = min + f * (max - min);
                    if (v != value) {
                        value = v;
                        invalidate();
                        if (listener != null) {
                            listener.onValue(value, true);
                        }
                        // Full-bounds repaint after the listener
                        // updated the number, so no old bubble /
                        // thumb pixels linger (v1.0.2 ghosting).
                        invalidate();
                    }
                    return true;
                }
                case MotionEvent.ACTION_UP:
                case MotionEvent.ACTION_CANCEL: {
                    ViewGroup parent = (ViewGroup) getParent();
                    if (parent != null) {
                        parent.requestDisallowInterceptTouchEvent(false);
                    }
                    if (listener != null) listener.onRelease(value);
                    return true;
                }
                default:
                    return false;
            }
        }

        @Override
        protected void onDraw(Canvas canvas) {
            super.onDraw(canvas);
            int[] pal = displayPalette != null
                    ? displayPalette : paletteArray();
            // Opaque card-colour base over the full bounds: every
            // frame starts from a clean slate, so the previous
            // bubble/thumb cannot ghost through (v1.0.2). All
            // sliders sit on card-coloured surfaces.
            canvas.drawColor(pal[P_CARD]);
            float w = getWidth();
            float h = getHeight();
            float padX = dp(16);
            float trackY = dp(46);
            if (trackY > h - dp(14)) trackY = h - dp(14);
            float thumbX = padX + fraction() * (w - 2 * padX);
            // Track + travelled fill.
            paint.setStyle(Paint.Style.FILL);
            paint.setColor(pal[P_TRACK]);
            rect.set(padX, trackY - dp(3), w - padX, trackY + dp(3));
            canvas.drawRoundRect(rect, dp(3), dp(3), paint);
            paint.setColor(pal[P_ACCENT]);
            rect.set(padX, trackY - dp(3),
                    Math.max(padX + dp(6), thumbX), trackY + dp(3));
            canvas.drawRoundRect(rect, dp(3), dp(3), paint);
            // Value bubble above the thumb.
            String text = Math.round(value) + unit;
            textPaint.setTextSize(dp(13));
            float textW = textPaint.measureText(text);
            float bubbleW = textW + dp(18);
            float bubbleH = dp(24);
            float bubbleX = Math.max(0f,
                    Math.min(w - bubbleW, thumbX - bubbleW / 2f));
            float bubbleY = dp(2);
            paint.setColor(pal[P_ACCENT]);
            rect.set(bubbleX, bubbleY, bubbleX + bubbleW,
                    bubbleY + bubbleH);
            canvas.drawRoundRect(rect, dp(12), dp(12), paint);
            Path tri = new Path();
            tri.moveTo(thumbX - dp(5), bubbleY + bubbleH - dp(1));
            tri.lineTo(thumbX + dp(5), bubbleY + bubbleH - dp(1));
            tri.lineTo(thumbX, bubbleY + bubbleH + dp(6));
            tri.close();
            canvas.drawPath(tri, paint);
            textPaint.setColor(pal[P_ON_ACCENT]);
            textPaint.setTextAlign(Paint.Align.CENTER);
            Paint.FontMetrics fm = textPaint.getFontMetrics();
            canvas.drawText(text, bubbleX + bubbleW / 2f,
                    bubbleY + bubbleH / 2f
                            - (fm.ascent + fm.descent) / 2f,
                    textPaint);
            // Thumb: white disc, accent ring, accent centre dot.
            paint.setColor(Color.WHITE);
            canvas.drawCircle(thumbX, trackY, dp(11), paint);
            paint.setStyle(Paint.Style.STROKE);
            paint.setStrokeWidth(Math.max(1f, dp(2)));
            paint.setColor(pal[P_ACCENT]);
            canvas.drawCircle(thumbX, trackY, dp(11), paint);
            paint.setStyle(Paint.Style.FILL);
            canvas.drawCircle(thumbX, trackY, dp(4), paint);
            if (showMinMax) {
                textPaint.setTextSize(dp(11));
                textPaint.setColor(pal[P_SECONDARY]);
                textPaint.setTextAlign(Paint.Align.LEFT);
                canvas.drawText(Math.round(min) + unit, padX,
                        h - dp(2), textPaint);
                textPaint.setTextAlign(Paint.Align.RIGHT);
                canvas.drawText(Math.round(max) + unit, w - padX,
                        h - dp(2), textPaint);
            }
        }
    }

    // ------------------------------------------------------------ writing

    private static byte[] paramPacket(int[] v) {
        byte[] pkt = new byte[8];
        pkt[0] = 0x5A;
        int sum = 0;
        for (int i = 0; i < 5; i++) {
            pkt[1 + i] = (byte) v[i];
            sum += v[i] & 0xFF;
        }
        pkt[6] = 0;
        pkt[7] = (byte) (sum & 0xFF);
        return pkt;
    }

    private void enqueueWrite(byte[] data, String label) {
        writeQueue.add(new Object[]{data, label});
    }

    /** Queue the (user-supplied) unlock sequence. Returns false when
     *  the public placeholder is empty, i.e. skip unlocking. */
    private boolean enqueueUnlockSequence() {
        if (UNLOCK_SEQUENCE.length == 0) return false;
        log("发送解锁序列");
        for (int i = 0; i < UNLOCK_SEQUENCE.length; i++) {
            enqueueWrite(UNLOCK_SEQUENCE[i].clone(),
                    "解锁 " + (i + 1) + "/" + UNLOCK_SEQUENCE.length);
        }
        writeQueue.add(new Object[]{null, "解锁完成"});
        return true;
    }

    private void sendUnlockOnly() {
        if (simMode) {
            log("[模拟] 解锁（虚拟，无需解锁）");
            hapticClick();
            return;
        }
        if (!controlReady()) {
            Toast.makeText(this, "请先连接设备", Toast.LENGTH_SHORT).show();
            return;
        }
        if (!enqueueUnlockSequence()) {
            log("公开版未内置解锁序列：未设密码的设备可直接控制；"
                    + "已设密码请自行填入解锁序列后重新编译");
            Toast.makeText(this, "公开版未内置解锁序列",
                    Toast.LENGTH_SHORT).show();
            return;
        }
        pumpWriteQueue();
    }

    private void sendParams(int[] values, String label) {
        if (simMode) {
            simParams = values.clone();
            lastParams = values.clone();
            log("[模拟] 应用" + label + " " + Arrays.toString(values));
            refreshSegmented();
            updateSimUi();
            return;
        }
        if (!controlReady()) {
            Toast.makeText(this, "请先连接设备", Toast.LENGTH_SHORT).show();
            return;
        }
        if (!unlocked) {
            if (enqueueUnlockSequence()) {
                log(label + "：先自动执行解锁序列");
            } else {
                // 公开版占位为空：跳过解锁，未设密码设备直接控制。
                log(label + "：公开版未内置解锁序列，跳过解锁直接发送"
                        + "（未设密码设备可直接控制；已设密码请自行编译）");
                unlocked = true;
            }
        }
        enqueueWrite(paramPacket(values), label);
        pumpWriteQueue();
    }

    private void pumpWriteQueue() {
        if (writeBusy) return;
        final Object[] step = writeQueue.poll();
        if (step == null) return;
        writeBusy = true;
        final byte[] data = (byte[]) step[0];
        final String label = (String) step[1];
        if (data == null) {
            unlocked = true;
            log(label);
            ui.postDelayed(new Runnable() {
                @Override public void run() {
                    writeBusy = false;
                    pumpWriteQueue();
                }
            }, 600);
            return;
        }
        boolean ok = false;
        try {
            if (gatt != null && writeChar != null) {
                if (Build.VERSION.SDK_INT >= 33) {
                    ok = gatt.writeCharacteristic(writeChar, data,
                            BluetoothGattCharacteristic
                                    .WRITE_TYPE_NO_RESPONSE)
                            == BluetoothStatusCodes.SUCCESS;
                } else {
                    writeChar.setWriteType(BluetoothGattCharacteristic
                            .WRITE_TYPE_NO_RESPONSE);
                    writeChar.setValue(data);
                    ok = gatt.writeCharacteristic(writeChar);
                }
            }
        } catch (SecurityException e) {
            log("写入失败（权限）：" + e.getMessage());
        }
        log("写入 FFF2 [" + label + "] " + toHex(data)
                + (ok ? "" : "（发送失败）"));
        ui.postDelayed(new Runnable() {
            @Override public void run() {
                writeBusy = false;
                pumpWriteQueue();
            }
        }, 600);
    }

    private void toggleLog() {
        logExpanded = !logExpanded;
        logToggle.setText(logExpanded ? "隐藏" : "显示");
        if (logExpanded) {
            logContainer.setVisibility(View.VISIBLE);
            logContainer.setAlpha(0f);
            logContainer.setTranslationY(dp(6));
            logContainer.animate().alpha(1f).translationY(0f)
                    .setDuration(320)
                    .setInterpolator(new DecelerateInterpolator())
                    .start();
        } else {
            logContainer.animate().alpha(0f)
                    .setDuration(180)
                    .withEndAction(new Runnable() {
                        @Override public void run() {
                            logContainer.setVisibility(View.GONE);
                        }
                    })
                    .start();
        }
    }

    private void setDotColor(final int target) {
        if (statusDot == null || target == statusDotColor) return;
        ValueAnimator anim = ValueAnimator.ofObject(
                new ArgbEvaluator(), statusDotColor, target);
        anim.setDuration(420);
        anim.addUpdateListener(new ValueAnimator.AnimatorUpdateListener() {
            @Override public void onAnimationUpdate(ValueAnimator a) {
                int c = (Integer) a.getAnimatedValue();
                GradientDrawable dot = new GradientDrawable();
                dot.setShape(GradientDrawable.OVAL);
                dot.setColor(c);
                statusDot.setBackground(dot);
            }
        });
        statusDotColor = target;
        anim.start();
    }

    private void updateScanningPulse() {
        if (statusDot == null) return;
        statusDot.animate().cancel();
        if (scanning) {
            statusDot.setAlpha(1f);
            statusDot.animate().alpha(0.25f)
                    .setDuration(750)
                    .setInterpolator(new DecelerateInterpolator())
                    .withEndAction(new Runnable() {
                        @Override public void run() {
                            if (!scanning) return;
                            statusDot.animate().alpha(1f)
                                    .setDuration(750)
                                    .withEndAction(new Runnable() {
                                        @Override public void run() {
                                            updateScanningPulse();
                                        }
                                    })
                                    .start();
                        }
                    })
                    .start();
        } else {
            statusDot.animate().alpha(1f).setDuration(240).start();
        }
    }

    private void setValueAnimated(final int index, final String text) {
        ui.post(new Runnable() {
            @Override public void run() {
                TextView tv = valueViews[index];
                if (tv == null || text.equals(tv.getText().toString())) return;
                tv.setTextSize(index == 5 ? 44 : 30);
                tv.setTextColor(index == 5 ? colMonet : colText);
                tv.setTypeface(Typeface.create("sans-serif-medium",
                        Typeface.NORMAL));
                tv.setText(text);
                tv.setAlpha(0.35f);
                tv.setTranslationY(dp(5));
                tv.animate().alpha(1f).translationY(0f)
                        .setDuration(380)
                        .setInterpolator(new DecelerateInterpolator())
                        .start();
            }
        });
    }

    private int dp(int v) {
        return Math.round(v * getResources().getDisplayMetrics().density);
    }

    private void setStatus(final String s) {
        ui.post(new Runnable() {
            @Override public void run() {
                if (!s.equals(statusView.getText().toString())) {
                    statusView.setAlpha(0.4f);
                    statusView.animate().alpha(1f).setDuration(320)
                            .setInterpolator(new DecelerateInterpolator())
                            .start();
                }
                statusView.setText(s);
                if (connected) {
                    setDotColor(colMonet);
                } else if (scanning || connecting) {
                    setDotColor(colMonet);
                } else {
                    setDotColor(colTertiary);
                }
                updateScanningPulse();
                refreshSettingsInfo();
            }
        });
    }

    private void updateDeviceView() {
        ui.post(new Runnable() {
            @Override public void run() {
                String rssi = hasRssi ? (lastRssi + " dBm") : "-- dBm";
                deviceView.setText(deviceName + " · " + rssi);
                refreshSettingsInfo();
            }
        });
    }

    private void updateButton() {
        ui.post(new Runnable() {
            @Override public void run() {
                if (simMode) {
                    mainButton.setText("退出模拟模式");
                    mainButton.setTextColor(colAccent);
                    mainButton.setBackground(
                            rounded(colCard, colHairline, 14));
                } else if (connected || connecting) {
                    mainButton.setText("断开连接");
                    mainButton.setTextColor(colAccent);
                    mainButton.setBackground(
                            rounded(colCard, colHairline, 14));
                } else if (scanning) {
                    mainButton.setText("停止扫描");
                    mainButton.setTextColor(colAccent);
                    mainButton.setBackground(
                            rounded(colCard, colHairline, 14));
                } else {
                    mainButton.setText("扫描并连接");
                    mainButton.setTextColor(colOnAccent);
                    mainButton.setBackground(
                            rounded(colAccent, 0, 14));
                }
                updateScanningPulse();
                updateControlButtons();
            }
        });
    }

    private void log(final String msg) {
        final String line = timeFmt.format(new Date()) + "  " + msg + "\n";
        ui.post(new Runnable() {
            @Override public void run() {
                logBuf.append(line);
                if (logBuf.length() > MAX_LOG_CHARS) {
                    logBuf.delete(0, logBuf.length() - MAX_LOG_CHARS);
                }
                logView.setText(logBuf.toString());
                logScroll.post(new Runnable() {
                    @Override public void run() {
                        logScroll.fullScroll(View.FOCUS_DOWN);
                    }
                });
            }
        });
    }

    // ------------------------------------------------------------ permissions

    private List<String> missingPermissions() {
        List<String> need = new ArrayList<>();
        if (Build.VERSION.SDK_INT >= 31) {
            if (checkSelfPermission(Manifest.permission.BLUETOOTH_SCAN)
                    != PackageManager.PERMISSION_GRANTED) {
                need.add(Manifest.permission.BLUETOOTH_SCAN);
            }
            if (checkSelfPermission(Manifest.permission.BLUETOOTH_CONNECT)
                    != PackageManager.PERMISSION_GRANTED) {
                need.add(Manifest.permission.BLUETOOTH_CONNECT);
            }
        } else {
            if (checkSelfPermission(Manifest.permission.ACCESS_FINE_LOCATION)
                    != PackageManager.PERMISSION_GRANTED) {
                need.add(Manifest.permission.ACCESS_FINE_LOCATION);
            }
        }
        return need;
    }

    @Override
    public void onRequestPermissionsResult(int requestCode,
                                           String[] permissions,
                                           int[] grantResults) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults);
        if (requestCode != REQ_PERMISSIONS) return;
        if (missingPermissions().isEmpty()) {
            startScan();
        } else {
            setStatus("蓝牙权限未授予，无法扫描");
            log("权限被拒绝：" + Arrays.toString(permissions));
        }
    }

    // ------------------------------------------------------------------ scan

    private void onMainButton() {
        if (simMode) {
            setSimMode(false);
            return;
        }
        if (connected || connecting) {
            disconnect();
            return;
        }
        if (scanning) {
            stopScan();
            setStatus("已停止扫描");
            updateButton();
            return;
        }
        userDisconnect = false;
        List<String> missing = missingPermissions();
        if (!missing.isEmpty()) {
            requestPermissions(missing.toArray(new String[0]), REQ_PERMISSIONS);
            return;
        }
        startScan();
    }

    private void startScan() {
        if (simMode || adapter == null) return;
        if (!adapter.isEnabled()) {
            setStatus("蓝牙未开启，请先打开蓝牙");
            try {
                startActivity(new Intent(BluetoothAdapter.ACTION_REQUEST_ENABLE));
            } catch (Exception e) {
                log("请求开启蓝牙失败：" + e.getMessage());
            }
            return;
        }
        scanner = adapter.getBluetoothLeScanner();
        if (scanner == null) {
            setStatus("无法获取 BLE 扫描器");
            return;
        }
        ScanFilter filter = new ScanFilter.Builder()
                .setServiceUuid(new ParcelUuid(SERVICE_UUID))
                .build();
        ScanSettings settings = new ScanSettings.Builder()
                .setScanMode(ScanSettings.SCAN_MODE_LOW_LATENCY)
                .build();
        try {
            scanner.startScan(Arrays.asList(filter), settings, scanCallback);
        } catch (SecurityException e) {
            setStatus("缺少蓝牙扫描权限");
            log("startScan SecurityException：" + e.getMessage());
            return;
        }
        scanning = true;
        setStatus("正在扫描…");
        log("开始扫描");
        ui.removeCallbacks(scanTimeout);
        ui.postDelayed(scanTimeout, SCAN_TIMEOUT_MS);
        updateButton();
    }

    private void stopScan() {
        ui.removeCallbacks(scanTimeout);
        stopScanQuietly();
        scanning = false;
    }

    private void stopScanQuietly() {
        if (scanner != null) {
            try {
                scanner.stopScan(scanCallback);
            } catch (Exception ignored) {
            }
        }
    }

    private final ScanCallback scanCallback = new ScanCallback() {
        @Override
        public void onScanResult(int callbackType, ScanResult result) {
            if (result == null || result.getDevice() == null) return;
            BluetoothDevice device = result.getDevice();
            String name = null;
            try {
                if (result.getScanRecord() != null) {
                    name = result.getScanRecord().getDeviceName();
                }
                if (name == null) name = device.getName();
            } catch (SecurityException ignored) {
            }
            if (name != null) {
                name = name.replace('\u0000', ' ').trim()
                        .replaceAll("[\\s<]+$", "")
                        .replaceAll("\\s+", " ");
            }
            if (name == null || name.isEmpty()
                    || !name.toLowerCase(Locale.US)
                            .startsWith(NAME_PREFIX.toLowerCase(Locale.US))) {
                return;
            }
            stopScan();
            deviceName = name;
            lastRssi = result.getRssi();
            hasRssi = true;
            updateDeviceView();
            log("发现设备 " + name + " · " + lastRssi + " dBm");
            connect(device);
        }

        @Override
        public void onScanFailed(int errorCode) {
            scanning = false;
            setStatus("扫描失败，错误码 " + errorCode);
            log("扫描失败 errorCode=" + errorCode);
            updateButton();
        }
    };

    // ------------------------------------------------------------------ GATT

    private void connect(BluetoothDevice device) {
        connecting = true;
        setStatus("连接中… " + deviceName);
        updateButton();
        try {
            if (Build.VERSION.SDK_INT >= 23) {
                gatt = device.connectGatt(this, false, gattCallback,
                        BluetoothDevice.TRANSPORT_LE);
            } else {
                gatt = device.connectGatt(this, false, gattCallback);
            }
        } catch (SecurityException e) {
            connecting = false;
            setStatus("缺少蓝牙连接权限");
            log("connectGatt SecurityException：" + e.getMessage());
            updateButton();
        }
    }

    private void disconnect() {
        if (connected || connecting) hapticDisconnect();
        userDisconnect = true;
        ui.removeCallbacks(autoReconnect);
        log("用户断开");
        ui.removeCallbacks(rssiPoll);
        if (gatt != null) {
            try {
                gatt.disconnect();
            } catch (Exception ignored) {
            }
        }
        closeGatt();
        connected = false;
        connecting = false;
        resetFansForDisconnect();
        hideWarning();
        setStatus("已断开");
        updateButton();
    }

    private void closeGatt() {
        if (gatt != null) {
            try {
                gatt.close();
            } catch (Exception ignored) {
            }
            gatt = null;
        }
        notifyChar = null;
        writeChar = null;
        unlocked = false;
        writeQueue.clear();
        writeBusy = false;
    }

    private final BluetoothGattCallback gattCallback =
            new BluetoothGattCallback() {
        @Override
        public void onConnectionStateChange(BluetoothGatt g, int status,
                                            int newState) {
            if (simMode) return;  // stale callback after sim took over
            if (newState == BluetoothProfile.STATE_CONNECTED) {
                connected = true;
                connecting = false;
                setStatus("正在连接…");
                log("已连接 status=" + status);
                updateButton();
                try {
                    g.discoverServices();
                } catch (SecurityException e) {
                    log("discoverServices SecurityException：" + e.getMessage());
                }
            } else if (newState == BluetoothProfile.STATE_DISCONNECTED) {
                boolean wasConnected = connected || connecting;
                connected = false;
                connecting = false;
                resetFansForDisconnect();
                ui.post(new Runnable() {
                    @Override public void run() {
                        if (tempView != null) {
                            cancelTempColorAnim();
                            tempDisplayColor = colTertiary;
                            tempView.setText("--");
                            tempView.setTextColor(colTertiary);
                        }
                        hideWarning();
                    }
                });
                ui.removeCallbacks(rssiPoll);
                closeGatt();
                if (wasConnected && !userDisconnect) {
                    hapticDisconnect();
                    setStatus(deviceResetPending
                            ? "设备重启中，准备重连…" : "连接已断开，准备重连…");
                    log("连接断开 status=" + status
                            + (deviceResetPending
                                    ? "（设备重启后自动重连）"
                                    : "（自动重连）"));
                    deviceResetPending = false;
                    ui.removeCallbacks(autoReconnect);
                    ui.postDelayed(autoReconnect, 2000);
                } else {
                    setStatus("已断开");
                    if (wasConnected) log("连接断开 status=" + status);
                }
                updateButton();
            }
        }

        @Override
        public void onServicesDiscovered(BluetoothGatt g, int status) {
            if (simMode) return;
            if (status != BluetoothGatt.GATT_SUCCESS) {
                setStatus("服务发现失败 status=" + status);
                log("服务发现失败 status=" + status);
                return;
            }
            BluetoothGattService service = g.getService(SERVICE_UUID);
            if (service == null) {
                setStatus("未找到 FFF0 服务");
                log("未找到 FFF0 服务");
                return;
            }
            notifyChar = service.getCharacteristic(NOTIFY_CHAR_UUID);
            if (notifyChar == null) {
                setStatus("未找到 FFF1 特征值");
                log("未找到 FFF1 特征值");
                return;
            }
            writeChar = service.getCharacteristic(WRITE_CHAR_UUID);
            log(writeChar != null
                    ? "找到 FFF0/FFF1/FFF2，开启通知"
                    : "找到 FFF0/FFF1，未找到 FFF2（无法控制）");
            try {
                g.setCharacteristicNotification(notifyChar, true);
                BluetoothGattDescriptor cccd =
                        notifyChar.getDescriptor(CCCD_UUID);
                if (cccd != null) {
                    // The ONLY GATT write in this app: CCCD to enable notify.
                    if (Build.VERSION.SDK_INT >= 33) {
                        g.writeDescriptor(cccd,
                                BluetoothGattDescriptor.ENABLE_NOTIFICATION_VALUE);
                    } else {
                        cccd.setValue(
                                BluetoothGattDescriptor.ENABLE_NOTIFICATION_VALUE);
                        g.writeDescriptor(cccd);
                    }
                } else {
                    log("FFF1 无 CCCD 描述符，无法开启通知");
                }
            } catch (SecurityException e) {
                log("开启通知 SecurityException：" + e.getMessage());
            }
            setStatus("已连接");
            hapticConnect();
            updateButton();
            ui.removeCallbacks(rssiPoll);
            ui.postDelayed(rssiPoll, 3000);
        }

        @Override
        public void onDescriptorWrite(BluetoothGatt g,
                                      BluetoothGattDescriptor descriptor,
                                      int status) {
            if (status == BluetoothGatt.GATT_SUCCESS) {
                log("通知已开启，等待数据包");
            } else {
                log("CCCD 写入失败 status=" + status);
            }
        }

        @Override
        public void onReadRemoteRssi(BluetoothGatt g, int rssi, int status) {
            if (status == BluetoothGatt.GATT_SUCCESS) {
                lastRssi = rssi;
                hasRssi = true;
                updateDeviceView();
            }
        }

        @Deprecated
        @Override
        public void onCharacteristicChanged(BluetoothGatt g,
                                            BluetoothGattCharacteristic ch) {
            handlePacket(ch.getValue(), "通知");
        }

        @Override
        public void onCharacteristicChanged(BluetoothGatt g,
                                            BluetoothGattCharacteristic ch,
                                            byte[] value) {
            handlePacket(value, "通知");
        }
    };


    // ---------------------------------------------------------------- packet

    private void handlePacket(byte[] data, String source) {
        if (simMode) return;
        if (data == null || data.length == 0) {
            log(source + "：空数据包");
            return;
        }
        String hex = toHex(data);
        long now = System.currentTimeMillis();
        if (hex.equals(lastPacketHex) && now - lastPacketAtMs < 200) {
            return; // duplicate callback delivery, not a new packet
        }

        // Device acknowledgement for parameter writes (A5 A5).
        if (data.length == 2 && (data[0] & 0xFF) == 0xA5
                && (data[1] & 0xFF) == 0xA5) {
            lastPacketHex = hex;
            lastPacketAtMs = now;
            log("设备确认 " + hex);
            return;
        }

        // Device reset notice: A5 23 + ASCII "AT+RST\r\n" (10 bytes),
        // followed by a disconnect. Log it as a reset, not a bad packet;
        // the disconnect handler auto-reconnects.
        if (isResetPacket(data)) {
            if (repeatCount > 1) {
                log("相同数据包共重复 " + repeatCount + " 次");
            }
            lastPacketHex = hex;
            lastPacketAtMs = now;
            repeatCount = 1;
            deviceResetPending = true;
            log("设备重启提示 AT+RST，等待断开后自动重连");
            final String hexFinal = hex;
            ui.post(new Runnable() {
                @Override public void run() {
                    rawView.setText("设备重启提示 AT+RST\n最新数据包\n"
                            + hexFinal);
                }
            });
            return;
        }

        boolean identical = hex.equals(lastPacketHex);
        if (identical) {
            repeatCount++;
        } else {
            if (repeatCount > 1) {
                log("相同数据包共重复 " + repeatCount + " 次");
            }
            repeatCount = 1;
        }
        lastPacketHex = hex;
        lastPacketAtMs = now;
        final int repeats = repeatCount;
        final String receivedAt = timeFmt.format(new Date(now));

        boolean headerOk = (data[0] & 0xFF) == 0xA5;
        boolean lenOk = data.length == 18;

        // Confirmed on real device: 18-byte packet, checksum at data[17]
        // is the low byte of sum(bytes 1..16). Both observed packets match
        // (EE -> E8, F0 -> EA).
        int simpleSum = -1;
        int checksumByte = -1;
        boolean checksumOk = false;
        if (lenOk) {
            int sum = 0;
            for (int i = 1; i <= 16; i++) sum += data[i] & 0xFF;
            simpleSum = sum & 0xFF;
            checksumByte = data[17] & 0xFF;
            checksumOk = simpleSum == checksumByte;
        }
        final String checksumDiag = lenOk
                ? String.format(Locale.US, "校验和 %02X · %s",
                        checksumByte, checksumOk ? "已通过" : "未通过")
                : "校验和 --";

        boolean plausible = false;
        if (headerOk && lenOk) {
            int stop0 = data[1] & 0xFF;
            int start0 = data[2] & 0xFF;
            int full0 = data[3] & 0xFF;
            int warn0 = data[4] & 0xFF;
            int initial0 = data[5] & 0xFF;
            plausible = stop0 <= 120 && start0 <= 120 && full0 <= 120
                    && warn0 <= 120 && initial0 <= 100
                    && stop0 <= start0 && start0 < full0 && full0 <= warn0;
        }
        boolean valid = headerOk && lenOk && checksumOk && plausible;

        // Identical packets arrive about every 2 seconds: collapse them in
        // the log (summary every 30 repeats, about once a minute), while
        // still refreshing the raw area's last-received time and count.
        if (!identical) {
            log(source + " " + hex + (valid
                    ? "  [校验通过，已解析]"
                    : "  [未解析 header=" + headerOk + " len=" + data.length
                            + " checksum=" + checksumOk
                            + " plausible=" + plausible + "]"));
        } else if (repeats % 30 == 0) {
            log("相同数据包已连续接收 " + repeats + " 次（仍在接收）");
        }

        final String hexFinal = hex;
        if (!valid) {
            ui.post(new Runnable() {
                @Override public void run() {
                    rawView.setText("最新数据包\n" + hexFinal
                            + "\n" + checksumDiag
                            + "\n最近接收 " + receivedAt
                            + (repeats > 1
                                    ? " · 相同包连续 " + repeats + " 次" : "")
                            + "\n校验未通过，未解析");
                }
            });
            return;
        }

        final int stop = data[1] & 0xFF;
        final int start = data[2] & 0xFF;
        final int full = data[3] & 0xFF;
        final int warn = data[4] & 0xFF;
        final int initial = data[5] & 0xFF;
        final int b6 = data[6] & 0xFF;
        final int b7 = data[7] & 0xFF;
        StringBuilder rest = new StringBuilder();
        for (int i = 8; i <= 16; i++) {
            if (rest.length() > 0) rest.append(' ');
            rest.append(String.format(Locale.US, "%02X", data[i] & 0xFF));
        }
        final String restStr = rest.toString();

        setValueAnimated(0, start + "°C");
        setValueAnimated(1, full + "°C");
        setValueAnimated(2, stop + "°C");
        setValueAnimated(3, warn + "°C");
        setValueAnimated(4, initial + "%");
        setValueAnimated(5, (data[9] & 0xFF) + "%");
        // Provisional single-point calibration (13.8C <-> byte7 237,
        // captured 2026-12-19): temp = byte7 - 223.2. Slope unverified.
        final double tempC = b7 - 223.2;
        final String tempText = String.format(Locale.US, "%.1f°C", tempC);
        ui.post(new Runnable() {
            @Override public void run() {
                if (tempView == null
                        || tempText.equals(tempView.getText().toString())) {
                    return;
                }
                tempView.setTextSize(40);
                if (tempColorAnim == null) {
                    tempDisplayColor =
                            warnBannerShown ? colDanger : colText;
                    tempView.setTextColor(tempDisplayColor);
                }
                tempView.setTypeface(Typeface.create(
                        "sans-serif-medium", Typeface.NORMAL));
                tempView.setText(tempText);
                tempView.setAlpha(0.35f);
                tempView.setTranslationY(dp(5));
                tempView.animate().alpha(1f).translationY(0f)
                        .setDuration(380)
                        .setInterpolator(new DecelerateInterpolator())
                        .start();
            }
        });
        // Real temperature at/over the warning threshold: one
        // clear buzz per crossing (re-arms 2C below the threshold).
        if (tempC >= warn && !warnLatched) {
            warnLatched = true;
            hapticWarn();
            log("控制器温度 " + tempText + " 已达警告温度 " + warn + "°C");
        } else if (tempC < warn - 2) {
            warnLatched = false;
        }
        updateWarningState(tempC, warn);
        final int[] rpm = new int[3];
        for (int i = 0; i < 3; i++) {
            rpm[i] = (data[11 + i * 2] & 0xFF)
                    | ((data[12 + i * 2] & 0xFF) << 8);
        }
        lastParams = new int[]{stop, start, full, warn, initial};
        refreshSettingsInfo();
        ui.post(new Runnable() {
            @Override public void run() {
                for (int i = 0; i < 3; i++) {
                    rpmViews[i].setText(String.format(Locale.US, "%,d", rpm[i] * 10));
                    rpmViews[i].setTextColor(colText);
                    fanRpm[i] = rpm[i] * 10;
                }
                refreshFanViews();
                ensureFanAnimation();
                refreshSegmented();
                if (!customSynced) {
                    System.arraycopy(lastParams, 0, customValues, 0, 5);
                    customSynced = true;
                    refreshCustomUi();
                }
            }
        });
        ui.post(new Runnable() {
            @Override public void run() {
                rawView.setText(String.format(Locale.US,
                        "未知字节  byte6 0x%02X · byte7 0x%02X"
                                + "（温度 %s，暂定公式）"
                                + "\n其余字节  %s"
                                + "\n%s · 最近接收 %s%s"
                                + "\n最新数据包\n%s",
                        b6, b7, tempText, restStr, checksumDiag, receivedAt,
                        repeats > 1
                                ? " · 相同包连续 " + repeats + " 次" : "",
                        hexFinal));
            }
        });
    }

    private static boolean isResetPacket(byte[] data) {
        // A5 23 41 54 2B 52 53 54 0D 0A  ==  A5 23 + "AT+RST\r\n"
        if (data.length != 10) return false;
        if ((data[0] & 0xFF) != 0xA5 || (data[1] & 0xFF) != 0x23) {
            return false;
        }
        String ascii = new String(data, 2, 8,
                java.nio.charset.StandardCharsets.US_ASCII);
        return ascii.startsWith("AT+") && ascii.contains("RST");
    }

    private static String toHex(byte[] data) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < data.length; i++) {
            if (i > 0) sb.append(' ');
            sb.append(String.format(Locale.US, "%02X", data[i] & 0xFF));
        }
        return sb.toString();
    }
}
