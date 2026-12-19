#!/usr/bin/env bash
# Build the public APK (v1.0.3) without Gradle.
# Requires: JDK 17+ and Android SDK with build-tools 34.0.0 + platform android-34.
# Set JAVA_HOME and ANDROID_HOME (or ANDROID_SDK_ROOT) if they are not on PATH,
# or drop a local toolchain into tools/jdk and tools/android-sdk.
set -euo pipefail
cd "$(dirname "$0")"

if [ -z "${JAVA_HOME:-}" ] && [ -d "$PWD/tools/jdk" ]; then
  JAVA_HOME="$PWD/tools/jdk"
fi
SDK="${ANDROID_HOME:-${ANDROID_SDK_ROOT:-}}"
if [ -z "$SDK" ] && [ -d "$PWD/tools/android-sdk" ]; then
  SDK="$PWD/tools/android-sdk"
fi
if [ -z "${JAVA_HOME:-}" ] || [ -z "$SDK" ]; then
  echo "请先设置 JAVA_HOME 与 ANDROID_HOME（需 build-tools 34.0.0、platform android-34）" >&2
  exit 1
fi
BT="$SDK/build-tools/34.0.0"
ANDROID_JAR="$SDK/platforms/android-34/android.jar"
export JAVA_HOME
export PATH="$JAVA_HOME/bin:$PATH"
export LC_ALL=C.UTF-8
export LANG=C.UTF-8
export JAVA_TOOL_OPTIONS="-Dfile.encoding=UTF-8 -Dsun.jnu.encoding=UTF-8"

rm -rf build/classes build/dex build/compiled-res build/unsigned.apk build/aligned.apk
mkdir -p build/classes build/dex build/compiled-res release

echo "== javac =="
javac -encoding UTF-8 -source 8 -target 8 \
  -bootclasspath "$ANDROID_JAR" \
  -d build/classes \
  src/com/z/yufengfan/readonly/MainActivity.java

echo "== d8 =="
"$BT/d8" --lib "$ANDROID_JAR" --min-api 26 \
  --output build/dex \
  $(find build/classes -name '*.class')

echo "== aapt2 compile res =="
"$BT/aapt2" compile --dir res -o build/compiled-res
echo "== aapt2 link =="
"$BT/aapt2" link \
  -I "$ANDROID_JAR" \
  --manifest AndroidManifest.xml \
  --min-sdk-version 26 \
  --target-sdk-version 34 \
  --version-code 15 \
  --version-name 1.0.3 \
  -o build/unsigned.apk \
  build/compiled-res/*.flat

echo "== add classes.dex =="
(cd build/dex && zip -q ../unsigned.apk classes.dex)

echo "== zipalign =="
"$BT/zipalign" -f -p 4 build/unsigned.apk build/aligned.apk

# Debug signing key, generated locally on first build (never committed).
if [ ! -f build/debug.keystore ]; then
  echo "== generate debug key =="
  keytool -genkeypair -v \
    -keystore build/debug.keystore \
    -storepass android -keypass android \
    -alias androiddebugkey \
    -keyalg RSA -keysize 2048 -validity 10000 \
    -dname "CN=Android Debug,O=Android,C=US"
fi

OUT="$PWD/release/yufeng-fan-control-v1.0.3.apk"
echo "== apksigner sign =="
"$BT/apksigner" sign \
  --ks build/debug.keystore \
  --ks-pass pass:android \
  --key-pass pass:android \
  --ks-key-alias androiddebugkey \
  --out "$OUT" \
  build/aligned.apk
echo "== verify =="
"$BT/apksigner" verify --verbose --print-certs "$OUT"
"$BT/zipalign" -c -p 4 "$OUT"
"$BT/aapt" dump badging "$OUT"
ls -lh "$OUT"
sha256sum "$OUT"
echo "APK: $OUT"
