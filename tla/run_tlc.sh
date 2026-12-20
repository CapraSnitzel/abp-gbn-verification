#!/usr/bin/env sh
set -e

JAR="${TLA2TOOLS:-}"
if [ -z "$JAR" ]; then
  JAR=$(find "$HOME/.vscode/extensions" "$HOME/.vscode-insiders/extensions" \
             "$HOME/.cursor/extensions" -name tla2tools.jar 2>/dev/null | head -n 1)
fi
if [ -z "$JAR" ]; then
  echo "tla2tools.jar not found. Install the TLA+ VS Code extension, or set TLA2TOOLS=/path/to/tla2tools.jar" >&2
  exit 1
fi

cd "$(dirname "$0")"
exec java -XX:+UseParallelGC -cp "$JAR" tlc2.TLC -workers auto "$@"