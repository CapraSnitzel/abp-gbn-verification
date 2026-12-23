#!/usr/bin/env bash
set -e
cd "$(dirname "$0")/.."

run() {
  local out marker
  marker=$(mktemp)
  out=$(./tla/run_tlc.sh -workers 1 -config "$2" "$3" || true)

  printf '%s\n' "$out" \
    | awk '/^Error:/{p=1} /states generated, /{p=0} p && !/CounterExample written/' \
    > "traces/$1.txt"

  local bin
  bin=$(find tla -name "*_TTrace_*.bin" -newer "$marker" | head -n 1)
  if [ -n "$bin" ]; then
    mv "$bin" "traces/$1.tlc"
    rm -f "${bin%.bin}.tla" 
  else
    echo "Warning: no binary trace written for $1" >&2
  fi

  rm -f "$marker"

  if ! grep -q "violated" "traces/$1.txt"; then
    echo "Warning: no violation found for $1 (see traces/$1.txt)" >&2
  fi
}

# ABP
run abp-reordering                 variants/ABP_Reorder.cfg      variants/ABP_Reorder.tla     
run abp-no-fairness                variants/ABP_NoFairness.cfg   ABP.tla
run abp-unlimited-duplication      variants/ABP_UnlimitedDup.cfg variants/ABP_UnlimitedDup.tla
run abp-receiver-without-bit-check variants/ABP_NoBitCheck.cfg   variants/ABP_NoBitCheck.tla

# GBN
run gbn-window-equals-modulus      variants/GBN_WM.cfg           GBN.tla
run gbn-reordering                 variants/GBN_Reorder.cfg      variants/GBN_Reorder.tla
run gbn-lose-expected              variants/GBN_LoseExpected.cfg variants/GBN_LoseExpected.tla

echo "Done. First lines of each trace:"
head -n 1 traces/*.txt
ls -l traces/*.tlc