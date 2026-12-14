import Reference.ShellLayout

open Libp2p.ShellLayout

def main : IO Unit := do
  let mut count := 0
  for cap in [0, 1, 2, 65535, 65536, 65537, 2^64 - 1] do
    for buf in [0, 4095, 4096, 4097, 4098, 4099, 4100, 4101, 4102, 4103, 4104,
        1073741823, 1073741824, 1073741825, 2^64 - 1] do
      let p : Params := ⟨BitVec.ofNat 64 cap, BitVec.ofNat 64 buf⟩
      let ok := 1 ≤ cap && cap ≤ 65536 && 4096 ≤ buf && buf ≤ 1073741824
      let padded := 8 * ((buf + 7) / 8)
      let entry := 264 + 16 * (24 + cap)
      let total := entry + cap * (32 + padded)
      let expected := [total, cap, padded, 32 + padded, 264, entry].map (BitVec.ofNat 64)
      unless (reference p).status == (if ok then 0 else 2) &&
          fields p == (if ok then some expected else none) do
        throw <| IO.userError s!"layout mismatch for capacity {cap} and buffer {buf}"
      count := count + 1
  IO.println s!"ShellLayout Lean reference passed {count} vectors"
