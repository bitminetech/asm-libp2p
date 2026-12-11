import Reference.BackoffSecs

open Libp2p.BackoffSecs

private def check (milliseconds : UInt64) : IO Unit := do
  let ms := milliseconds.toNat
  let expected := ms / 1000 + (if ms % 1000 = 0 then 0 else 1)
  unless seconds ms == expected do
    throw (IO.userError s!"backoff reference disagrees at {ms}")

def main : IO Unit := do
  let mut sample : UInt64 := 0x4ca4208246eb695e
  for i in [0:4000] do
    sample := sample ^^^ (sample <<< 13)
    sample := sample ^^^ (sample >>> 7)
    sample := sample ^^^ (sample <<< 17)
    check (UInt64.ofNat i)
    check (0xffffffffffffffff - UInt64.ofNat i)
    check sample
  IO.println "REFERENCE VECTORS PASS 12000"
