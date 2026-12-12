import Reference.CheckAddr

open Libp2p.CheckAddr

def families : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 0x10004, 0x8000000000000004,
   0x8000000000000006, 0xfffffffffffffffe, 0xffffffffffffffff]

def ports : List Nat :=
  [0, 1, 80, 443, 32768, 65534, 65535, 65536, 65537, 0x100000001,
   0x8000000000000000, 0xffffffffffffffff]

def main : IO Unit := do
  for family in families do
    for port in ports do
      let expected := if (family == 4 || family == 6) && port < 65536 then 0 else 2
      if (status (BitVec.ofNat 64 family) (BitVec.ofNat 64 port)).toNat != expected then
        throw (IO.userError s!"CheckAddr reference mismatch at {family}, {port}")
  IO.println s!"CheckAddr reference vectors: {families.length * ports.length} cases passed"
