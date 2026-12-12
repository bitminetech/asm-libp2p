import Reference.QConnOf

open Libp2p
open Libp2p.QConnOf

private def sample (count : Nat) (positive : 0 < count) (bounded : count ≤ 65536)
    (index : Nat) (phase : BitVec 32) (flags handle stored : BitVec 64) : Lookup :=
  let start := 2016
  let geometry : Conn.Geometry := ⟨start, count⟩
  let map := start + count * Conn.stride + 8
  let extent := map + count * QConnBind.mapStride
  let valid : Conn.Valid extent geometry :=
    ⟨by change 2008 ≤ 2016; decide, by change 2016 % 8 = 0; decide, positive, bounded, by dsimp [geometry, extent, map]; omega,
      by dsimp [extent, map, QConnBind.mapStride, Conn.stride, start]; omega⟩
  { extent := extent
    geometry := geometry
    map := map
    layout := ⟨valid, by dsimp [geometry, map]; omega, by
      simp [map, start, Conn.stride, QConnBind.wordAlignment, Nat.add_mod, Nat.mul_mod],
      Nat.le_refl _⟩
    handle := handle
    entry := fun _ => BitVec.ofNat 32 index
    phase := fun _ => phase
    flags := fun _ => flags
    boundHandle := fun _ => stored }

def main : IO Unit := do
  let mut tested := 0
  for count in [1, 17, 65536] do
    if fit : 0 < count ∧ count ≤ 65536 then
      for key in [0, count - 1, count, 0x80000000, 0xffffffff] do
        for index in [0, count / 2, count - 1, count, 0xffffffff] do
          for phase in ([0, 1, 0x80000000] : List (BitVec 32)) do
            for flags in ([0, 0xfffffffffffffbff, 1024] : List (BitVec 64)) do
              for generation in [0, 0x80000000, 0xffffffff] do
                for mismatch in [false, true] do
                  let handle := BitVec.ofNat 64 (generation * 2^32 + key)
                  let stored := if mismatch then handle ^^^ 0x8000000000000000#64 else handle
                  let lookup := sample count fit.1 fit.2 index phase flags handle stored
                  let expected := if key < count && index < count && phase != 0 &&
                      (flags &&& 1024) != 0 && !mismatch then 2016 + index * 1680 else 0
                  if lookup.key != key || lookup.index != index || lookup.result != expected then
                    throw (IO.userError s!"QConnOf reference mismatch at {count}, {key}, {index}, {generation}")
                  tested := tested + 1
    else
      throw (IO.userError s!"invalid QConnOf vector table count {count}")
  IO.println s!"QConnOf reference vectors: {tested} cases passed"
