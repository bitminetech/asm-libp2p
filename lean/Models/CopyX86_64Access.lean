import Models.CopyX86_64
import Models.VarintPutX86_64

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation observe)

abbrev Access := Option (Val × Nat) × Option (Val × Nat)

def Observation.access (event : Observation) : Access := (event.read, event.write)

def descriptorOffset (site : Site) : Option Val :=
  match site.val with
  | 0 => some 40
  | 1 => some 32
  | 2 => some 16
  | 8 => some 24
  | 9 => some 8
  | 10 => some 0
  | 24 => some 16
  | _ => none

def descriptorAccess (descriptor : Val) (site : Site) : Access :=
  ((descriptorOffset site).map (fun offset => (descriptor + offset, 8)), none)

def quiet : Access := (none, none)

def passAccess (width : Nat) (src dst : Val) : List Access :=
  [quiet, quiet, (some (src, width), none), (none, some (dst, width)),
    quiet, quiet, quiet, quiet]

def passesAccess (width : Nat) : Nat → Val → Val → List Access
  | 0, _, _ => []
  | n + 1, src, dst =>
    let stride := BitVec.ofNat 64 width
    passAccess width src dst ++ passesAccess width n (src + stride) (dst + stride)

def payloadAccess (src dst count : Val) : List Access :=
  let words := count.toNat / 8
  let stride := BitVec.ofNat 64 (8 * words)
  passesAccess 8 words src dst ++ [quiet, quiet] ++
    passesAccess 1 (count.toNat % 8) (src + stride) (dst + stride) ++ [quiet, quiet]

def logEvents : List Site → Cpu → List Observation
  | [], _ => []
  | i :: rest, s => observe s instructions[i.val]! ::
      logEvents rest (step instructions[i.val]! s)


end Libp2p.Copy.X86_64
