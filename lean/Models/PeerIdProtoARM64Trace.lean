import Models.PeerIdProtoARM64Entry
import Models.PeerIdProtoBounds

namespace Libp2p.PeerIdProto.ARM64
open Arm64
open Crypto.ARM64.Imported (DataAccess dataAccesses nonvolatile returnStable)

def pair (w : Bool) (p : Word) : List DataAccess := [⟨w,p,8⟩,⟨w,p+8,8⟩]

def touches (q : Layout) : Nat → List DataAccess
  | 0 => pair true q.pack
  | 2 => [⟨false,q.transcript+16,8⟩]
  | 6 | 16 => [⟨true,q.dst,8⟩]
  | 7 => pair false (q.transcript+24)
  | 8 => pair true (q.dst+8)
  | 9 => pair false (q.transcript+40)
  | 10 => pair true (q.dst+24)
  | 11 => pair false (q.transcript+56)
  | 12 => pair true (q.dst+40)
  | 19 => pair false q.pack
  | _ => []

structure Fetched (base : Word) (imm : Relocation) (q : Layout) (i : Nat) (s : State) : Prop where
  inside : i < 21
  pc : s.pc = base + word (4*i)
  live : s.status = .Running
  aligned : s.pc.toNat % 4 = 0
  exec : s.mem.canExec s.pc 4 = true
  loaded : s.mem.read32 s.pc = (words imm)[i]!
  decoded : decode (s.mem.read32 s.pc) = some (instructions imm)[i]!
  observed : dataAccesses (instructions imm)[i]! s = touches q i

abbrev retire (d : Relocation) (i : Nat) (s : State) :=
  execInstWithSvc noSyscalls (instructions d)[i]! s

inductive Segment (base : Word) (imm : Relocation) (q : Layout) (first : Nat) (s : State) :
    Nat → State → Prop where
  | start : Segment base imm q first s first s
  | snoc {i : Nat} {t : State} :
      Segment base imm q first s i t → Fetched base imm q i t →
      Segment base imm q first s (i+1) (retire imm i t)

def kept (s t : State) : Prop :=
  returnStable t = returnStable s ∧ ∀ i : Fin 11, nonvolatile t ⟨i.val, by omega⟩ =
    nonvolatile s ⟨i.val,by omega⟩


end Libp2p.PeerIdProto.ARM64
