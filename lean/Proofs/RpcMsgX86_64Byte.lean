import Proofs.RpcMsgX86_64Scratch

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def protectedByte (c : Call) (x : Word) := covers c.frame 48 x ∨ covers (c.frame+624) 16 x

theorem Slots.byteAt (h : Slots c s m) (a : Word) (b : Byte)
    (away : ¬protectedByte c a) : Slots c s (m.write8 a b) := by
  apply h.retain
  intro j lo hi al
  apply Unchanged.whole
  intro x hx
  have ne : x ≠ a := by
    intro eq
    subst x
    apply away
    exact .inl (hx.slice (by omega))
  simp [Arm64.Memory.read8,Arm64.Memory.write8,ne]


theorem single (h : Same c s t.mem) (ok : c.owned x) (b : Byte) :
    Same c s (t.mem.writeSize .b x (b.setWidth 64)) := by
  intro a ha
  have ne : a ≠ x := fun eq => ha (eq.symm ▸ ok)
  simpa [Mem.writeSize,Mem.writeN,Mem.write,Mem.read,ne,List.find?,Ne.symm ne] using h a ha

theorem byteViewStore (m : Mem) (x : Word) (b : Byte) :
    view (m.writeSize .b x (b.setWidth 64)) = (view m).write8 x b := by
  apply congrArg Arm64.Memory.mk
  funext a
  have aux (h : a ≠ x) : x ≠ a := Ne.symm h
  by_cases eq : a = x <;> simp [view,byteView,Arm64.Memory.ofFn,Arm64.Memory.rawPerm,Arm64.Memory.write8,
    Mem.writeSize,Mem.writeN,Mem.write,Mem.read,eq,List.find?,Ne.symm,aux] <;> try simp [aux eq]


end Libp2p.RpcMsg.X86_64
