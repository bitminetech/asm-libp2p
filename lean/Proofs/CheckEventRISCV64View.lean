import Proofs.CheckEventRISCV64Memory
import Proofs.VarintLengthRISCV64Output
import Proofs.CheckEventBuffers
noncomputable section

namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord patchByte)
variable {c : Call} {p : Mapping} {s t u : Machine} {x y v : Word}

theorem readView (p : Mapping) (t : Machine) (x : Word) :
    loadWord p t x = (view p t).read64 x := by
  simp [loadWord,mappedBytes,Arm64.Memory.read64,BitVec.add_assoc]
  rfl

theorem writeByte (e : Boundary c p s) (t : Machine) (x : Word) (b : BitVec 8) :
    view p (patchByte t x b) = (view p t).write8 x b := by
  apply congrArg Arm64.Memory.mk
  funext a
  by_cases eq : a = x <;>
    simp [view,Arm64.Memory.ofFn,Arm64.Memory.rawPerm,Placement.view,patchByte,e.flat,
      Std.ExtHashMap.getElem?_insert,BitVec.toNat_inj,eq,Ne.symm]

theorem writeView (e : Boundary c p s) (t : Machine) (x v : Word) :
    view p (storeWord p t x v) = (view p t).write64 x v := by
  simp only [storeWord,e.flat,patchWord,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
    List.foldl_cons,List.foldl_nil,writeByte e]
  have byte (i : Nat) : (v >>> i).setWidth 8 = v.extractLsb' i 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [BitVec.getLsbD_ushiftRight,hk]
  simp only [byte]
  simp [Arm64.Memory.write64]

theorem Same.store (e : Boundary c p s) (h : Same c p s t)
    (w : c.writable x) (v : Word) : Same c p s (storeWord p t x v) := by
  intro y mapped off
  change (patchWord t (p.physical x) v).mem[y.toNat]? = s.mem[y.toNat]?
  rw [e.flat,ShellPollSet.RISCV64.patchWord_outside]
  · exact h _ mapped off
  · intro j hj eq
    subst y
    exact off (wordOwned e w j hj)

theorem preserve (e : Boundary c p s) (h : Same c p s t) :
    Inputs c.a (loadWord p t) (p.view t).byteAt := by
  have byte (a : Word) (ha : c.a.data a) : (p.view t).byteAt a = (p.view s).byteAt a := by
    simp only [Placement.view,e.flat]
    have := h a (e.data a ha) (fun hw => e.stackApart _ hw ha)
    rw [this]
  apply e.inputs.transfer _ byte
  intro x hx
  rw [readView,readView]
  exact Unchanged.whole (fun y hy => byte _ (Args.readData hx _ hy))

end Libp2p.CheckEvent.RISCV64
