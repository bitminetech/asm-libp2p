import Proofs.PeerFindRISCV64Restore

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine} {sp : Address}


structure ABI (l : Layout) (initial t : Machine) (top ra : Address) : Prop where
  pc : t.regs.get? .PC = some ra
  link : G.x1.get t = some ra
  stack : G.x2.get t = some top
  restored : ∀ k < 13, (savedReg k).get t = (savedReg k).get initial
  stable : Stable l.p initial t

theorem finish {top ra : Address} (start : At l initial 64 s)
    (pointer : G.x2.get s = some (top - 176)) (link : G.x1.get initial = some ra)
    (even : Sail.BitVec.access ra 0 = 0#1) (status : G.x10.get s = some 0)
    (kept : ∀ k < 13, (savedReg k).get s = (savedReg k).get initial) :
    ∃ t, Segment l s t 2 [plain l.base 64, plain l.base 65] ∧ Frame l.p l.writes initial t ∧ ABI l initial t top ra ∧
      G.x10.get t = some 0 ∧ l.p.view t = l.p.view s := by
  obtain ⟨a,at65⟩ := start.addi .x2 .x2 176 pointer rfl (sequential_eq _ 64 65 rfl)
  have cancel : top - 176 + (176 : BitVec 12).signExtend 64 = top := BitVec.sub_add_cancel _ _
  rw [cancel] at a at65
  let u := regStep l.base 64 .x2 top s
  have saved (k : Nat) (hk : k < 13) : (savedReg k).get u = (savedReg k).get initial := by
    unfold u
    rw [regStep_get,if_neg (savedReg_ne_sp hk),kept k hk]
  have lr : G.x1.get u = some ra := (saved 0 (by decide)).trans link
  have b : Segment l u (go l.base 65 ra u) 1 [plain l.base 65] := by
    refine at65.scalar rfl (go l.base 65 ra) (fun _ _ => go_peers _ _) ?_
    intro v same stable code
    exact code.ret (start.code.boundary.profile _ (stable.stage _ _)) ((G.x1.same same).trans lr) even
  have frame := at65.frame.jump l.base 65 ra
  refine ⟨_,a.append b,frame,⟨read_put _ _ _,(go_get _ _).trans lr,?_,?_,frame.stable⟩,?_,rfl⟩
  · rw [go_get,regStep_get,if_pos rfl]
  · intro k hk
    rw [go_get]
    exact saved k hk
  · rw [go_get,regStep_get,if_neg (by decide : G.x10 ≠ G.x2),status]

theorem WriteGrant.unchanged {a b : Address} (grant : WriteGrant l initial a)
    (apart : ∀ x < 8, ∀ y < 8,
       l.p.physical (a + BitVec.ofNat 64 x) ≠ l.p.physical (b + BitVec.ofNat 64 y))
    (idx : Index) (value : Address) :
    wordAt l (storeStep l.base idx (l.p.physical a) value s) b = wordAt l s b := by
  apply ByteComparison.RISCV64.mapped_equal
  intro y hy
  apply VarintPut.RISCV64.patchWord_view_outside l.p (prepare l.base idx s)
    (l.p.physical a) value _
  intro x hx
  rw [← grant.contiguous x hx]
  exact apart x hx y hy

def exitTrace (base sp out : Address) : List Event :=
  ([writing base 49 out, plain base 50] ++ restoreTrace base sp 13) ++
    [plain base 64, plain base 65]

theorem publish {top ra out value : Address}
    (start : At l initial 49 s) (stack : Stack l initial (top - 176))
    (pointer : G.x2.get s = some (top - 176)) (link : G.x1.get initial = some ra)
    (even : Sail.BitVec.access ra 0 = 0#1) (saved : Saved l initial (top - 176) s 13)
    (arg : G.x21.get s = some out) (result : G.x10.get s = some value)
    (write : WriteGrant l initial out)
    (apart : ∀ k < 13, ∀ x < 8, ∀ y < 8, l.p.physical (out + BitVec.ofNat 64 x) ≠
      l.p.physical (slot (top - 176) k + BitVec.ofNat 64 y)) :
    ∃ t, Segment l s t 17 (exitTrace l.base (top - 176) out) ∧ Frame l.p l.writes initial t ∧ ABI l initial t top ra ∧
      G.x10.get t = some 0 ∧ wordAt l t out = value := by
  obtain ⟨a,at50⟩ := start.output arg result write (sequential_eq _ 49 50 rfl)
  obtain ⟨b,at51⟩ := at50.constant .x10 0 rfl (sequential_eq _ 50 51 rfl)
  let t := regStep l.base 50 .x10 0 (storeStep l.base 49 (l.p.physical out) value s)
  have ptr : G.x2.get t = some (top - 176) := by
    unfold t
    rw [regStep_get,if_neg (by decide : G.x2 ≠ G.x10),storeStep_get,pointer]
  have stays : Saved l initial (top - 176) t 13 := by
    intro k hk
    unfold t
    rw [wordAt_reg,write.unchanged (apart k hk),saved k hk]
  obtain ⟨u,c,at64,mem,ptr',status,restored⟩ := restore stack at51 ptr stays 13 (by decide)
  have ok : G.x10.get u = some 0 := by rw [status,regStep_get,if_pos rfl]; rfl
  obtain ⟨v,d,frame,abi,zero,mem'⟩ := finish at64 ptr' link even ok restored
  refine ⟨v,((a.append b).append c).append d,frame,abi,zero,?_⟩
  unfold wordAt
  rw [mem',mem]
  exact write.readback value 49 s

#print axioms publish

end Libp2p.PeerFind.RISCV64
