import Proofs.PeerDownApart
import Proofs.PeerDownRISCV64Unlink
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem cleanOwned (b : Word) (h : c.a.cleaned b) : c.owned b :=
  .inr (Args.cleanChange _ h)

theorem cleanSlots (e : Boundary c p s) (h : Delta p c.a.cleaned t u)
    (slots : Slots c p t) : Slots c p u := by
  have keep (x : Word) (w : c.localWord x) : loadWord p u x = loadWord p t x := by
    apply Delta.read e h cleanOwned (canRead (.inl w))
    rintro _ ⟨j,hj,rfl⟩
    exact fun h => (e.independent _ (.inl (e.inFrame _ w j hj))).1 (Args.cleanState e.geometry _ h)
  exact ⟨(keep (c.frame+88) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))).trans slots.link,
    (keep (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).trans slots.state,
    (keep (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).trans slots.request,
    (keep (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))).trans slots.actions,
    (keep (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))).trans slots.peer⟩


theorem unlinkFrame (e : Boundary c p s)
    (mem : u.mem = (storeWord p (storeWord p (storeWord p t (c.a.peer+8) (BitVec.allOnes 64)) (c.a.peer+80) (BitVec.allOnes 64)) (c.a.peer+88) (BitVec.allOnes 64)).mem) :
    Delta p c.a.unlinked t u := by
  have d0 := Delta.refl p c.a.unlinked t
  have d1 := Delta.word e d0 (a:=c.a.peer+8) (.inr (.inl (.inr (.inl rfl))))
    (fun i hi => Or.inl ⟨i,hi,rfl⟩) (BitVec.allOnes 64)
  have d2 := Delta.word e d1 (a:=c.a.peer+80) (.inr (.inl (.inr (.inr (.inl rfl)))))
    (fun i hi => (fun h => Or.inr (Or.inl h)) ⟨i,hi,rfl⟩) (BitVec.allOnes 64)
  have d3 := Delta.word e d2 (a:=c.a.peer+88) (.inr (.inl (.inr (.inr (.inr (.inl rfl))))))
    (fun i hi => (fun h => Or.inr (Or.inr h)) ⟨i,hi,rfl⟩) (BitVec.allOnes 64)
  exact d3.same mem

theorem keepOriginal (e : Boundary c p s) (h : Delta p c.a.unlinked t u)
    (old : Original c.a (loadWord p t)) : Original c.a (loadWord p u) := by
  apply old.unlink e.geometry
  intro x hx away
  exact Delta.read e h (fun b hb => cleanOwned b (Args.unlinkedClean b hb)) ⟨rfl,.inr hx⟩ away

end Libp2p.PeerDown.RISCV64
