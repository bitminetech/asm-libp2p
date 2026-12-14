import Proofs.PromiseDropPeerRISCV64Start
import Proofs.PromiseDropPeerRISCV64Branch

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}


theorem iteration (e : Entry c p s) {a : Address} {k : Nat} (h : LoopAt c p s t a (k+1))
    (field : c.writable a) (value : mappedBytes (p.view t) a 8 = c.original a) (bound : k < 2^64) :
    ∃ u, ClosedRun c p (rowTrace c a (c.original a == c.key)) t u ∧
      LoopAt c p s u (a + 56) k ∧
      u.mem = (if c.original a = c.key then patchWord t (p.physical a) vacant else t).mem := by
  obtain ⟨t5,r5,st5,l5,pc5,m5,val5,k5⟩ :=
    loadAt5 e h.stable h.loaded h.pc field h.pointer value
  obtain ⟨t6,r6,st6,l6,pc6,m6,k6⟩ :=
    branch6 e st5 l5 pc5 _ val5 ((k5 .x15 (by decide) (by decide) (by decide)).trans h.key)
  have ptr6 := (k6 .x11 (by decide) (by decide)).trans
    ((k5 _ (by decide) (by decide) (by decide)).trans h.pointer)
  have vacant6 := (k6 .x13 (by decide) (by decide)).trans
    ((k5 _ (by decide) (by decide) (by decide)).trans h.vacantReg)
  have optional : ∃ t7, ClosedRun c p
      (if c.original a == c.key then [event c 7 (some (true,a,8))] else []) t6 t7 ∧
      Stable p s t7 ∧ Loaded c p t7 ∧ t7.regs.get? .PC = some (sitePC c.base 8) ∧
      t7.mem = (if c.original a = c.key then patchWord t (p.physical a) vacant else t).mem ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → t7.regs.get? r = t6.regs.get? r := by
    simp only [beq_iff_eq]
    by_cases hit : c.original a = c.key
    · rw [if_pos hit] at pc6
      rw [if_pos hit, if_pos hit]
      obtain ⟨v,r,st,l,pc,m,keep⟩ := storeAt7 e st6 l6 pc6 field ptr6 vacant6
      exact ⟨v,.next r (.done _),st,l,pc,m.trans
        (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ (m6.trans m5)),keep⟩
    · rw [if_neg hit] at pc6
      rw [if_neg hit, if_neg hit]
      exact ⟨t6,.done _,st6,l6,pc6,m6.trans m5,fun _ _ _ => rfl⟩
  obtain ⟨t7,r7,st7,l7,pc7,m7,k7⟩ := optional
  have ptr7 := (k7 .x11 (by decide) (by decide)).trans ptr6
  have count7 := (k7 .x10 (by decide) (by decide)).trans
    ((k6 _ (by decide) (by decide)).trans ((k5 _ (by decide) (by decide) (by decide)).trans h.count))
  obtain ⟨t8,r8,st8,l8,pc8,m8,ptr8,k8⟩ := arithAt8 e st7 l7 pc7 ptr7
  obtain ⟨t9,r9,st9,l9,pc9,m9,val9,k9⟩ :=
    arithAt9 e st8 l8 pc8 ((k8 .x10 (by decide) (by decide) (by decide)).trans count7)
  obtain ⟨u,r10,st10,l10,pc10,m10,k10⟩ := branch10 e st9 l9 pc9 k val9 bound
  have run : ClosedRun c p [event c 5 (some (false,a,8)),event c 6] t t6 :=
    .next r5 (.next r6 (.done _))
  refine ⟨u,(run.append r7).append (.next r8 (.next r9 (.next r10 (.done _)))),
    ⟨st10,l10,pc10,?_,?_,?_,(k10 .x10 (by decide) (by decide)).trans val9⟩,
    m10.trans (m9.trans (m8.trans m7))⟩
  · rw [k10 _ (by decide) (by decide),k9 _ (by decide) (by decide) (by decide),
      k8 _ (by decide) (by decide) (by decide),k7 _ (by decide) (by decide),
      k6 _ (by decide) (by decide),k5 _ (by decide) (by decide) (by decide),h.key]
  · rw [k10 _ (by decide) (by decide),k9 _ (by decide) (by decide) (by decide),ptr8]
  · rw [k10 _ (by decide) (by decide),k9 _ (by decide) (by decide) (by decide),
      k8 _ (by decide) (by decide) (by decide),k7 _ (by decide) (by decide),vacant6]

end Libp2p.PromiseDropPeer.RISCV64
