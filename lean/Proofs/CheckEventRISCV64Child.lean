import Proofs.CheckEventRISCV64Jump

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {x : Machine}


theorem extendStable (h : Stable p s t) (g : CheckAddr.RISCV64.Stable p t u) : Stable p s u := by
  obtain ⟨k,d⟩ := g
  refine ⟨?_, k.tags.trans h.tags,k.effects.trans h.effects,k.cycles.trans h.cycles,
    k.choices.trans h.choices,h.ordinary.trans d,?_⟩
  · intro r hr hf hm
    have ok : CheckAddr.RISCV64.volatile r = false := by
      cases r <;> first | rfl | contradiction
    exact (k.registers r ok).trans (h.registers r hr hf hm)
  · rw [k.registers .fcsr rfl,k.registers .mstatus rfl]
    exact h.control

theorem childAccess (safe : 56 ≤ c.a.q.extent.toNat) (a : Address) (n : Nat)
    (h : CheckAddr.RISCV64.Readable c.child a n) : c.access a n := by
  rcases h with ⟨rfl,h|h⟩ <;> subst a
  · exact .inl ⟨rfl,.inr (childRead safe).1⟩
  · change c.access (c.a.input+24+8) 8
    rw [BitVec.add_assoc]
    exact .inl ⟨rfl,.inr (childRead safe).2⟩

theorem mappedChild (e : Boundary c p s) (h : Same c p s t) :
    CheckAddr.RISCV64.ImageMapped (p.view t) c.addr := by
  intro j hj
  have size : j < 24 := Nat.lt_of_lt_of_le hj (by decide +kernel)
  have cv : covers c.addr 24 (c.addr+word j) := ⟨j,size,rfl⟩
  rw [← e.childImage j hj]
  unfold Placement.view
  simp only [e.flat,h _ (e.childText _ cv) (fun x => e.childApart _ x cv)]

theorem childEntry (e : Boundary c p s) (resume : p.executable c.resume) (h : Sent c p s x t)
    (safe : 56 ≤ c.a.q.extent.toNat) : CheckAddr.RISCV64.Entry c.child p t := by
  obtain ⟨span,aligned⟩ := childSpan e.geometry safe

  have alignedStack : c.frame.toNat % 16 = 0 := by
    rw [Call.frame,BitVec.sub_eq_add_neg,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),
      Nat.add_mod,e.stackAligned];rfl
  refine ⟨?_,mappedChild e h.same,resume,?_,h.ptr,⟨_,h.sp,alignedStack⟩,h.link⟩
  · refine ⟨?_,span,?_,e.childEven,e.resumeEven,?_,aligned,?_,?_,?_,?_,?_⟩
    · change (c.base+1152).toNat + 24 ≤ 2^64
      have := e.upper
      simp [BitVec.toNat_add]
      omega
    · intro j hj
      exact e.childReadable _ (.inl (childByte safe j hj))
    · intro site listed
      have bound : site.offset < 22 := (show ∀ k ∈ CheckAddr.RISCV64.sites, k.offset < 22 by decide +kernel) _ listed
      change c.base + 1152 + word site.offset ≠ c.base + 1136
      rw [BitVec.add_assoc]
      intro eq
      have q := congrArg BitVec.toNat ((BitVec.add_right_inj c.base).mp eq)
      simp [word,BitVec.toNat_add] at q
      omega
    · intro u hu
      have k := e.profile u (extendStable h.stable hu)
      exact ⟨k.1,k.2.1⟩
    · exact fun u hu => e.childFetch _ (extendStable h.stable hu)
    · exact fun u hu a n ha => e.read _ (extendStable h.stable hu) _ _ (childAccess safe a n ha)
    · exact fun u hu a n ha => e.readUnmasked _ (extendStable h.stable hu) _ _ (childAccess safe a n ha)
    · exact fun u hu => e.dataProfile _ (extendStable h.stable hu)
  · change t.regs.get? .PC = some (c.addr+0#64)
    rw [BitVec.add_zero,h.pc]

theorem childStatus (e : Boundary c p s) (h : Sent c p s x t)
    (safe : 56 ≤ c.a.q.extent.toNat) (seen : Seen c.a.q .address) :
    c.child.result p t = CheckAddr.status (c.a.q.event 24) (c.a.q.event 32) := by
  have inputs := preserve e h.same

  change CheckAddr.status (loadWord p t (c.a.input+24)) (loadWord p t (c.a.input+24+8)) = _
  rw [BitVec.add_assoc,inputs.family seen safe,show (24:Word)+8 = 32 from rfl,inputs.port seen safe]

end Libp2p.CheckEvent.RISCV64
