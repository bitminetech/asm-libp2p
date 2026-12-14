import Proofs.KeepOutboundARM64Body

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}

theorem beginLoop (e : Entry c s) :
    ∃ t, Steps c (saveEvents c.base c.stack ++ initEvents c.base c.limits) s t ∧ Inv c s ⟨.count,c.input.peers,0,0,0⟩ t := by
  have align : (s.writeReg64 .sp (stackBase s)).spAligned = true := by
    apply (MplexHeader.ARM64.sp_alignment _).mpr
    change (stackBase s).toNat % 16 = 0
    rw [e.stack]
    exact e.frameAligned
  have grants : ∀ n ≤ 12, ∀ i < 12,
      (spilled s n).canWrite (stackBase s + BitVec.ofNat 64 (8*i)) 8 = true := by
    intro n hn i hi
    rw [e.stack]
    exact (spillFrame e hn).1.writable _ _ (e.stackWrite i (by omega))
  obtain ⟨u,run,pc,live,mem,sp,_,pres⟩ :=
    saveFrame (fun _ h => (spillFrame e h).1.image) e.running e.pc e.stackAligned align grants
  have fr : Frame c s u.mem := mem.symm ▸ (spillFrame e (Nat.le_refl 12)).1
  have held : u.readReg64 .x1 = c.limits :=
    (pres .x1 (by decide) (by decide)).trans e.limits
  have g (i : Nat) (hi : i < 3) := fr.readable _ _ (e.limitsRead i hi)
  have g0 : u.mem.canRead (u.readReg64 .x1) 8 = true := by simpa [held] using g 0 (by decide)
  have g1 : u.mem.canRead (u.readReg64 .x1 + 8) 8 = true := by rw [held]; exact g 1 (by decide)
  have g2 : u.mem.canRead (u.readReg64 .x1 + 16) 8 = true := by rw [held]; exact g 2 (by decide)
  obtain ⟨t,r,pc',live',mem',sp',ptr,kept,size,total,i,quota,node,platform⟩ :=
    runInitialization fr.image (live.trans e.running) pc g0 g1 g2
  have val0 : (keptWord u).toNat = c.input.kept := by
    rw [keptWord,held,← e.held]
    exact congrArg BitVec.toNat (by simpa using fr.limit e (k:=0) (by decide))
  have val1 : (countWord u).toNat = c.input.peers.length := by
    rw [countWord,held,← e.size]
    exact congrArg BitVec.toNat (fr.limit e (k:=1) (by decide))
  have val2 : (quotaWord u).toNat = c.input.quota := by
    rw [quotaWord,held,← e.quota]
    exact congrArg BitVec.toNat (fr.limit e (k:=2) (by decide))
  have d : Data c s c.input.peers t.mem := by
    rw [mem',mem]
    exact ⟨(spillFrame e (Nat.le_refl 12)).1,spillSaved e,(spillFrame e (Nat.le_refl 12)).2,.refl _⟩
  rw [e.stack] at run
  rw [held] at r
  have beginRun : Steps c (saveEvents c.base c.stack ++ initEvents c.base c.limits) s t := by
    refine ⟨run.retire.append r.retire,?_⟩
    intro ev member
    simp only [saveEvents,initEvents,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try exact .none
    · simp only; rw [← BitVec.add_zero c.stack]
      exact .stack (off:=0) (by decide)
    · exact .stack (off:=16) (by decide)
    · exact .stack (off:=32) (by decide)
    · exact .stack (off:=48) (by decide)
    · exact .stack (off:=64) (by decide)
    · exact .stack (off:=80) (by decide)
    · exact .limits (off:=0) (by decide)
    · exact .limits (off:=16) (by decide)
  refine ⟨t,beginRun,⟨⟨d,live',sp'.trans (sp.trans e.stack),
    platform.trans (pres _ (by decide) (by decide))⟩,
    ptr.trans ((pres .x0 (by decide) (by decide)).trans e.array),?_,
    (congrArg BitVec.toNat size).trans val1,congrArg BitVec.toNat total,
    congrArg BitVec.toNat i,fun h => (h rfl).elim,(congrArg BitVec.toNat quota).trans val2,
    node.trans ((pres (.gpr 2) (by decide) (by decide)).trans e.node)⟩,pc'⟩
  rw [kept,val0,val1]
  rfl

end Libp2p.KeepOutbound.ARM64
