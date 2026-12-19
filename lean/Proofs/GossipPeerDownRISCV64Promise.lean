import Proofs.PromiseDropPeerRISCV64Equal
import Proofs.ScoreInvalidRISCV64Found
noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64.GossipDeparture

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}


open QEvent.RISCV64 (applyPeerWrites_regs)
open ScoreInvalid.RISCV64 (Initialized)

/-- The final promise load provides the volatile temporary needed by the score path. -/
theorem iteration (e : Entry c p s) {a : Address} {k : Nat} (h : LoopAt c p s t a (k+1))
    (field : c.writable a) (value : mappedBytes (p.view t) a 8 = c.original a) (bound : k < 2^64) :
    ∃ u, ClosedRun c p (rowTrace c a (c.original a == c.key)) t u ∧
      LoopAt c p s u (a + 56) k ∧
      u.mem = (if c.original a = c.key then patchWord t (p.physical a) vacant else t).mem ∧ ∃ w, u.regs.get? .x14 = some w := by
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
    m10.trans (m9.trans (m8.trans m7)),?_⟩
  · rw [k10 _ (by decide) (by decide),k9 _ (by decide) (by decide) (by decide),
      k8 _ (by decide) (by decide) (by decide),k7 _ (by decide) (by decide),
      k6 _ (by decide) (by decide),k5 _ (by decide) (by decide) (by decide),h.key]
  · rw [k10 _ (by decide) (by decide),k9 _ (by decide) (by decide) (by decide),ptr8]
  · rw [k10 _ (by decide) (by decide),k9 _ (by decide) (by decide) (by decide),
      k8 _ (by decide) (by decide) (by decide),k7 _ (by decide) (by decide),vacant6]

  · rw [k10 _ (by decide) (by decide),k9 _ (by decide) (by decide) (by decide),
      k8 _ (by decide) (by decide) (by decide),k7 _ (by decide) (by decide),
      k6 _ (by decide) (by decide),val5]
    exact ⟨_,rfl⟩

theorem leave (e : Entry c p s) {a : Address} (h : LoopAt c p s t a 0) :
    ∃ u, ClosedRun c p [event c 11] t u ∧ Stable p s u ∧ u.regs.get? .PC = some c.returnPC ∧
      u.regs.get? .x10 = some status ∧ u.mem = t.mem ∧ (∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r) := by
  let m := prepare c.base 11 t
  let j := put m .nextPC c.returnPC
  let u := put j .PC c.returnPC
  have sm : Stable p s m := h.stable.put .nextPC _ rfl
  have linkM := (sm.registers .x1 rfl).trans e.link
  have ret : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt 11).scalar).run (applyPeerWrites m writes) =
      .ok (.Retire_Success ()) (applyPeerWrites j writes) := by
    intro writes safe
    have profW := e.profile _ (sm.trans (Stable.peers m writes (fun w hw => (safe w hw).1)))
    unfold j
    rw [← peerPut]
    exact Decay.RISCV64.execute_return _ c.returnPC (sequential c.base 11)
      (by rw [applyPeerWrites_regs,linkM]) (by rw [applyPeerWrites_regs]; exact read_put _ _ _)
      e.returnEven profW.compressed profW.noLandingPads
  have last : ClosedStep c p t u (event c 11) :=
    e.closedRetire h.stable h.loaded 11 h.pc ret _ (read_put _ _ _)
  refine ⟨u,.next last (.done _),(sm.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,rfl,?_⟩
  · unfold u j
    rw [read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)]
    exact (prepareRead (by decide)).trans h.count
  · intro r pc next
    unfold u j
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next,prepareRead next]

theorem scan (e : Entry c p s) {cursor : Address} {n : Nat}
    (loopAt : LoopAt c p s t cursor n) (rows : Rows c cursor n) (apart : RowsApart cursor n)
    (same : RowsSame c p t cursor n) (small : n < 2^64)
    (last : n = 0 → ∃ w, t.regs.get? .x14 = some w) (init : Initialized s) :
    ∃ u, ClosedRun c p (scanTrace c cursor n) t u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.returnPC ∧ u.regs.get? .x10 = some status ∧
      u.mem = (sweep c p cursor n t).mem ∧ Initialized u := by
  induction n generalizing cursor t with
  | zero =>
    obtain ⟨u,run,st,pc,val,mem,keep⟩ := leave e loopAt
    refine ⟨u,run,st,pc,val,mem,?_⟩
    intro i
    let r := (BehaviourPenalty.RISCV64.physicalReg i.toNat).1
    change ∃ w, u.regs.get? r = some w
    by_cases held : volatile r = false
    · rw [st.registers _ held]
      exact init i
    have options : ∀ j : BitVec 5, let k := (BehaviourPenalty.RISCV64.physicalReg j.toNat).1
      volatile k ≠ false → k = .x10 ∨ k = .x11 ∨ k = .x13 ∨ k = .x14 ∨ k = .x15 := by decide
    rcases options i held with h|h|h|h|h
    · rw [show r = .x10 from h,val];exact ⟨_,rfl⟩
    · rw [show r = .x11 from h,keep _ (by decide) (by decide),loopAt.pointer];exact ⟨_,rfl⟩
    · rw [show r = .x13 from h,keep _ (by decide) (by decide),loopAt.vacantReg];exact ⟨_,rfl⟩
    · rw [show r = .x14 from h,keep _ (by decide) (by decide)];exact last rfl
    · rw [show r = .x15 from h,keep _ (by decide) (by decide),loopAt.key];exact ⟨_,rfl⟩
  | succ n ih =>
    have value := same 0 (Nat.zero_lt_succ _)
    rw [record_zero] at value
    obtain ⟨mid,step,nextAt,mem,loaded⟩ := iteration e loopAt rows.head value (by omega)
    have next : RowsSame c p mid (cursor + 56) n := by
      have view : p.view mid = p.view
          (if c.original cursor = c.key then patchWord t (p.physical cursor) vacant else t) := by
        simp only [Placement.view,mem]
      unfold RowsSame
      rw [view]
      exact same.tail e rows apart
    obtain ⟨u,rest,stable,pc,val,finalMem,regs⟩ := ih nextAt rows.tail apart.tail next (by omega) (fun _ => loaded)
    exact ⟨u,step.append rest,stable,pc,val,finalMem.trans (sweep_mem c p (cursor + 56) n mem),regs⟩

theorem execution (e : Entry c p s) (init : Initialized s) :
    ∃ u, ClosedRun c p (fullTrace c) s u ∧ Matches c p s u ∧ Restored c p s u ∧ Initialized u := by
  obtain ⟨t,start,atTable,initial⟩ := enter e
  have same : RowsSame c p s c.table capacity := fun i hi => e.original _ (allRows c i hi)
  have sameT : RowsSame c p t c.table capacity := by
    have view : p.view t = p.view s := by simp only [Placement.view,initial]
    unfold RowsSame
    rw [view]
    exact same
  obtain ⟨u,run,st,pc,val,mem,regs⟩ :=
    scan e atTable (allRows c) (capacitySeparation _) sameT (by decide) (by simp [capacity]) init
  have finalMem := mem.trans (sweep_mem c p c.table capacity initial)
  refine ⟨u,start.append run,⟨val,finalMem,?_⟩,⟨pc,(st.registers .x2 rfl).trans e.stackReg,
    (st.registers .x1 rfl).trans e.link,st⟩,regs⟩
  rintro a ⟨i,hi,rfl⟩
  have view : p.view u = p.view (sweep c p c.table capacity s) := by
    simp only [Placement.view,finalMem]
  rw [view]
  exact sweep_correct e (allRows c) (capacitySeparation _) same i hi

end Libp2p.PromiseDropPeer.RISCV64.GossipDeparture
