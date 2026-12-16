import Proofs.GSSendExtRISCV64Equal
import Proofs.GSSendSubRISCV64Equal
import Proofs.GossipOutReadyRISCV64Start
noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte subrange)

theorem subEq (d : GSSendSub.RISCV64.Call) (p : Mapping) (eq : s.mem = t.mem) :
    (GSSendSub.RISCV64.result d p s).mem = (GSSendSub.RISCV64.result d p t).mem := by
  have pre : (GSSendSub.RISCV64.saved d p s).mem = (GSSendSub.RISCV64.saved d p t).mem := by
    unfold GSSendSub.RISCV64.saved GSSendSub.prepare GSSendSub.RISCV64.spills
    repeat apply GSSendSub.RISCV64.storeEq
    exact eq
  have reserve := GSSendSub.RISCV64.rpcEq p d.reserve pre
  unfold GSSendSub.RISCV64.result GSSendSub.reference
  split
  · exact reserve
  apply GSSendSub.RISCV64.pushEq
  unfold GSSendSub.fill
  apply GSSendSub.RISCV64.storeEq
  exact GSSendSub.RISCV64.emitEq _ _ _ reserve


theorem extEq (d : GSSendExt.RISCV64.Call) (p : Mapping) (eq : s.mem = t.mem) :
    (GSSendExt.RISCV64.result d p s).mem = (GSSendExt.RISCV64.result d p t).mem := by
  have spills : (GSSendExt.RISCV64.spills d p s).mem = (GSSendExt.RISCV64.spills d p t).mem := by
    unfold GSSendExt.RISCV64.spills
    repeat apply GSSendExt.RISCV64.storeEq
    exact eq
  have pre : (GSSendExt.RISCV64.saved d p s).mem = (GSSendExt.RISCV64.saved d p t).mem := by
    unfold GSSendExt.RISCV64.saved GSSendExt.prepare GSSendExt.RISCV64.spills
    repeat apply GSSendExt.RISCV64.storeEq
    exact eq
  have reserve := GSSendSub.RISCV64.rpcEq p d.reserve pre
  unfold GSSendExt.RISCV64.result GSSendExt.reference
  split
  · exact spills
  split
  · exact reserve
  apply GSSendSub.RISCV64.pushEq
  unfold GSSendExt.fill
  apply GSSendExt.RISCV64.storeEq
  exact GSSendSub.RISCV64.emitEq _ _ _ reserve


structure CheckArgs (c : Call) (p : Mapping) (s u m : Machine) : Prop where
  stable : Stable p s u
  pc : u.regs.get? .PC = some (c.base+31568)
  link : u.regs.get? .x1 = some (c.base+60)
  sp : u.regs.get? .x2 = some c.frame
  state : u.regs.get? .x10 = some c.state
  input : u.regs.get? .x11 = some c.input
  mem : u.mem = m.mem

theorem offer (e : Boundary c p s) {m : Machine} (h : Ready c p s t 13 m) (state : t.regs.get? .x10 = some c.state) :
    ∃ u, Segment c.base c.caller t (extensionTrace c) u ∧ CheckArgs c p s u m := by
  obtain ⟨l13,sp,mem⟩ := h
  let m13 := t
  have src13 : m13.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m13,advance_other,advance_known,store_other,sp,state,enterCheck_other]
  let m14 := advanceRegister c.base 13 m13 .x11 (c.input)
  have ex13 := Observed.RISCV64.execute_addi (prepared c.base 13 m13)
    (put (prepared c.base 13 m13) .x11 (c.input)) (.Regidx 2) (.Regidx 11) (48) (c.frame)
    (read_x2 _ _ ((prepare_read (by decide)).trans src13)) rfl
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x11 (c.input) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl

  obtain ⟨h14,stable⟩ := transferCheck e l14
  have r14 : Recorded c (event c.base 14) m14 (enterCheck c.base m14) := h14.recorded rfl
  refine ⟨_,r13 (r14 (.done _)),stable,read_put _ _ _,?_,?_,?_,?_,mem⟩
  · rw [enterCheck,read_put_other _ _ _ _ (by decide),read_put,linkCheck]
  all_goals simp (disch := decide) only [m14,m13,advance_other,advance_known,store_other,sp,state,enterCheck_other]

theorem extendPeer (e : Boundary c p s)
    (h : Ready c p s t (if advertise c.q = 0 then 15 else 13) (marked c p s))
    (state : t.regs.get? .x10 = some c.state) :
    ∃ u, Begin c p t u ∧ Ready c p s u 15 (started c p s) ∧ Saved c p s (started c p s) ∧
      (advertise c.q ≠ 0 → GSSendExt.RISCV64.Safe c.ext) := by
  have st := savedMark e
  by_cases skip : advertise c.q = 0
  · simp only [started,Begin,if_pos skip] at h ⊢
    exact ⟨t,rfl,h,st,fun nz => False.elim (nz skip)⟩
  simp only [if_neg skip] at h
  obtain ⟨i,seg,args⟩ := offer e h state
  have entry := e.extension skip i args.stable args.pc args.link args.sp args.state args.input args.mem
  obtain ⟨u,run,hu,pc,sp,_,_,out,foot⟩ := GSSendExt.RISCV64.verified entry
  have stable : Stable p s u :=
    args.stable.trans ⟨hu.registers,hu.tags,hu.effects,hu.cycles,hu.choices,hu.ordinary⟩
  let n := started c p s
  have eq : u.mem = n.mem := by
    simp only [n,started,if_neg skip]
    exact out.trans (extEq c.ext p args.mem)
  have d : Delta p c.ext.full (marked c p s) n := by
    intro k hk
    rw [← eq,foot k hk,args.mem]
  have inc : ∀ z, c.ext.full z → c.owned z := fun _ h => .inr (.inr (.inl ⟨skip,h⟩))
  have delta := st.delta.chain d inc
  have live : Live c p s u 15 :=
    ⟨stable,keepImage e (delta.same eq) (fun _ h => h),pc⟩
  have keep (i : Nat) (hi : i+8 ≤ 48) : loadWord p n (c.frame+word i) =
      loadWord p (marked c p s) (c.frame+word i) :=
    Delta.read e d inc (fun _ hy => .inl (framePart (i:=i) e (by omega) hy))
      (fun _ hy h => e.reserved _ (subrange i hi hy) (.inr (.inl ⟨skip,h⟩)))
  have link := keep 0 (by decide)
  simp [word] at link
  simp only [Begin,if_neg skip]
  exact ⟨u,⟨i,seg,run⟩,⟨live,sp,eq⟩,⟨delta,link.trans st.link,(keep 8 (by decide)).trans st.state,
    (keep 16 (by decide)).trans st.request⟩,fun _ => GSSendExt.RISCV64.safe entry run⟩

structure SendArgs (c : Call) (p : Mapping) (s u m : Machine) : Prop where
  stable : Stable p s u
  pc : u.regs.get? .PC = some (c.base-2752)
  link : u.regs.get? .x1 = some (c.base+172)
  sp : u.regs.get? .x2 = some c.frame
  state : u.regs.get? .x10 = some c.state
  input : u.regs.get? .x11 = some c.input
  mem : u.mem = m.mem

theorem deliver (e : Boundary c p s) {m : Machine} (h : Ready c p s t 40 m) (st : Saved c p s m) :
    ∃ u, Segment c.base c.caller t (dispatch c) u ∧ SendArgs c p s u m := by
  obtain ⟨l40,sp,mem⟩ := h
  let m40 := t
  have ptr40 : m40.regs.get? .x2 = some c.frame := by
    exact sp
  have ok40 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (ok8 c)⟩
  have read40 : loadWord p m40 (c.frame+8) = c.state := by
    rw [sameRead p mem]; exact st.state
  let m41 := advanceRegister c.base 40 m40 .x10 (c.state)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok40 (alignRead e ok40) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr40))
    read40 put10 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.frame+8,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr40]; rfl
  have src41 : m41.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m41,m40,advance_other,advance_known,store_other,sp,enterSend_other]
  let m42 := advanceRegister c.base 41 m41 .x11 (c.input)
  have ex41 := Observed.RISCV64.execute_addi (prepared c.base 41 m41)
    (put (prepared c.base 41 m41) .x11 (c.input)) (.Regidx 2) (.Regidx 11) (48) (c.frame)
    (read_x2 _ _ ((prepare_read (by decide)).trans src41)) rfl
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x11 (c.input) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl

  obtain ⟨h42,stable⟩ := transferSend e l42
  have r42 : Recorded c (event c.base 42) m42 (enterSend c.base m42) := h42.recorded rfl
  refine ⟨_,r40 (r41 (r42 (.done _))),stable,read_put _ _ _,?_,?_,?_,?_,mem⟩
  · rw [enterSend,read_put_other _ _ _ _ (by decide),read_put,linkSend]
  all_goals simp (disch := decide) only [m42,m40,m41,advance_other,advance_known,store_other,sp,enterSend_other]

theorem resumeRow (e : Boundary c p s) {m : Machine} {a : Word} {xs : List Entry} {x : Entry}
    (saved : Saved c p s m) (member : x ∈ c.q.rows) (nz : decision x ≠ 0)
    (args : SendArgs c p s t (checked c p a x xs m))
    (entry : GSSendSub.RISCV64.Boundary (c.inner x) p t) :
    let n := after c p a x xs m
    ∃ u, GSSendSub.RISCV64.Run (c.inner x) p t u ∧ Ready c p s u 43 n ∧ Saved c p s n ∧
      loadWord p n (c.frame+24) = a+456 ∧ loadWord p n (c.frame+32) = word xs.length ∧
      GSSendSub.RISCV64.Safe (c.inner x) := by
  obtain ⟨u,run,hu,pc,sp,_,_,out,foot⟩ := GSSendSub.RISCV64.verified entry
  have stable : Stable p s u :=
    args.stable.trans ⟨hu.registers,hu.tags,hu.effects,hu.cycles,hu.choices,hu.ordinary⟩
  let n := after c p a x xs m
  have eq : u.mem = n.mem := by
    simp only [n,after,if_neg nz]
    exact out.trans (subEq (c.inner x) p args.mem)
  obtain ⟨st,pos,len⟩ := savedRow e saved a x xs
  have d : Delta p (c.inner x).full (checked c p a x xs m) n := by
    intro k hk
    rw [← eq,foot k hk,args.mem]
  have inc : ∀ z, (c.inner x).full z → c.owned z := fun _ h => .inr (.inr (.inr ⟨x,member,h⟩))
  have delta := st.delta.chain d inc
  have live : Live c p s u 43 :=
    ⟨stable,keepImage e (delta.same eq) (fun _ h => h),pc⟩
  have keep (i : Nat) (hi : i+8 ≤ 48) : loadWord p n (c.frame+word i) =
      loadWord p (checked c p a x xs m) (c.frame+word i) :=
    Delta.read e d inc (fun _ hy => .inl (framePart (i:=i) e (by omega) hy))
      (fun _ hy h => e.reserved _ (subrange i hi hy) (.inr (.inr ⟨x,member,h⟩)))
  have link := keep 0 (by decide)
  simp [word] at link
  exact ⟨u,run,⟨live,sp,eq⟩,⟨delta,link.trans st.link,(keep 8 (by decide)).trans st.state,
    (keep 16 (by decide)).trans st.request⟩,(keep 24 (by decide)).trans pos,
    (keep 32 (by decide)).trans len,GSSendSub.RISCV64.safe entry run⟩

end Libp2p.GossipOutReady.RISCV64
