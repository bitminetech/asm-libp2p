import Proofs.GSAnnounceRISCV64Probe
import Proofs.GSSendSubRISCV64Equal
import Proofs.GSAnnounceRISCV64Called
noncomputable section
namespace Libp2p.GSAnnounce.RISCV64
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


theorem probeRun (e : Boundary c p s) {m : Machine} {a : Word} {xs : List Entry} {x : Entry}
    (saved : Saved c p s m) (args : Arguments c p s t m a x xs)
    (entry : GsReady.RISCV64.Entry p t (c.base-6880) (c.state+a) c.input (c.base+96))
    (tag : GsReady.RISCV64.peerState p t (c.state+a) = x.push.tag.extractLsb' 32 32)
    (flags : GsReady.RISCV64.peerFlags p t (c.state+a) = x.push.flags)
    (out : GsReady.RISCV64.peerStream p t (c.state+a) = x.push.outbound) :
    ∃ u, GsReady.RISCV64.Run p t u (c.base-6880) (c.state+a) c.input (c.base+96) ∧
      GsReady.RISCV64.publicTrace (c.base-6880) (c.state+a) c.input
        (GsReady.RISCV64.accessClass p t (c.state+a)) = probeTrace c a x ∧
      Ready c p s u 24 (checked c p a x xs m) := by
  obtain ⟨u,run,⟨kept,ordinary⟩,_,output⟩ := GsReady.RISCV64.refinement entry
  have stable : Stable p s u := args.stable.trans ⟨fun r hr => kept.registers r (by
    cases r <;> first | rfl | contradiction),kept.tags,kept.effects,kept.cycles,kept.choices,ordinary⟩
  have eq : u.mem = (checked c p a x xs m).mem := by
    unfold GsReady.RISCV64.referenceMemory GsReady.RISCV64.resultWord GsReady.RISCV64.result at output
    rw [tag,flags,out] at output
    exact output.trans (storeEq args.mem c.input (decision x) p)
  have d := (savedRow e saved a x xs).1.delta.same eq
  refine ⟨u,run.serial,?_,⟨stable,keepImage e d (fun _ h => h),
      GsReady.RISCV64.AnnounceCall.return_pc run.serial⟩,
    (kept.registers .x2 rfl).trans args.sp,eq⟩
  rw [GsReady.RISCV64.accessClass,tag,flags]
  rfl

theorem chooseSend (e : Boundary c p s) {m : Machine} {a : Word} {xs : List Entry} {x : Entry}
    (h : Ready c p s t 24 (checked c p a x xs m)) :
    ∃ u, Segment c.base c.caller t (testTrace c) u ∧
      Ready c p s u (if decision x = 0 then 29 else 26) (checked c p a x xs m) := by
  obtain ⟨l24,sp,mem⟩ := h
  let m24 := t
  have ptr24 : m24.regs.get? .x2 = some c.frame := by
    exact sp
  have ok24 : c.readable (c.frame+48) 8  := ⟨rfl,.inl (ok48 c)⟩
  have read24 : loadWord p m24 (c.frame+48) = decision x := by
    rw [sameRead p mem]
    exact latest e (preparedRow c p a x xs m) (ok48 c) (decision x)
  let m25 := advanceRegister c.base 24 m24 .x13 (decision x)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.frame) (a:=c.frame+48) (word:=decision x) e
    (.Regidx 2) (.Regidx 13) 48 .x13 id rfl ok24 (alignRead e ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr24))
    read24 put13 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+48,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr24]; rfl
  have val : m25.regs.get? .x13 = some (decision x) := advance_known _ _ _ _ _ (by decide)
  let u := go c.base 25 29 m25 (decision x = 0)
  obtain ⟨edge,l⟩ := l25.choose (j:=29) (k:=26) e rfl (decision x = 0) (branch25 e l25 val)
  have r25 : Recorded c (event c.base 25) m25 u := edge.recorded rfl
  refine ⟨u,r24 (r25 (.done _)),l,?_,(go_mem _ _ _ _ _).trans mem⟩
  simp (disch := decide) only [u,m25,m24,go_other,advance_other,sp]

structure SendArgs (c : Call) (p : Mapping) (s u m : Machine) : Prop where
  stable : Stable p s u
  pc : u.regs.get? .PC = some (c.base-3072)
  link : u.regs.get? .x1 = some (c.base+116)
  sp : u.regs.get? .x2 = some c.frame
  state : u.regs.get? .x10 = some c.state
  input : u.regs.get? .x11 = some c.input
  mem : u.mem = m.mem

theorem deliver (e : Boundary c p s) {m : Machine} (h : Ready c p s t 26 m) (st : Saved c p s m) :
    ∃ u, Segment c.base c.caller t (dispatch c) u ∧ SendArgs c p s u m := by
  obtain ⟨l26,sp,mem⟩ := h
  let m26 := t
  have ptr26 : m26.regs.get? .x2 = some c.frame := by
    exact sp
  have ok26 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (ok8 c)⟩
  have read26 : loadWord p m26 (c.frame+8) = c.state := by
    rw [sameRead p mem]; exact st.state
  let m27 := advanceRegister c.base 26 m26 .x10 (c.state)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok26 (alignRead e ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr26))
    read26 put10 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+8,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr26]; rfl
  have src27 : m27.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m27,m26,advance_other,advance_known,store_other,sp,enterSend_other]
  let m28 := advanceRegister c.base 27 m27 .x11 (c.input)
  have ex27 := Observed.RISCV64.execute_addi (prepared c.base 27 m27)
    (put (prepared c.base 27 m27) .x11 (c.input)) (.Regidx 2) (.Regidx 11) (48) (c.frame)
    (read_x2 _ _ ((prepare_read (by decide)).trans src27)) rfl
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x11 (c.input) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl

  obtain ⟨h28,stable⟩ := transferSend e l28
  have r28 : Recorded c (event c.base 28) m28 (enterSend c.base m28) := h28.recorded rfl
  refine ⟨_,r26 (r27 (r28 (.done _))),stable,read_put _ _ _,?_,?_,?_,?_,mem⟩
  · rw [enterSend,read_put_other _ _ _ _ (by decide),read_put,linkSend]
  all_goals simp (disch := decide) only [m28,m26,m27,advance_other,advance_known,store_other,sp,enterSend_other]

theorem resumeRow (e : Boundary c p s) {m : Machine} {a : Word} {xs : List Entry} {x : Entry}
    (saved : Saved c p s m) (member : x ∈ c.q.rows) (nz : decision x ≠ 0)
    (args : SendArgs c p s t (checked c p a x xs m))
    (entry : GSSendSub.RISCV64.Boundary (c.inner x) p t) :
    let n := after c p a x xs m
    ∃ u, GSSendSub.RISCV64.Run (c.inner x) p t u ∧ Ready c p s u 29 n ∧ Saved c p s n ∧
      loadWord p n (c.frame+24) = a+184 ∧ loadWord p n (c.frame+32) = word xs.length ∧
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
  have inc : ∀ z, (c.inner x).full z → c.owned z := fun _ h => .inr ⟨x,member,h⟩
  have delta := st.delta.chain d inc
  have live : Live c p s u 29 :=
    ⟨stable,keepImage e (delta.same eq) (fun _ h => h),pc⟩
  have keep (i : Nat) (hi : i+8 ≤ 48) : loadWord p n (c.frame+word i) =
      loadWord p (checked c p a x xs m) (c.frame+word i) :=
    Delta.read e d inc (fun _ hy => .inl (framePart (i:=i) e (by omega) hy))
      (fun _ hy h => e.reserved _ (subrange i hi hy) ⟨x,member,h⟩)
  have link := keep 0 (by decide)
  simp [word] at link
  exact ⟨u,run,⟨live,sp,eq⟩,⟨delta,link.trans st.link,(keep 8 (by decide)).trans st.state,
    (keep 16 (by decide)).trans st.request⟩,(keep 24 (by decide)).trans pos,
    (keep 32 (by decide)).trans len,GSSendSub.RISCV64.safe entry run⟩

end Libp2p.GSAnnounce.RISCV64
