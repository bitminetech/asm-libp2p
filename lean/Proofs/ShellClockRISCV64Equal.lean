import Proofs.ShellClockRISCV64Go0
import Proofs.ShellClockRISCV64Go1
import Proofs.ShellClockRISCV64Go2
import Requirements.ShellClockRISCV64Equal
import Proofs.ShellClockRISCV64Memory
namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v : Machine} {base state stop : Address} {q : Samples}
theorem segment {base stop : Address} {safe : Address → Prop} {s t : Machine} {es : List Observation}
    (h : ClosedExecution base stop safe s es t) : Segment base stop safe s es t :=
  ⟨h,h.schedule⟩

theorem assemble (post : Post) (claim : ∀ p s state stop q t n,
    Stable p s t → t.regs.get? .PC = some stop → Out p state q t → Frame p state s t →
    n ≤ 32 → post p s state stop q t n) : Results post := by
  intro p s base state stop q b
  dsimp only
  obtain ⟨u0,g0,l0,args0,ptr0,mem0⟩ := go0 b
  have path0 : ClosedExecution base stop (PeerSafe p base state stop) s (go0Trace base) u0 :=
    g0 _ _ (.done _ (.inr (.inl l0.pc)))
  refine ⟨u0,segment path0,ready b l0 args0 (by decide),?_⟩
  intro v0 r0
  have live0 := resume (j:=5) b l0 rfl r0
  have fr0 := r0.change.frame (s:=s) (startFrame mem0) (by decide)
  obtain ⟨rc0,val0⟩ : v0.regs.get? .x10 = some q.first ∧ (q.first = 0 →
      mappedBytes (p.view v0) (state+8) 8 = q.sec ∧ mappedBytes (p.view v0) (state+16) 8 = q.nano) :=
    r0.result
  have step0 := branch5 b live0 rc0
  by_cases ok0 : q.first = 0
  case neg =>
    rw [if_neg ok0]
    rw [if_pos (show q.first ≠ 0#64 from ok0)] at step0
    obtain ⟨t,last,st,pc,rc,mem⟩ := finish b 32 33 live0.jumped 8 rfl rfl rfl (by decide) (by decide)
    refine ⟨t,segment (step0 _ _ last),claim _ _ _ _ _ _ _ st pc ?_ (fr0.same mem)
      (show 8 ≤ 32 by decide)⟩
    have failed : linuxTick q = none := if_neg (fun h => ok0 h.1)
    unfold Out
    rw [failed]
    exact ⟨rc,fun _ h => by cases h⟩
  rw [if_pos ok0]
  rw [if_neg (fun h => h ok0)] at step0
  have ptr : (fallthrough base 5 v0).regs.get? .x16 = some state :=
    (reg_fallen _ _ _ _ (by decide) (by decide)).trans (r0.pointer.trans ptr0)
  obtain ⟨sec,nano⟩ := val0 ok0
  obtain ⟨u1,g1,l1,args1,ptr1,mem1⟩ := go1 (q:=q) b (live0.fallen rfl) ptr sec nano
  have path1 : ClosedExecution base stop (PeerSafe p base state stop) v0 (go1Trace base state) u1 :=
    step0 _ _ (g1 _ _ (.done _ (.inr (.inr (.inl l1.pc)))))
  obtain ⟨f1,us1,ms1⟩ := stamp (t:=v0) (x:=monotonic q.sec q.nano) b fr0 mem1
  refine ⟨u1,segment path1,ready b l1 args1 (by decide),?_⟩
  intro v1 r1
  have live1 := resume (j:=20) b l1 rfl r1
  have fr1 := r1.change.frame f1 (by decide)
  obtain ⟨rc1,val1⟩ : v1.regs.get? .x10 = some q.second ∧ (q.second = 0 →
      mappedBytes (p.view v1) (state+8) 8 = q.realtime) := r1.result
  have step1 := branch20 b live1 rc1
  by_cases ok1 : q.second = 0
  case neg =>
    rw [if_neg ok1]
    rw [if_pos (show q.second ≠ 0#64 from ok1)] at step1
    obtain ⟨t,last,st,pc,rc,mem⟩ := finish b 32 33 live1.jumped 8 rfl rfl rfl (by decide) (by decide)
    refine ⟨t,segment (step1 _ _ last),claim _ _ _ _ _ _ _ st pc ?_ (fr1.same mem)
      (show 23 ≤ 32 by decide)⟩
    have failed : linuxTick q = none := if_neg (fun h => ok1 h.2.1)
    unfold Out
    rw [failed]
    exact ⟨rc,fun _ h => by cases h⟩
  rw [if_pos ok1]
  rw [if_neg (fun h => h ok1)] at step1
  have ptr' : (fallthrough base 20 v1).regs.get? .x16 = some state :=
    (reg_fallen _ _ _ _ (by decide) (by decide)).trans (r1.pointer.trans ptr1)
  obtain ⟨u2,g2,l2,args2,_,mem2⟩ := go2 (q:=q) b (live1.fallen rfl) ptr' (val1 ok1)
  have path2 : ClosedExecution base stop (PeerSafe p base state stop) v1 (go2Trace base state) u2 :=
    step1 _ _ (g2 _ _ (.done _ (.inr (.inr (.inr l2.pc)))))
  obtain ⟨write,epoch⟩ := storedWord (t:=v1) (x:=q.realtime) b 48 .unix mem2
  have f2 := write.frame fr1 (by decide)
  refine ⟨u2,segment path2,ready b l2 args2 (by decide),?_⟩
  intro v2 r2
  have live2 := resume (j:=28) b l2 rfl r2
  have fr2 := r2.change.frame f2 (by decide)
  obtain ⟨rc2,val2⟩ : v2.regs.get? .x10 = some q.entropy ∧ (q.entropy = 32 →
    ∀ j : Fin 32, (p.view v2).byteAt (state+8+word j.val) = q.bytes j) := r2.result
  obtain ⟨y,step2,lastLive,yMem⟩ := lastBranch b live2 rc2
  by_cases ok2 : q.entropy = 32
  case neg =>
    rw [if_neg ok2]
    rw [if_neg (show q.entropy ≠ 32#64 from ok2)] at lastLive
    obtain ⟨t,last,st,pc,rc,mem⟩ := finish b 32 33 lastLive 8 rfl rfl rfl (by decide) (by decide)
    refine ⟨t,segment (step2 _ _ last),claim _ _ _ _ _ _ _ st pc ?_ (fr2.same (mem.trans yMem))
      (Nat.le_refl 32)⟩
    have failed : linuxTick q = none := if_neg (fun h => ok2 h.2.2)
    unfold Out
    rw [failed]
    exact ⟨rc,fun _ h => by cases h⟩
  rw [if_pos ok2]
  rw [if_pos (show q.entropy = 32#64 from ok2)] at lastLive
  obtain ⟨t,last,st,pc,rc,mem⟩ := finish b 30 31 lastLive 0 rfl rfl rfl (by decide) (by decide)
  have same := mem.trans yMem
  refine ⟨t,segment (step2 _ _ last),claim _ _ _ _ _ _ _ st pc ?_ (fr2.same same) (Nat.le_refl 32)⟩
  have passed : linuxTick q = some ⟨monotonic q.sec q.nano,q.realtime,q.bytes⟩ :=
    if_pos ⟨ok0,ok1,ok2⟩
  unfold Out
  rw [passed]
  refine ⟨rc,?_⟩
  intro x hx
  cases Option.some.inj hx
  obtain ⟨us,ms⟩ := retainTimes b r1.change (by decide) us1 ms1
  have us' := write.retain (d:=40) b (by decide) (by decide) (by decide) us
  have ms' := write.retain (d:=0) b (by decide) (by decide) (by decide)
    (by simpa [word] using ms : Written p v1 (state+word 0) (monotonic q.sec q.nano / 1000))
  obtain ⟨us2,ms2⟩ := retainTimes b r2.change (by decide) us' (by simpa [word] using ms')
  have now := r2.change.retain (d:=48) b (by decide) (by decide) (by decide) epoch
  refine ⟨us2.same same,ms2.same same,now.same same,?_⟩
  simpa only [Placement.view,same] using val2 ok2

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := assemble _ (fun _ _ _ _ _ _ _ _ _ o _ _ => o)
  have abi : ABIClaim := assemble _ (fun _ _ _ _ _ _ _ a b _ _ _ => ⟨b,a⟩)
  have mem : MemoryClaim := assemble _ (fun _ _ _ _ _ _ _ a _ _ b _ => ⟨b,a.memory⟩)
  have stop : TerminationClaim := assemble _ (fun _ _ _ _ _ _ _ _ _ _ _ h => h)
  have eff : EffectsClaim := assemble _ (fun _ _ _ _ _ _ _ a b c d _ => ⟨a,b,c,d⟩)
  have pub : PublicTraceClaim := by
    apply assemble
    intro p s state stop q t n _ _ _ _ _ base bytes
    simp [path,linuxTick,status]
  exact ⟨ref,abi,mem,stop,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellClock.RISCV64
