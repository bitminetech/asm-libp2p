import Proofs.PeerScoreX86_64Start
import Proofs.PeerScoreX86_64PrepareParam
import Proofs.PeerScoreX86_64ParamTemp
import Proofs.PeerScoreX86_64ParamTemp2
import Proofs.PeerScoreX86_64JumpParam
import Proofs.PeerScoreX86_64ParamsCall
import Proofs.PeerScoreX86_64ReadParam
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat
variable {a b d : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 28000000

def lookupEvents (c : Call) (i : Nat) :=
  ((((prepareParamEvents c i ++ paramTempEvents c i) ++ paramTemp2Events c i) ++
    jumpParamEvents c i).map Event.localStep ++ parametersEvents c i) ++
    (readParamEvents c i).map Event.localStep

def configured (c : Call) (i : Nat) :=
  Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring

instance (c : Call) (i : Nat) : Decidable (configured c i) := by unfold configured;infer_instance

theorem lookup (e : Boundary rights c s) (lib : Linked rights c s) (h : At c s t (c.base+110))
    {i : Nat} (hi : i < c.a.q.topicCount) (cur : Cursor c t i) (st : StableInputs c t.mem x) :
    ∃ u, Path rights c t (lookupEvents c i) u ∧ Cursor c u i ∧ StableInputs c u.mem x ∧
      if configured c i then At c s u (c.base+175) ∧ u.regs.rax = word (Params.paramsOffset c.a.table i)
      else At c s u (c.base+520) := by
  obtain ⟨u1,r1,h1,m1,c1⟩ := prepareParam e h hi cur
  obtain ⟨u2,r2,h2,m2,c2⟩ := paramTemp e h1 hi c1
  obtain ⟨u3,r3,h3,m3,c3⟩ := paramTemp2 e h2 hi c2
  obtain ⟨u4,r4,h4,m4,c4,state,arg1,arg2⟩ := jumpParam e h3 hi c3
  have link : peek u4.mem u4.regs.rsp = c.base+146 := by
    rw [h4.stack,m4,localRead]
  have input : peek u4.mem (c.frame+64) = word i := by
    erw [m4,
      linkOther e _ _ (c.localAt 64 (by decide) (by decide)),
      m3,
      slotOther e (a:=88) (b:=64) (by decide) (by decide) (by decide) (by decide) (by decide),
      m2,
      slotOther e (a:=80) (b:=64) (by decide) (by decide) (by decide) (by decide) (by decide),
      m1,
      localRead]
  obtain ⟨u5,r5,h5,p,m5,val⟩ := invokeParams e lib h4 hi state arg1 arg2 link input
  obtain ⟨u6,r6,h6,m6,c6,v6⟩ := readParam e h5 hi (p.cursor c4) val
  have n : peek u6.mem (c.frame+0) = c.a.q.now := by
    erw [m6,
      m5,
      slotOther e (a:=72) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m4,
      linkOther e _ _ (c.localAt 0 (by decide) (by decide)),
      m3,
      slotOther e (a:=88) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m2,
      slotOther e (a:=80) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m1,
      slotOther e (a:=64) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact st.1
  have v : peek u6.mem (c.frame+32) = x := by
    erw [m6,
      m5,
      slotOther e (a:=72) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide),
      m4,
      linkOther e _ _ (c.localAt 32 (by decide) (by decide)),
      m3,
      slotOther e (a:=88) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide),
      m2,
      slotOther e (a:=80) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide),
      m1,
      slotOther e (a:=64) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact st.2
  refine ⟨u6,((Path.localSteps (((r1.append r2).append r3).append r4)).append r5).append
    (.localSteps r6),c6,⟨n,v⟩,?_⟩
  unfold configured
  by_cases on : Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring
  · have pos : word (Params.paramsOffset c.a.table i) ≠ (0 : Word) := by
      obtain ⟨pos,fit,_⟩ := Params.paramsBounds e.geometry.topics hi
      have small := e.geometry.stateRange
      intro eq
      have zero := congrArg BitVec.toNat eq
      rw [wordExact _ (by omega)] at zero
      change _ = 0 at zero
      omega
    simp only [if_pos on,if_neg pos] at h6 v6 ⊢
    exact ⟨h6,v6⟩
  simp only [if_neg on,if_true,show (0 : Word) = 0#64 from rfl] at h6 ⊢
  exact h6


end Libp2p.PeerScore.X86_64
