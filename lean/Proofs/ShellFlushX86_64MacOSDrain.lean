import Proofs.ShellFlushPlan
import Proofs.ShellFlushX86_64MacOSAttempt
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


def destination (out : Result) :=
  if out.error = 0 then 126 else if out.sent = 0 then 252 else 194

def nextPC (s : Cpu) (n : Nat) := if n = used s then 126 else 65

theorem StateAt.current {j : Nat} (h : StateAt b s j m v) : StateAt b s j v.mem v :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,rfl⟩

theorem drain {n0 : Nat} {calls : List Attempt} {out : Result} (e : Boundary r τ b s q l) (post : Continue)
    (h : Drain 35 (used s) n0 calls out)
    (atT : StateAt b s (nextPC s n0) t.mem t) (c : cursor s (word n0) (word (used s)) 0 t)
    (localMem : Stable (temporary τ s) s.mem t.mem) (save : saved s t.mem)
    {y : Cpu} {tr : List Observation} (path : Single r b y tr t)
    (done : ∀ z pre v, Single r b z pre v → StateAt b s (destination out) v.mem v →
      cursor s (word out.sent) (word (used s)) (word out.error) v →
      Stable (temporary τ s) s.mem v.mem → saved s v.mem → post z pre) :
    Sends r τ b s l post calls y tr := by
  have lim := e.limit
  induction h generalizing t y tr with
  | full eq =>
    rw [nextPC,if_pos eq] at atT
    exact done _ _ _ path atT c localMem save
  | @stop n rc more retry =>
    rw [nextPC,if_neg (Nat.ne_of_lt more)] at atT
    have valid : ValidReply 35 (used s-n) rc := by
      rcases retry with rfl|rfl <;> simp [ValidReply]
    apply attempt e post more valid path atT c localMem save
    intro z pre v run lv cv raw stable saved'
    have safe := localOnly (q:=q) stable
    obtain ⟨a,reply,la,ca,ra⟩ := replyStep e safe lv cv raw
    rcases retry with rfl | rfl
    · rw [if_neg (by decide)] at la
      obtain ⟨f,zero,lf,cf,_⟩ := zeroStep e safe la ca ra
      rw [if_pos (by decide)] at lf
      refine done z _ f (singleAppend run (singleAppend reply zero)) lf.current cf ?_ ?_
      · rw [lf.2.2.2.2];exact stable
      · rw [lf.2.2.2.2];exact saved'
    · rw [if_pos (by decide)] at la
      simp only [answered,List.append_nil]
      refine done z _ a (singleAppend run reply) la.current ca ?_ ?_
      · rw [la.2.2.2.2];exact stable
      · rw [la.2.2.2.2];exact saved'
  | @error n k more valid =>
    rw [nextPC,if_neg (Nat.ne_of_lt more)] at atT
    apply attempt e (Sends r τ b s l post []) (rc:=.failed k) more valid
      path atT c localMem save
    intro z pre v run lv cv raw stable saved'
    have safe := localOnly (q:=q) stable
    change v.regs.rax = -(word k) at raw
    obtain ⟨a,reply,la,ca,ra⟩ := replyStep e safe lv cv raw
    have nz : -(word k) ≠ 0#64 := by
      intro he
      have h := congrArg BitVec.toNat he
      simp [word,BitVec.toNat_neg] at h
      omega
    have ne : -(word k) ≠ 18446744073709551581#64 := by
      intro he
      have h := congrArg BitVec.toNat he
      simp [word,BitVec.toNat_neg] at h
      omega
    rw [if_neg ne] at la
    obtain ⟨f,zero,lf,cf,rf,sign⟩ := zeroStep e safe la ca ra
    rw [if_neg nz] at lf
    obtain ⟨g,test,lg,cg,rg⟩ := testStep e safe lf cf rf sign
    have check :  Value.msb .q (-(word k)) = true := by
      change (-(word k)).msb = true
      rw [BitVec.msb_eq_true_iff_two_mul_ge]
      simp only [word,BitVec.toNat_neg,BitVec.toNat_ofNat]
      omega
    rw [if_pos check] at lg

    obtain ⟨d,failed,ld,cd⟩ := failedStep e safe lg cg rg
    have eq : (word n = 0#64) ↔ n = 0 := by
      rw [← BitVec.toNat_inj]
      simp [word];omega
    simp only [eq] at ld
    rw [BitVec.neg_neg] at cd
    have reached : StateAt b s (destination ⟨0,n,k⟩) d.mem d := by
      simp only [destination,if_neg (Nat.ne_of_gt valid.1)]
      exact ld.current
    refine done z _ d (singleAppend run (singleAppend reply
      (singleAppend (singleAppend zero test) failed))) reached cd ?_ ?_
    · rw [ld.2.2.2.2];exact stable
    · rw [ld.2.2.2.2];exact saved'
  | @progress k n rest out size _ ih =>
    have more : n < used s := by omega
    rw [nextPC,if_neg (Nat.ne_of_lt more)] at atT
    apply attempt e (Sends r τ b s l post rest) (rc:=.accepted (k+1)) more size
      path atT c localMem save
    intro z pre v run lv cv raw stable saved'
    have safe := localOnly (q:=q) stable
    change v.regs.rax = word (k+1) at raw
    obtain ⟨a,reply,la,ca,ra⟩ := replyStep e safe lv cv raw
    have nz : word (k+1) ≠ 0#64 := by
      intro he
      have h := congrArg BitVec.toNat he
      simp [word,BitVec.toNat_neg] at h
      omega
    have ne : word (k+1) ≠ 18446744073709551581#64 := by
      intro he
      have h := congrArg BitVec.toNat he
      simp [word,BitVec.toNat_neg] at h
      omega
    rw [if_neg ne] at la
    obtain ⟨f,zero,lf,cf,rf,sign⟩ := zeroStep e safe la ca ra
    rw [if_neg nz] at lf
    obtain ⟨g,test,lg,cg,rg⟩ := testStep e safe lf cf rf sign
    have check : ¬Value.msb .q (word (k+1)) = true := by
      change ¬(word (k+1)).msb = true
      rw [BitVec.msb_eq_true_iff_two_mul_ge]
      simp only [word,BitVec.toNat_neg,BitVec.toNat_ofNat]
      omega
    rw [if_neg check] at lg

    obtain ⟨d,credit,ld,cd⟩ := creditStep e safe lg cg rg
    have plus : word n + word (k+1) = word (n+(k+1)) := (BitVec.ofNat_add ..).symm
    have eq : word n + word (k+1) = word (used s) ↔ n+(k+1) = used s := by
      rw [plus,← BitVec.toNat_inj]
      simp only [word,BitVec.toNat_ofNat];omega
    simp only [eq] at ld
    rw [plus] at cd
    refine ih ld.current cd ?_ ?_ (singleAppend run (singleAppend reply
      (singleAppend (singleAppend zero test) credit))) done
    · rw [ld.2.2.2.2];exact stable
    · rw [ld.2.2.2.2];exact saved'

end Libp2p.ShellFlush.X86_64.MacOS
