import Models.ShellAcceptPendingX86_64WindowsSearch
import Proofs.ShellAcceptPendingPlan
import Proofs.ShellAcceptPendingX86_64WindowsScan
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


def selected (b : Word) (s : Cpu) (q : Request) (m : Mem) (v : Cpu) : Option Nat → Prop
  | none => StateAt b s 275 m v
  | some j => StateAt b s 97 m v ∧ cursor s q v ∧
      v.regs.r14 = events s+word q.cursor ∧ v.regs.r13 = slotPtr s j

theorem search (e : Boundary r b s q) (loc : Stable (stack s) s.mem m) (j n : Nat)
    (bound : j+n ≤ 16) (pos : position s q j n v)
    (h : StateAt b s (if n = 0 then 92 else 72) m v) :
    ∃ u, Single r b v (scanTrace b s q j n) u ∧ selected b s q m u (first q j n) := by
  have safe := localOnly (q := q) loc
  induction n generalizing j v with
  | zero =>
    rw [if_pos rfl] at h
    rw [scanTrace,first]
    exact fullStep e safe h
  | succ n ih =>
    rw [if_neg (Nat.succ_ne_zero n)] at h
    obtain ⟨x,test,xh,xp⟩ := testStep e safe h pos loc (by omega)
    rw [scanTrace,first]
    by_cases free : q.slots j = ShellAcceptOne.invalid
    · rw [if_pos free] at xh
      rw [if_pos free,if_pos free,List.append_nil]
      exact ⟨x,test,xh,xp.1,xp.2.1,xp.2.2.1⟩
    · rw [if_neg free] at xh
      rw [if_neg free,if_neg free]
      obtain ⟨y,step,yh,yp⟩ := advanceStep e safe xh xp (by omega)
      obtain ⟨u,tail,endState⟩ := ih (j+1) (by omega) yp yh
      exact ⟨u,singleAppend test (singleAppend step tail),endState⟩

theorem launch (e : Boundary r b s q) :
    ∃ u, Single r b s (launchTrace b s q) u ∧ selected b s q (initial s) u (reserve q) := by
  have loc : Stable (stack s) s.mem (initial s) := spillOk6
  have safe := localOnly (q := q) loc
  have v0 := headerRead e loc 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at v0
  have hdr : Header s q (initial s) :=
    ⟨v0.trans e.extent,(headerRead e loc 8 (by decide)).trans e.offset,
      (headerRead e loc 16 (by decide)).trans e.count⟩
  obtain ⟨x,save,xh,ct,ev,arg⟩ := saveAll e
  obtain ⟨y,ix,yh,yc⟩ := indexStep e safe xh ct ev arg
  obtain ⟨z,room,zh,zc⟩ := roomStep e safe yh yc e.valid hdr
  have lead := singleAppend (singleAppend save ix) room
  unfold launchTrace reserve
  by_cases small : q.room < 56
  · rw [if_pos small] at zh
    rw [if_pos small,if_pos small,List.append_nil]
    exact ⟨z,lead,zh⟩
  · rw [if_neg small] at zh
    rw [if_neg small,if_neg small]
    obtain ⟨w,start,wh,pos⟩ := initStep e safe zh zc hdr
    obtain ⟨u,tail,final⟩ := search e loc 0 16 (by decide) pos wh
    exact ⟨u,singleAppend lead (singleAppend start tail),final⟩

theorem finishRun (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 275 m v) (save : saved s m) :
    ∃ u, Single r b v (exitTrace b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = m := by
  obtain ⟨x,r,xh,rc⟩ := okStep e safe h
  obtain ⟨u,g,abi,val,mem⟩ := leave e xh safe save
  exact ⟨u,singleAppend r g,abi,val.trans rc,mem⟩

end Libp2p.ShellAcceptPending.X86_64.Windows
