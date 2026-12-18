import Models.ShellFlushX86_64MacOSLaunch
import Proofs.ShellFlushX86_64MacOSDrain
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


variable {y : Cpu} {tr : List Observation}

theorem succeed (e : Boundary r τ b s q l) (path : Single r b y tr v)
    (h : StateAt b s 276 m v) (safe : Stable (owned τ s q) s.mem m) (back : saved s m) :
    ∃ u, Single r b y (tr ++ okTrace b s ++ leaveTrace b s) u ∧
      Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = m := by
  obtain ⟨f,step,lf,value⟩ := okStep e safe h
  obtain ⟨u,exit,abi,reg,mem⟩ := leave e lf safe back
  exact ⟨u,singleAppend (singleAppend path step) exit,abi,reg.trans value,mem⟩

theorem beginFlush (e : Boundary r τ b s q l) (send : Service) (legal : Permitted 35 (used s) send)
    (out : Final) (post : Continue)
    (early : ∀ u, used s = 0 ∨ q.room < 64 → Preserved s u →
      u.regs.rax = (reference q (used s) send).status → Stable (temporary τ s) s.mem u.mem → out u)
    (dispatch : used s ≠ 0 → 64 ≤ q.room →
      ∀ y tr v, Single r b y tr v → StateAt b s (destination (reference q (used s) send)) v.mem v →
      cursor s (word (reference q (used s) send).sent) (word (used s))
        (word (reference q (used s) send).error) v →
      Stable (temporary τ s) s.mem v.mem → saved s v.mem → post y tr) :
    launch r τ b s q l send out post := by
  obtain ⟨v,first,h,ct,ev,si⟩ := saveAll e
  have mem : Stable (temporary τ s) s.mem (initial s) := spillOk6
  have safe := localOnly (q:=q) mem
  have back := saveOK s
  obtain ⟨f,second,lf,c1,e1,d1,si1⟩ := emptyStep e safe h ct ev si mem
  have enter := singleAppend first second
  unfold launch
  dsimp only
  by_cases empty : used s = 0
  · rw [if_pos empty] at lf ⊢
    obtain ⟨u,run,abi,value,um⟩ := succeed e enter lf safe back
    exact ⟨u,run,early u (.inl empty) abi (by simp [reference,empty,value]) (by rw [um];exact mem)⟩
  rw [if_neg empty] at lf ⊢
  obtain ⟨g,third,lg,c2,e2,d2,one⟩ := roomStep e safe lf c1 e1 d1 si1 mem
  have reserve := singleAppend enter third
  by_cases short : q.room < 64
  · rw [if_pos short] at lg ⊢
    obtain ⟨u,exit,abi,reg,um⟩ := leave e lg safe back
    exact ⟨u,singleAppend reserve exit,early u (.inr short) abi
      (by simp [reference,empty,short,reg,one]) (by rw [um];exact mem)⟩
  rw [if_neg short] at lg ⊢
  obtain ⟨x,prep,lx,cx⟩ := readyStep e safe lg c2 e2 d2
  simp only [plan,if_neg (show ¬(used s = 0 ∨ q.room < 64) from by omega)]
  have start : StateAt b s (nextPC s 0) x.mem x := by
    rw [nextPC,if_neg (Ne.symm empty)];exact lx.current
  have done := dispatch empty (by omega)
  rw [reference,if_neg empty,if_neg short] at done
  exact drain e post (pump_plan legal (used s) 0 (by omega) (by omega)) start cx
    (by rw [lx.2.2.2.2];exact mem) (by rw [lx.2.2.2.2];exact back) (singleAppend reserve prep) done

end Libp2p.ShellFlush.X86_64.MacOS
