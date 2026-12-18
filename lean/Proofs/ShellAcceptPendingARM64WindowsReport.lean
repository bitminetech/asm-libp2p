import Models.ShellAcceptPendingARM64WindowsDispatch
import Proofs.ShellAcceptPendingARM64WindowsOption
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {old : Memory} {j : Nat} {d : Reply}

theorem returned (e : Boundary b s q) (h : StateAt b s 224 m v)
    (good : Good s q old m) : Finished b s q v old := by
  obtain ⟨u,run,abi,val,mem⟩ := finishRun e good.stable h good.save
  refine ⟨u,run,abi,val,?_,?_⟩
  · rw [mem]; exact good.same
  · rw [mem]; exact good.stable.2.2.2

theorem publication (s : State) (whereTo : reserve q = some j) (ok : ¬failed d) :
    publish s q d m = record5 s q j d.result
      (translated s q (ShellAddress.reference .windows d.peer) (clear4 s q m)) := by
  unfold publish reference
  rw [whereTo]
  simp only [Option.bind_some,if_neg ok]
  cases decode : ShellAddress.reference .windows d.peer <;>
    simp [Libp2p.ShellAcceptPending.address,decode,translated,record5,record4,record3,record2,record1,
      clear4,clear3,clear2,clear1,dest,word,BitVec.ofNat_add,BitVec.add_assoc,store]

theorem clearing (e : Boundary b s q) (space : 56 ≤ q.room) :
    SameSource s m (clear4 s q m) := by

  have hi : q.cursor+56 ≤ q.extent := by unfold Request.room at space; omega
  apply SameSource.output e
  have st := reflStable (output s q) m
  have st := st.word (v:=0) (p:=events s+word (q.cursor+24))
    (fun _ hit => slice (by omega : q.cursor+24+8 ≤ q.extent) hit)
  have st := st.word (v:=0) (p:=events s+word (q.cursor+32))
    (fun _ hit => slice (by omega : q.cursor+32+8 ≤ q.extent) hit)
  have st := st.word (v:=0) (p:=events s+word (q.cursor+40))
    (fun _ hit => slice (by omega : q.cursor+40+8 ≤ q.extent) hit)
  have st := st.word (v:=0) (p:=events s+word (q.cursor+48))
    (fun _ hit => slice (by omega : q.cursor+48+8 ≤ q.extent) hit)
  exact st

theorem readyFrame (e : Boundary b s q) (stable : Stable (Temporary s q) (initial s) m) :
    Unpublished s q m ∧ Good s q m m ∧ Header s q m := by
  have loc : Stable (stack s) s.mem (initial s) := spillOk8
  have fromStart : Unpublished s q m := by
    intro x st extra
    exact (stable.2.2.2 x (fun h => h.elim (fun w => st w.1) extra)).trans (loc.2.2.2 x st)
  have save := (saveOK s).keep stable (fun _ hit => Temporary.unused e hit)
  have safe := thenWrite (localOnly loc) (widen stable (fun _ hit => hit.inside))
  have hdr : Header s q m := by
    have lo := e.valid.header
    have lim := e.valid.bounded
    unfold Request.cursor at lim
    have rd (i : Nat) (fit : i+8 ≤ 24) :
        m.read64 (events s+word i) = s.mem.read64 (events s+word i) :=
      fixed (thenWrite (widen loc (Q:=fun x => stack s x ∨ extra s q x) (fun _ h => .inl h))
        (widen stable (fun _ h => h.elim (fun wk => .inl wk.1) Or.inr)))
        (fun x hit a => a.elim
          (fun temp => e.stackFree x temp (slice (by omega : i+8 ≤ q.extent) hit))
          (e.eventFree x (slice (by omega : i+8 ≤ q.extent) hit)).2)
    have front := rd 0 (by decide)
    simp [word] at front
    exact ⟨front.trans e.extent,(rd 8 (by decide)).trans e.offset,(rd 16 (by decide)).trans e.count⟩
  have good : Good s q m m := ⟨safe,fun _ _ => rfl,save⟩
  exact ⟨fromStart,good,hdr⟩

theorem report (e : Boundary b s q) (linked : Linked b s q)
    (whereTo : reserve q = some j) (ok : ¬failed d)
    (h : StateAt b s 168 v.mem v) (c : cursor s q v)
    (pointed : v.readReg64 (.gpr 23) = dest s q) (sl : v.readReg64 (.gpr 22) = slotPtr s j)
    (fd : v.readReg64 (.gpr 24) = d.result) (stable : Stable (Temporary s q) (initial s) v.mem)
    (source : sourceValue s v.mem = d.peer) (lim : d.peer.extent.toNat ≤ 128) :
    Report b s q j d v := by
  obtain ⟨space,hj,_⟩ := available whereTo
  have partner : Partner s q q := ⟨e.valid,rfl,rfl,rfl,space,e.stackAlignment⟩
  obtain ⟨fromStart,good,hdr⟩ := readyFrame e stable
  obtain ⟨x,path,xh,xg,xr,xc,xp,xs,xf⟩ := clearStep e good hdr space hj h c pointed sl fd
  have val := (clearing (m := v.mem) e space).value.trans source
  obtain ⟨u,t,call,converted,th,tc,tp,ts,tf,_,tg,tr⟩ :=
    convert e linked partner xg xr xh xc xp xs xf val lim
  obtain ⟨y,record,yh,yg⟩ := recordStep e tg tr space hj th tc tp ts tf
  refine ⟨fromStart,source,u,t,y,singleAppend path call,converted,record,?_⟩
  rw [publication s whereTo ok]
  exact returned e yh yg

end Libp2p.ShellAcceptPending.ARM64.Windows
