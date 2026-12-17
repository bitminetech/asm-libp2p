import Proofs.ShellPrepareARM64Memory
import Proofs.PeerEvictARM64Memory
import Models.ShellPrepareARM64Contract
namespace Libp2p.ShellPrepare.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}

def Retained (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 28 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

structure AtCall (b : Word) (s : State) (first : Bool) (u : State) : Prop where
  pc : u.pc = child b
  live : u.status = .Running
  keep : Retained s u
  stack : u.sp = frame s
  saved : Saved s u.mem
  socket : ShellFcntl.ARM64.socketPtr u = requestPtr s
  cmd : ShellFcntl.ARM64.commandPtr u = command s first
  val : ShellFcntl.ARM64.valuePtr u = value s first
  out : ShellFcntl.ARM64.output u = output s
  ret : u.readReg64 .lr = resume b first

theorem cmdIn (s : State) (first : Bool) : command s first ∈ inputs s := by
  cases first <;> simp [command,inputs]
theorem valIn (s : State) (first : Bool) : value s first ∈ inputs s := by
  cases first <;> simp [value,inputs]

theorem invocation (e : Boundary b s) (h : AtCall b s first u) :
    ShellFcntl.ARM64.initial u = setter (fd s) first := by
  unfold ShellFcntl.ARM64.initial
  rw [h.socket,h.cmd,h.val,source e h.saved.1 (by simp [inputs]),source e h.saved.1 (cmdIn s first),
      source e h.saved.1 (valIn s first)]
  obtain ⟨a0,a1,a2,a3⟩ := e.commands
  cases first <;> simp [setter,ShellFcntl.request,fd,command,value]
  · exact ⟨a2,a3⟩
  · exact ⟨a0,a1⟩

theorem footprint (h : AtCall b s first u) (p : Word) (hp : ShellFcntl.ARM64.owned u p) :
    transient s p := by
  unfold ShellFcntl.ARM64.owned ShellFcntl.ARM64.privateBytes at hp
  simp only [ShellFcntl.ARM64.frame,h.stack,h.out] at hp
  exact hp

theorem outer (h : AtCall b s first u) (p : Word) (hp : ShellFcntl.ARM64.owned u p) : owned s p := by
  rcases footprint h p hp with q|q
  · exact .inl (.inr q)
  · exact .inr q

theorem enter (e : Boundary b s) (h : AtCall b s first u) :
    ShellFcntl.ARM64.Boundary (child b) u := by
  have cp := e.placement
  have extent := e.stackExtent
  have limit := b.isLt
  have childExt : (child b).toNat + 64 ≤ 2^64 := by
    rw [child,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact cp)]
    change b.toNat - 64 + 64 ≤ 2^64
    omega
  have cm := cmdIn s first
  have val := valIn s first
  have fdIn : requestPtr s ∈ inputs s := by simp [inputs]
  have sub (p : Word) (hp : p ∈ [ShellFcntl.ARM64.socketPtr u,ShellFcntl.ARM64.commandPtr u,ShellFcntl.ARM64.valuePtr u]) :
      p ∈ inputs s := by
    rw [h.socket,h.cmd,h.val] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have layout (p : Word) (hp : p ∈ [ShellFcntl.ARM64.socketPtr u,ShellFcntl.ARM64.commandPtr u,ShellFcntl.ARM64.valuePtr u,ShellFcntl.ARM64.output u]) :
      p.toNat % 8 = 0 ∧ p.toNat+8 ≤ 2^64 := by
    apply e.layout
    change p ∈ [ShellFcntl.ARM64.socketPtr u,ShellFcntl.ARM64.commandPtr u,ShellFcntl.ARM64.valuePtr u] ++ [ShellFcntl.ARM64.output u] at hp
    rcases List.mem_append.mp hp with g|g
    · exact List.mem_cons_of_mem _ (sub p g)
    · simp only [List.mem_singleton,h.out] at g
      exact List.mem_cons.mpr (.inl g)
  have src (p : Word) (hp : p ∈ [ShellFcntl.ARM64.socketPtr u,ShellFcntl.ARM64.commandPtr u,ShellFcntl.ARM64.valuePtr u])
      (x : Word) (hx : Contains p 8 x) (hz : ShellFcntl.ARM64.owned u x) := e.sources p (sub p hp) x hx (outer h x hz)
  have out (x : Word) (hx : Contains (ShellFcntl.ARM64.output u) 8 x) (hz : ShellFcntl.ARM64.privateBytes u x) : False := by
    rw [h.out] at hx
    unfold ShellFcntl.ARM64.privateBytes at hz
    simp only [ShellFcntl.ARM64.frame,h.stack] at hz
    exact e.outFree _ hx (.inr hz)
  have ok : ShellFcntl.Setter (ShellFcntl.ARM64.initial u) := by
    rw [invocation e h]
    cases first <;> simp [ShellFcntl.Setter,setter]
  have apiExt : (ShellFcntl.ARM64.api (child b)).toNat+4 ≤ 2^64 := by
    rw [ShellFcntl.ARM64.api,BitVec.toNat_add_of_lt (by change (child b).toNat+60 < 2^64;omega)]
    change (child b).toNat+60+4 ≤ 2^64
    omega
  have st := h.saved.1
  have exec (p : Word) (hx : s.mem.canExec p 4 = true) : u.mem.canExec p 4 = true := by
    simpa only [Memory.canExec,Memory.allPerm,st.1] using hx
  refine ⟨childLoaded e st,h.pc,h.live,childExt,?_,?_,?_,?_,?_,exec _ e.childApi,e.childAligned,
    apiExt,ok,layout,src,out,?_,?_,?_,?_,?_,?_⟩
  · rw [h.stack];exact geometry e
  · rw [h.stack,frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 32 ≤ _;omega)]
    change 32 ≤ s.sp.toNat - 32
    omega
  · rw [h.ret];exact exec _ (e.continuation first).1
  · rw [h.ret];exact (e.continuation first).2
  · rw [h.ret];exact e.outside first
  · rw [h.socket];exact st.2.1 _ _ (e.args _ fdIn)
  · rw [h.cmd];exact st.2.1 _ _ (e.args _ cm)
  · rw [h.val];exact st.2.1 _ _ (e.args _ val)
  · rw [h.out,st.2.2.1];exact e.outW
  · intro i hi
    rw [ShellFcntl.ARM64.frame,h.stack]
    exact ⟨st.2.1 _ _ (e.childStack i hi).1,(st.2.2.1 _ _).trans (e.childStack i hi).2⟩
  · intro x hx
    obtain ⟨code,ret,api⟩ := e.childFree x (outer h x hx)
    rw [h.ret]
    exact ⟨code,ret first,api⟩

end Libp2p.ShellPrepare.ARM64
