import Proofs.ShellPrepareX86_64Memory
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPrepare.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}

abbrev Retained := Kept

structure AtCall (b : Word) (s : Cpu) (first : Bool) (u : Cpu) : Prop where
  pc : u.rip = child b
  live : u.ms = none
  keep : Retained s u
  stack : u.regs.rsp = link s
  saved : Saved s u.mem
  socket : ShellFcntl.X86_64.socketPtr u = requestPtr s
  cmd : ShellFcntl.X86_64.commandPtr u = command s first
  val : ShellFcntl.X86_64.valuePtr u = value s first
  out : ShellFcntl.X86_64.output u = output s
  ret : ShellFcntl.X86_64.ret u = resume b first

theorem cmdIn (s : Cpu) (first : Bool) : command s first ∈ inputs s := by
  cases first <;> simp [command,inputs]
theorem valIn (s : Cpu) (first : Bool) : value s first ∈ inputs s := by
  cases first <;> simp [value,inputs]

theorem invocation (e : Boundary r b s) (h : AtCall b s first u) :
    ShellFcntl.X86_64.initial u = setter (fd s) first := by
  unfold ShellFcntl.X86_64.initial
  rw [h.socket,h.cmd,h.val,source e h.saved.1 (by simp [inputs]),source e h.saved.1 (cmdIn s first),
      source e h.saved.1 (valIn s first)]
  obtain ⟨a0,a1,a2,a3⟩ := e.commands
  cases first <;> simp [setter,ShellFcntl.request,fd,command,value]
  · exact ⟨a2,a3⟩
  · exact ⟨a0,a1⟩

theorem footprint (h : AtCall b s first u) (p : Word) (hp : ShellFcntl.X86_64.owned u p) :
    transient s p := by
  unfold ShellFcntl.X86_64.owned ShellFcntl.X86_64.privateBytes at hp
  simp only [ShellFcntl.X86_64.frame,ShellFcntl.X86_64.link,h.stack,h.out] at hp
  exact hp.imp_left (fun hz => .inl hz)

theorem outer (h : AtCall b s first u) (p : Word) (hp : ShellFcntl.X86_64.owned u p) : owned s p := by
  rcases footprint h p hp with q|q
  · exact .inl (.inr q)
  · exact .inr q

theorem enter (e : Boundary r b s) (h : AtCall b s first u) :
    ShellFcntl.X86_64.Boundary r (child b) u := by
  have cp := e.placement
  have extent := e.stackExtent
  have limit := b.isLt
  have childExt : (child b).toNat + 45 ≤ 2^64 := by
    rw [child,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact cp)]
    change b.toNat - 48 + 45 ≤ 2^64
    omega
  have cm := cmdIn s first
  have val := valIn s first
  have fdIn : requestPtr s ∈ inputs s := by simp [inputs]
  have sub (p : Word) (hp : p ∈ [ShellFcntl.X86_64.socketPtr u,ShellFcntl.X86_64.commandPtr u,ShellFcntl.X86_64.valuePtr u]) :
      p ∈ inputs s := by
    rw [h.socket,h.cmd,h.val] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have layout (p : Word) (hp : p ∈ [ShellFcntl.X86_64.socketPtr u,ShellFcntl.X86_64.commandPtr u,ShellFcntl.X86_64.valuePtr u,ShellFcntl.X86_64.output u]) :
      p.toNat % 8 = 0 ∧ p.toNat+8 ≤ 2^64 := by
    apply e.layout
    change p ∈ [ShellFcntl.X86_64.socketPtr u,ShellFcntl.X86_64.commandPtr u,ShellFcntl.X86_64.valuePtr u] ++ [ShellFcntl.X86_64.output u] at hp
    rcases List.mem_append.mp hp with g|g
    · exact List.mem_cons_of_mem _ (sub p g)
    · simp only [List.mem_singleton,h.out] at g
      exact List.mem_cons.mpr (.inl g)
  have src (p : Word) (hp : p ∈ [ShellFcntl.X86_64.socketPtr u,ShellFcntl.X86_64.commandPtr u,ShellFcntl.X86_64.valuePtr u])
      (x : Word) (hx : Region p 8 x) (hz : ShellFcntl.X86_64.owned u x) := e.sources p (sub p hp) x hx (outer h x hz)
  have out (x : Word) (hx : Region (ShellFcntl.X86_64.output u) 8 x) (hz : ShellFcntl.X86_64.privateBytes u x) : False := by
    rw [h.out] at hx
    unfold ShellFcntl.X86_64.privateBytes at hz
    simp only [ShellFcntl.X86_64.frame,ShellFcntl.X86_64.link,h.stack] at hz
    exact e.outFree _ hx (.inr (.inl hz))
  have ok : ShellFcntl.Setter (ShellFcntl.X86_64.initial u) := by
    rw [invocation e h]
    cases first <;> simp [ShellFcntl.Setter,setter]
  have linkOK : (link s).toNat = s.regs.rsp.toNat-32 := by
    have z : link s = s.regs.rsp-32 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [z,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 32 ≤ _;omega)]
    rfl
  have m := e.alignedStack
  have bound := s.regs.rsp.isLt
  refine ⟨childLoaded e h.saved.1,h.pc,h.live,e.childRights,e.childTargets,childExt,e.childApi,
    e.childApiTarget,?_,?_,?_,?_,?_,?_,ok,layout,src,out,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.stack,linkOK];omega
  · rw [h.stack,linkOK];omega
  · rw [h.stack,linkOK];omega
  · rw [h.ret];cases first
    · exact e.targets 59 (by decide)
    · exact e.targets 29 (by decide)
  · rw [h.ret];exact e.outside first
  · rw [h.stack];exact (e.stack _ (by simp)).1
  · rw [h.socket];exact e.args _ fdIn
  · rw [h.cmd];exact e.args _ cm
  · rw [h.val];exact e.args _ val
  · rw [h.out];exact e.outW
  · rw [ShellFcntl.X86_64.frame,h.stack];exact e.stack _ (by simp)
  · rw [ShellFcntl.X86_64.link,ShellFcntl.X86_64.frame,h.stack];exact e.stack _ (by simp)
  · intro x hx
    obtain ⟨code,api⟩ := e.childFree x (outer h x hx)
    rw [h.stack]
    refine ⟨code,?_,api⟩
    intro hit
    rcases hx with g|g
    · unfold ShellFcntl.X86_64.privateBytes at g
      rw [ShellFcntl.X86_64.link,ShellFcntl.X86_64.frame,h.stack] at g
      exact e.linkFree _ hit g
    · rw [h.out] at g
      exact e.outFree _ g (.inr (.inr hit))

end Libp2p.ShellPrepare.X86_64
