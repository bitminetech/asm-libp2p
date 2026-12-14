import Proofs.QEvDropX86_64Enter
import Requirements.QEvDropX86_64Equal

namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Copy.X86_64 (byteView)
open VarintPut.X86_64 (Observation)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {base : Val} {s t u : Cpu} {records : Events} {accepted : Nat}

theorem describe (s : Cpu) (instr : Instr) :
    let event := VarintPut.X86_64.observe s instr
    event = ⟨s.rip, instr.len, event.read, event.write⟩ := by
  unfold VarintPut.X86_64.observe
  dsimp only
  split <;> rfl

def fromTrace (base : Val) (is : List Copy.X86_64.Site) (access : List Copy.X86_64.Access) :=
  (is.zip access).map fun (i, a) =>
    (⟨Copy.X86_64.sitePC (callee base) i, Copy.X86_64.instructions[i.val]!.len, a.1, a.2⟩ : Observation)

theorem liftCopy {stop : Val} {is : List Copy.X86_64.Site} {events : List Observation}
    (run : Copy.X86_64.Observed (callee base) stop is events t u) :
    Retires base events t u ∧ fromTrace base is (events.map Copy.X86_64.Observation.access) = events := by
  induction run with
  | done => exact ⟨.done, rfl⟩
  | @next i a b tail es pc live _ fetch _ ih =>
    refine ⟨.next (.copy i live pc fetch) ih.1, ?_⟩
    change _ :: fromTrace base tail (es.map Copy.X86_64.Observation.access) = _
    rw [ih.2]
    exact congrArg (fun event => event :: es) ((show
      (⟨Copy.X86_64.sitePC (callee base) i, _, _, _⟩ : Observation) = _ from
        by rw [← pc]; exact (describe a Copy.X86_64.instructions[i.val]!).symm))

theorem traceCopy (e : Entry base s records accepted) (h : Ready base s t records accepted)
    {stop : Val} {events : List Observation} {u : Cpu}
    (observed : Copy.X86_64.Observed (callee base) stop (Copy.X86_64.callSites t) events t u) :
    Retires base (copyTrace base s records accepted) t u ∧
      (copyTrace base s records accepted).map Copy.X86_64.Observation.access = Copy.X86_64.callAccess t := by
  have b := copyEntry e h
  obtain ⟨_,_,_,_,_,_,_,_,access⟩ := Copy.X86_64.invoke b.imageLoaded b.live b.pc b.codePC b.canReturn
    b.returnOutside (fun _ _ _ => Copy.X86_64.payloadRightsFromLayout b.layout
      (fun i hi => b.stateMatch.symm ▸ b.codeSeparate i hi)
      (fun i hi => b.stateMatch.symm ▸ b.stackSeparate i hi))
  rw [← observed.events] at access
  obtain ⟨path, eq⟩ := liftCopy observed
  rw [access, Copy.X86_64.callSites, Copy.X86_64.callAccess, Copy.X86_64.callPlan,
    read_job e h.mem h.descriptor, h.descriptor, h.source, h.state, h.stack,
    planned_range s records accepted e.valid] at eq
  change copyTrace base s records accepted = events at eq
  rw [eq]
  exact ⟨path, access⟩

theorem call (e : Entry base s records accepted) (h : Ready base s t records accepted) :
    ∃ u, Retires base (copyTrace base s records accepted) t u ∧
      u.rip = site base 24 ∧ u.regs.rax = 0 ∧ Copy.X86_64.ABIFrame t u ∧ u.ms = none ∧
      Copy.X86_64.Shadow u.mem (Copy.runJob (byteView (preparedMemory base s records accepted))
        (copyJob records accepted) (slot s 56).toNat (stateAddress s).toNat).2 ∧
      (copyTrace base s records accepted).map Copy.X86_64.Observation.access = Copy.X86_64.callAccess t := by
  have b := copyEntry e h
  obtain ⟨u, run, _, pc, status, abi, live, shadow⟩ := Copy.X86_64.invokeReference
    b.imageLoaded b.live b.pc b.codePC b.canReturn b.returnOutside b.layout
    (fun i hi => b.stateMatch.symm ▸ b.codeSeparate i hi)
    (fun i hi => b.stateMatch.symm ▸ b.stackSeparate i hi)
  obtain ⟨_, observed⟩ := run.observe pc b.returnOutside
  obtain ⟨retired, access⟩ := traceCopy e h observed
  unfold Copy.X86_64.expected at status shadow
  rw [read_job e h.mem h.descriptor, serialized e.valid, h.source, h.state, h.mem] at status shadow
  rw [Copy.runJob, resolve_copy records accepted _ _ e.valid] at status
  exact ⟨u, retired, pc.trans (return_word e h.mem h.stack), status, abi, live, shadow, access⟩

end Libp2p.QEvDrop.X86_64
