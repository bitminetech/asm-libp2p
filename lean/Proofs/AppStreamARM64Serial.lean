import Proofs.AppStreamARM64Execution

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (ambient read64_after_write64 write8_perm)

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

set_option maxRecDepth 6500
set_option maxHeartbeats 900000

def returned (base : Val) (s p : State) (g : Geometry) : State :=
  let emitted := stored base p (output s) (result s g)
  let status := zeroStatus base emitted
  let restored := restoreFrame base s status
  restored.setPC (s.readReg64 .lr)

structure Serial (base : Val) (s : State) (g : Geometry) (u : State) : Prop where
  run : Retires base (fullTrace base s g) s u
  pc : u.pc = s.readReg64 .lr
  value : u.readReg64 .x0 = 0
  stack : u.sp = s.sp
  mem : u.mem = finalMemory base s g
  status : u.status = s.status
  trace : u.trace = s.trace
  ambient : ambient u = ambient s
  regs : ∀ r : BitVec 5, 9 ≤ r.toNat → u.readReg64 (.gpr r) = s.readReg64 (.gpr r)

theorem outputFrameApart {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (i : Fin 2) :
    Disjoint (addr s ⟨i.val, by have := i.isLt; omega⟩) 8 (output s) 8 := by
  intro a own out
  rw [addr_add, frame_delta, BitVec.add_assoc] at own
  have rebase : BitVec.ofNat 64 (48 + 8 * i.val) = 48#64 + BitVec.ofNat 64 (8 * i.val) := BitVec.ofNat_add _ _
  change Span (wholeFrame s + (48#64 + BitVec.ofNat 64 (8 * i.val))) 8 a at own
  rw [← rebase] at own
  exact e.outputFrame a out (subspan (offset := 48 + 8 * i.val)
    (by have := i.isLt; omega) own)

theorem finishSteps {base : Val} {s mid p : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid)
    (chosen : FilterSelected base s mid g p) :
    Retires base (outputTrace base s) p (returned base s p g) := by
  have run : p.status = .Running := chosen.status.trans (called.status.trans e.running)
  have capture : HasImage base p.mem := by
    rw [chosen.mem]
    exact appImageAgree e.image (midAgree called e.appFrame)
  have canWrite : p.mem.canWrite (output s) 8 = true := by
    rw [chosen.mem, midCanWrite called]
    exact e.outputWrite
  have emit := storeResult capture run chosen.pc chosen.outPtr chosen.value canWrite
  let a := stored base p (output s) (result s g)
  have patched : HasImage base a.mem :=
    appImageAgree capture (Agree.write64 (fun _ _ => rfl) (fun address hcode hwrite =>
      e.outputApp address hwrite hcode))
  have clear := zeroReturnStatus (p := a) patched run rfl
  let b := zeroStatus base a
  have stack : b.sp = frame s := chosen.sp.trans called.sp
  have aligned : b.spAligned = true := by
    apply (sp_alignment b).mpr
    rw [stack, frameNat s (by have := e.frameExtent; omega)]
    have := e.alignedStack
    omega
  have can0 : b.mem.canRead (frame s) 8 = true := by
    apply write64_canRead
    rw [chosen.mem]
    have before := resumeRead e called 0
    change mid.mem.canRead (frame s + 0#64) 8 = true at before
    rw [BitVec.add_zero] at before
    exact before
  have can1 : b.mem.canRead (frame s + 8#64) 8 = true := by
    apply write64_canRead
    rw [chosen.mem]
    exact resumeRead e called 1
  have retain (i : Fin 2) : b.mem.read64 (addr s ⟨i.val, by have := i.isLt; omega⟩) =
      savedWord s ⟨i.val, by have := i.isLt; omega⟩ := by
    have agreed := (Agree.write64 (m := p.mem) (n := p.mem) (fun _ _ => rfl)
      (outputFrameApart e i) (value := result s g)).read64
    change _ = _ at agreed
    exact agreed.trans ((congrArg (fun m : Memory => m.read64 _) chosen.mem).trans (midWord called _))
  have word0 : b.mem.read64 (frame s) = s.readReg64 .x29 := retain 0
  have word1 : b.mem.read64 (frame s + 8#64) = s.readReg64 .lr := retain 1
  have reset := restoreFrameStep (p := b) patched run rfl stack aligned can0 can1 word0 word1
  let d := restoreFrame base s b
  have ret := returnStep (p := d) patched run rfl
  have link : d.readReg64 .lr = s.readReg64 .lr := rfl
  rw [link] at ret
  exact .next emit (.next clear (.next reset (.next ret (.done _))))

theorem serial {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : ∃ final, Serial base s g final := by
  obtain ⟨mid, called⟩ := actualStream e
  obtain ⟨p, chosen⟩ := selected e called
  let u := returned base s p g
  refine ⟨u, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullTrace, filter_trace]
    exact (prefixSteps e).append (called.run.append (chosen.run.append (finishSteps e called chosen)))
  · change p.mem.write64 (output s) (result s g) = _
    rw [chosen.mem, called.memory]
    rfl
  · exact chosen.status.trans called.status
  · exact chosen.trace.trans called.trace
  · have adjusted : ambient u = ambient {p with sp := s.sp} := rfl
    have restore (v w : State) (sp : Val) (h : ambient v = ambient w) :
        ambient {v with sp := sp} = ambient {w with sp := sp} :=
      congrArg (fun t : State => {t with sp := sp}) h
    have h := restore p {s with sp := frame s} s.sp (chosen.ambient.trans called.ambient)
    simpa only using adjusted.trans h
  · intro r hr
    by_cases fp : r = 29#5
    · subst r; rfl
    by_cases lr : r = 30#5
    · subst r; rfl
    have status : r ≠ 0#5 := fun h => by rw [h] at hr; contradiction
    have link := (called.registers r hr)
    have original : (invoke base s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      have output : r ≠ 2#5 := fun h => by rw [h] at hr; contradiction
      simp [invoke, State.readReg64, RegFile.read, RegFile.write, fp, lr, output]
    have final : u.readReg64 (.gpr r) = p.readReg64 (.gpr r) := by
      simp [u, returned, restoreFrame, zeroStatus, stored, State.setPC, State.readReg64,
        RegFile.read, RegFile.write, fp, lr, status]
    exact final.trans ((chosen.regs r hr).trans (link.trans original))

end Libp2p.AppStream.ARM64
