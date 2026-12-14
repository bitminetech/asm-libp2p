import Proofs.AppStreamX86_64Path
import Requirements.AppStreamX86_64Equal

namespace Libp2p.AppStream.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

variable [placement : Placement] [inner : Stream.X86_64.Placement]

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

def finishTrace (base : Val) (s : Cpu) : List Access :=
  [(site base 15, [(true, s.regs.rdx, 8)]), (site base 16, []),
    (site base 17, []), (site base 18, [(false, s.regs.rsp, 8)])]

omit placement inner in
theorem suffixSplit (base : Val) (s : Cpu) (g : Geometry) :
    suffixTrace base s g =
    [(site base 5, [(false, frame s + 32, 8)]),
      (site base 6, [(false, frame s + 40, 8)]),
      (site base 7, [(false, frame s + 48, 8)]), (site base 8, [])] ++
    (((site base 9, []) :: (filteredSites s g).map (filterEvent base s g)) ++
      finishTrace base s) := by
  by_cases a : live s g = 0 <;>
    by_cases b : wordAt s (live s g + kindField) = applicationKind <;>
    by_cases c : reported (wordAt s (live s g + flagsField)) = true <;>
    simp only [suffixTrace, suffixPath, filteredSites, a, b, c, if_true, if_false] <;> rfl

structure Serial (base : Val) (s : Cpu) (g : Geometry) (t : Cpu) : Prop where
  run : Run base s g t
  value : t.regs.rax = 0
  mem : t.mem = finalMemory base s g
  pc : t.rip = s.mem.readSize .q s.regs.rsp
  stack : t.regs.rsp = s.regs.rsp + 8#64
  ms : t.ms = none
  saved : kept t = kept s

theorem retAway (s : Cpu) {a : Val} (here : Span s.regs.rsp 8 a) : Span (wholeFrame s) 136 a := by
  rw [(spillLocations s).2.2] at here
  exact subspan (offset := 128) (size := 8) (by decide) here

theorem keptMid {base : Val} {s mid : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) : kept mid = kept s := by
  have fixed : kept mid = kept (invoke s) := by
    simp only [kept, Prod.mk.injEq]
    exact ⟨called.registers .rbx (by simp [Stream.X86_64.Preserved]), called.registers .rbp (by simp [Stream.X86_64.Preserved]),
      called.registers .r11 (by simp [Stream.X86_64.Preserved]), called.registers .r12 (by simp [Stream.X86_64.Preserved]),
      called.registers .r13 (by simp [Stream.X86_64.Preserved]), called.registers .r14 (by simp [Stream.X86_64.Preserved]),
      called.registers .r15 (by simp [Stream.X86_64.Preserved]), called.oracle, called.ambient⟩
  rw [fixed, invoke_staged e]
  rfl

theorem serial {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : ∃ t, Serial base s g t := by
  obtain ⟨mid, called⟩ := actualStream e
  obtain ⟨k, f⟩ := filters e called
  let a := effect 15 k
  let b := effect 16 a
  let d := effect 17 b
  let t := effect 18 d
  have img : HasImage base k.mem := by
    rw [f.memory]
    exact imageAgree (midAgree e called e.appFrame) e.wrapper
  have step15 : Step base k a (site base 15, [(true, s.regs.rdx, 8)]) := by
    refine retireAt (s := k) 15 img f.running f.pc (instructionEffect15 k f.running) ?_
    change (k.rip, [(true, k.regs.rdx + 0#64 + 0#64, 8)]) = _
    rw [f.pc, f.output, BitVec.add_zero, BitVec.add_zero]
  have after : a.mem = k.mem.writeSize .q s.regs.rdx (result s g) := by
    change k.mem.writeSize .q k.regs.rdx k.regs.rax = _
    rw [f.output, f.returnValue]
  have code : HasImage base a.mem := by
    rw [after]
    exact imageAgree (Agree.writeWord (fun _ _ => rfl)
      (fun p here hit => e.outputApp p hit here)) img
  have pcA : a.rip = site base 16 := by
    change k.rip + 3#64 = _
    rw [f.pc]
    exact stageNext base 15 16 _ rfl
  have pcB : b.rip = site base 17 := by
    change a.rip + 2#64 = _
    rw [pcA]
    exact stageNext base 16 17 _ rfl
  have pcD : d.rip = site base 18 := by
    change b.rip + 4#64 = _
    rw [pcB]
    exact stageNext base 17 18 _ rfl
  have step16 : Step base a b (site base 16, []) := by
    refine retireAt (s := a) 16 code f.running pcA (instructionEffect16 a f.running) ?_
    exact congrArg (fun p => (p, [])) pcA
  have step17 : Step base b d (site base 17, []) := by
    refine retireAt (s := b) 17 code f.running pcB (instructionEffect17 b f.running) ?_
    exact congrArg (fun p => (p, [])) pcB
  have sp : d.regs.rsp = s.regs.rsp := by
    change k.regs.rsp + 56 = _
    rw [f.stack, frame, BitVec.sub_add_cancel]
  have ret : d.mem.readSize .q d.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change a.mem.readSize .q d.regs.rsp = _
    rw [sp, after, f.memory, readWord_disjoint _ _ _ _
      (fun p h out => e.outputFrame p out (retAway s h))]
    exact (midSaved e called).2.2
  have step18 : Step base d t (site base 18, [(false, s.regs.rsp, 8)]) := by
    refine retireAt (s := d) 18 code f.running pcD
      (instructionEffect18 d f.running (by rw [ret]; exact e.returnPC)) ?_
    change (d.rip, [(false, d.regs.rsp, 8)]) = _
    rw [pcD, sp]
  have last : Retires base (finishTrace base s) k t :=
    .next step15 (.next step16 (.next step17 (.next step18 (.done _))))
  refine ⟨t, ?_, rfl, ?_, ret, congrArg (fun p => p + 8#64) sp, f.running, ?_⟩
  · rw [Run, trace, suffixSplit]
    exact (prefixSteps e).append (called.run.append ((resume e called).1.append (f.run.append last)))
  · change a.mem = _
    rw [after, f.memory, called.mem]
    rfl
  · exact f.preserves.trans (keptMid e called)

end Libp2p.AppStream.X86_64
