import Proofs.AppStreamX86_64Steps
import Proofs.StreamX86_64Memory

namespace Libp2p.AppStream.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

variable [Placement] [Stream.X86_64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000

def pushed (s : Cpu) : Val := frame s - 8

def spills (s : Cpu) : Mem :=
  (s.mem.writeSize .q (frame s + 32) s.regs.rdi).writeSize .q (frame s + 40) s.regs.rdx

def opened (_base : Val) (s : Cpu) (pc : Val) : Cpu :=
  { s with
    regs := s.regs.set .rsp (frame s)
    flags := Flags.sub .q s.regs.rsp 56 s.flags
    rip := pc }

def staged (base : Val) (s : Cpu) (i : Nat) : Cpu :=
  match i with
  | 0 => s
  | 1 => opened base s (site base 1)
  | 2 => { opened base s (site base 2) with mem := s.mem.writeSize .q (frame s + 32) s.regs.rdi }
  | 3 => { opened base s (site base 3) with mem := spills s }
  | 4 => { opened base s (site base 4) with
      mem := spills s
      regs := (s.regs.set .rsp (frame s)).set .rdx (resultSlot s) }
  | _ => { opened base s (leaf base) with
      regs := ((s.regs.set .rsp (frame s)).set .rdx (resultSlot s)).set .rsp (pushed s)
      mem := (spills s).writeSize .q (pushed s) (site base 5) }

omit [Placement] [Stream.X86_64.Placement] in
theorem pushed_offset (s : Cpu) : pushed s = s.regs.rsp - 64#64 := by
  rw [pushed, frame, BitVec.sub_sub]
  rfl

omit [Placement] [Stream.X86_64.Placement] in
theorem frame_offset (s : Cpu) : frame s = wholeFrame s + 72#64 := by
  simp only [wholeFrame, frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

omit [Placement] [Stream.X86_64.Placement] in
theorem push_offset (s : Cpu) : pushed s = wholeFrame s + 64#64 := by
  simp only [pushed_offset, wholeFrame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

omit [Stream.X86_64.Placement] in
theorem imageAgree {base : Val} {m n : Mem} (agree : Agree m n base image.length)
    (loaded : HasImage base n) : HasImage base m := by
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i member
  rw [agree _ ⟨i, List.mem_range.mp member, rfl⟩]

omit [Placement] [Stream.X86_64.Placement] in
theorem spillApart (s : Cpu) {p : Val} {n : Nat} (whole : Disjoint p n (wholeFrame s) 136)
    {k : Nat} (fits : 72 + k + 8 ≤ 136) :
    Disjoint p n (frame s + BitVec.ofNat 64 k) 8 := by
  rw [frame_offset, BitVec.add_assoc, ← show BitVec.ofNat 64 (72 + k) = 72#64 + BitVec.ofNat 64 k from BitVec.ofNat_add _ _]
  exact fun a hp hs => whole a hp (subspan fits hs)

omit [Placement] [Stream.X86_64.Placement] in
theorem pushedApart (s : Cpu) {p : Val} {n : Nat} (whole : Disjoint p n (wholeFrame s) 136) :
    Disjoint p n (pushed s) 8 := by
  rw [push_offset]
  exact fun a hp hs => whole a hp (subspan (offset := 64) (size := 8) (by decide) hs)

omit [Stream.X86_64.Placement] in
theorem stagedMemoryAgree {base : Val} {s : Cpu} {p : Val} {n : Nat}
    (whole : Disjoint p n (wholeFrame s) 136) :
    Agree (staged base s 5).mem s.mem p n := by
  change Agree ((spills s).writeSize .q (pushed s) (site base 5)) s.mem p n
  exact Agree.writeWord
    (Agree.writeWord (Agree.writeWord (fun _ _ => rfl) (spillApart s whole (k := 32) (by decide)))
      (spillApart s whole (k := 40) (by decide))) (pushedApart s whole)

omit [Placement] [Stream.X86_64.Placement] in
theorem stageNext (base : Val) (i j : Nat) (n : Val)
    (offsetsFit : BitVec.ofNat 64 offsets[i]! + n = BitVec.ofNat 64 offsets[j]!) :
    site base i + n = site base j := by rw [site, site, BitVec.add_assoc, offsetsFit]

theorem stage0 {base : Val} {s : Cpu} (run : s.ms = none) (pc : s.rip = base) :
    X86.step instructions[0]! s = staged base s 1 := by
  rw [instructionEffect0 s run]
  have next : s.rip + 4#64 = site base 1 := by rw [pc]; rfl
  change {s with
    flags := Flags.sub .q s.regs.rsp 56 s.flags
    regs := s.regs.set .rsp (frame s)
    rip := s.rip + 4#64 } = _
  rw [next]
  rfl

theorem stage1 (base : Val) (s : Cpu) (run : s.ms = none) :
    X86.step instructions[1]! (staged base s 1) = staged base s 2 := by
  have next := stageNext base 1 2 5 (by decide +kernel)
  rw [instructionEffect1 (staged base s 1) run]
  change {staged base s 1 with
    mem := s.mem.writeSize .q (frame s + 32) s.regs.rdi
    rip := site base 1 + 5#64 } = _
  have eq : site base 1 + 5#64 = site base 2 := next
  rw [eq]
  rfl

theorem stage2 (base : Val) (s : Cpu) (run : s.ms = none) :
    X86.step instructions[2]! (staged base s 2) = staged base s 3 := by
  have next := stageNext base 2 3 5 (by decide +kernel)
  rw [instructionEffect2 (staged base s 2) run]
  change {staged base s 2 with mem := spills s, rip := site base 2 + 5#64 } = _
  have eq : site base 2 + 5#64 = site base 3 := next
  rw [eq]
  rfl

theorem stage3 (base : Val) (s : Cpu) (run : s.ms = none) :
    X86.step instructions[3]! (staged base s 3) = staged base s 4 := by
  have next := stageNext base 3 4 5 (by decide +kernel)
  rw [instructionEffect3 (staged base s 3) run]
  change {staged base s 3 with
    regs := (s.regs.set .rsp (frame s)).set .rdx (resultSlot s)
    rip := site base 3 + 5#64 } = _
  have eq : site base 3 + 5#64 = site base 4 := next
  rw [eq]
  rfl

theorem stage4 (base : Val) (s : Cpu) (run : s.ms = none) (callable : canonical (leaf base) = true) :
    X86.step instructions[4]! (staged base s 4) = staged base s 5 := by
  have next := stageNext base 4 5 5 (by decide +kernel)
  have target : site base 4 + 5#64 + callDelta = leaf base := by
    have n : site base 4 + 5#64 = site base 5 := next
    rw [n]
    exact call_target _
  have checked : canonical ((staged base s 4).rip + (5#64 + callDelta)) = true := by
    rw [← BitVec.add_assoc]
    change canonical (site base 4 + 5#64 + callDelta) = _
    rw [target]
    exact callable
  rw [instructionEffect4 (staged base s 4) run checked]
  change {staged base s 4 with
    regs := ((s.regs.set .rsp (frame s)).set .rdx (resultSlot s)).set .rsp (pushed s)
    mem := (spills s).writeSize .q (pushed s) (site base 4 + 5#64)
    rip := site base 4 + 5#64 + callDelta } = _
  have saved : site base 4 + 5#64 = site base 5 := next
  rw [target, saved]
  rfl

theorem invoke_staged {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : invoke s = staged base s 5 := by
  change step instructions[4]! (step instructions[3]! (step instructions[2]!
    (step instructions[1]! (step instructions[0]! s)))) = _
  rw [stage0 e.running e.entryPC, stage1 _ _ e.running, stage2 _ _ e.running, stage3 _ _ e.running,
    stage4 _ _ e.running e.streamPC]

theorem Retires.append {base : Val} {before after : List Access} {s t u : Cpu}
    (first : Retires base before s t) (last : Retires base after t u) :
    Retires base (before ++ after) s u := by
  induction first with
  | done => exact last
  | next edge _ ih => exact .next edge (ih last)

theorem prefixSteps {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : Retires base (prefixTrace base s) s (invoke s) := by
  rw [invoke_staged e]
  let a := staged base s 1
  let b := staged base s 2
  let c := staged base s 3
  let d := staged base s 4
  have pc0 : s.rip = site base 0 := by
    change s.rip = base + 0#64
    rw [BitVec.add_zero]
    exact e.entryPC
  have agree1 : Agree b.mem s.mem base image.length :=
    Agree.writeWord (fun _ _ => rfl) (spillApart s e.appFrame (k := 32) (by decide))
  have agree2 : Agree c.mem s.mem base image.length :=
    Agree.writeWord agree1 (spillApart s e.appFrame (k := 40) (by decide))
  have pc1 : a.rip = site base 1 := rfl
  have pc2 : b.rip = site base 2 := rfl
  have pc3 : c.rip = site base 3 := rfl
  have pc4 : d.rip = site base 4 := rfl
  have step0 : Step base s a (site base 0, []) := by
    refine retireAt 0 e.wrapper e.running pc0 (stage0 e.running e.entryPC) ?_
    change (s.rip, []) = _
    rw [pc0]
  have step1 : Step base a b (site base 1, [(true, frame s + 32, 8)]) := by
    refine retireAt (s := a) 1 e.wrapper e.running pc1 (stage1 base s e.running) ?_
    change (site base 1, [(true, frame s + 0#64 + 32#64, 8)]) = _
    rw [BitVec.add_zero]
    rfl
  have step2 : Step base b c (site base 2, [(true, frame s + 40, 8)]) := by
    refine retireAt (s := b) 2 (imageAgree agree1 e.wrapper) e.running pc2 (stage2 base s e.running) ?_
    change (site base 2, [(true, frame s + 0#64 + 40#64, 8)]) = _
    rw [BitVec.add_zero]
    rfl
  have step3 : Step base c d (site base 3, []) :=
    retireAt (s := c) 3 (imageAgree agree2 e.wrapper) e.running pc3 (stage3 base s e.running) rfl
  have step4 : Step base d (staged base s 5) (site base 4, [(true, frame s - 8, 8)]) :=
    retireAt (s := d) 4 (imageAgree agree2 e.wrapper) e.running pc4 (stage4 base s e.running e.streamPC) rfl
  exact .next step0 (.next step1 (.next step2 (.next step3 (.next step4 (.done _)))))

end Libp2p.AppStream.X86_64
