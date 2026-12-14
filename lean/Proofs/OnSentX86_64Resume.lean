import Proofs.OnSentX86_64Arithmetic
import Proofs.OnSentX86_64Steps

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

variable {base : Val} {s t v : Cpu} {extent : Nat} {g : Conn.Geometry}

def kept (s : Cpu) :=
  (s.regs.rbx, s.regs.rbp, s.regs.rdi, s.regs.r11, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15,
    s.oracle.bits, ambient s)

theorem afterCall (e : Entry base s extent g) (r : ReturnedLookup base s t g) :
    kept t = kept s := by
  have before : kept (calleeEntryState base s) = kept s := by
    unfold calleeEntryState
    rw [instructionEffect0 s e.running]
    rfl
  refine Eq.trans ?_ before
  simp only [kept, Prod.mk.injEq]
  exact ⟨r.kept.2.2 .rbx (by simp [Conn.X86_64.Preserved]),
    r.kept.2.2 .rbp (by simp [Conn.X86_64.Preserved]),
    r.kept.2.2 .rdi (by simp [Conn.X86_64.Preserved]),
    r.kept.2.2 .r11 (by simp [Conn.X86_64.Preserved]),
    r.kept.2.2 .r12 (by simp [Conn.X86_64.Preserved]),
    r.kept.2.2 .r13 (by simp [Conn.X86_64.Preserved]),
    r.kept.2.2 .r14 (by simp [Conn.X86_64.Preserved]),
    r.kept.2.2 .r15 (by simp [Conn.X86_64.Preserved]), r.kept.1, r.kept.2.1⟩

theorem decision_kept (r : ReturnedLookup base s t g) : kept (select t) = kept t := by
  unfold select
  rw [instructionEffect6 _ r.live, instructionEffect7 (effect 6 t) r.live,
    instructionEffect8 (effect 7 (effect 6 t)) r.live]
  change kept (branch _ .e 42) = _
  unfold branch Cpu.setRipChecked
  split
  · split
    · rfl
    · simp only [Cpu.halt, show (effect 7 (effect 6 t)).ms = none from r.live]
      rfl
  · rfl

theorem returnedData (r : ReturnedLookup base s t g)
    {p : Val} (apart : Disjoint p 8 (extentStack s) 136) :
    t.mem.readSize .q p = s.mem.readSize .q p := by
  rw [r.mem]
  have sep : Disjoint p 8 (Conn.X86_64.privateStack (calleeEntryState base s)) 72 := by
    rw [lookupStack]
    exact fun x dat h => apart x dat (narrowStack s h)
  have out : Disjoint p 8 (stackWord s 48) 8 :=
    fun x dat h => apart x dat (wordInStack s (by decide) h)
  exact (returnedAgree sep out).readWord.trans (spills_agree base s apart).readWord

def changed (s : Cpu) (g : Conn.Geometry) : Option Change :=
  reference (request s g) (wordsAt s)

def hitEvents (base : Val) (s : Cpu) (off : Nat) : List Event :=
  [(site base 9, [(false, stackWord s 32, 8)]),
   (site base 10, [(false, stackWord s 40, 8)]),
   (site base 11, [(false, stateWord s off, 8)]),
   (site base 12, [(false, s.regs.rsi + 24#64, 8)]),
   (site base 13, []), (site base 14, []), (site base 15, []),
   (site base 16, [(true, stateWord s off, 8)]),
   (site base 17, []), (site base 18, [])]

def bodyEvents (base : Val) (s : Cpu) (g : Conn.Geometry) : List Event :=
  match changed s g with
  | none => [(site base 19, [])]
  | some update => hitEvents base s update.address

structure Ready (base : Val) (s : Cpu) (g : Conn.Geometry) (v : Cpu) : Prop where
  pc : v.rip = site base 20
  sp : v.regs.rsp = frame s
  live : v.ms = none
  mem : v.mem = finalMemory base s g
  caller : v.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
  image : HasImage base v.mem
  value : v.regs.rax = status (changed s g)
  saved : kept v = kept s

theorem miss (e : Entry base s extent g) (r : ReturnedLookup base s t g) (zero : lookupOffset s g = 0) :
    ∃ v, Retires base (bodyEvents base s g) (select t) v ∧ Ready base s g v := by
  obtain ⟨_, pc, run, mem, sp, _⟩ := decision e r
  rw [if_pos zero] at pc
  have failed : changed s g = none := (reference_miss zero).1
  let v := effect 19 (select t)
  have img : HasImage base (select t).mem := mem.symm ▸ r.image
  have edge : Step base (select t) v (site base 19, []) := by
    refine wrapper_step 19 img run pc (instructionEffect19 _ run) ?_
    exact congrArg (fun p => (p, [])) pc
  refine ⟨v, ?_, ?_, sp, run, ?_, mem.symm ▸ r.caller, img, ?_, ?_⟩
  · rw [bodyEvents, failed]
    exact .next edge (.done _)
  · change (select t).rip + 5 = _
    rw [pc]
    simp [site, offsets, BitVec.add_assoc]
  · unfold changed at failed
    rw [finalMemory, failed]
    exact mem.trans r.mem
  · rw [failed]
    rfl
  · exact (decision_kept r).trans (afterCall e r)

end Libp2p.OnSent.X86_64
