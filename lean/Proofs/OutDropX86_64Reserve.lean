import Proofs.OutDropX86_64Setup

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem append {base : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Retires base xs s t) (k : Retires base ys t u) :
    Retires base (xs ++ ys) s u := by
  induction h with
  | done => exact k
  | next h _ ih => exact .next h (ih k)

theorem imageAgree {base : Val} {m n : Mem} (agreement : Agree m n base image.length)
    (loaded : HasImage base n) : HasImage base m := by
  unfold HasImage memoryImage at *
  rw [← loaded]
  apply List.map_congr_left
  intro i member
  exact congrArg UInt8.ofBitVec (agreement _ ⟨i, List.mem_range.mp member, rfl⟩)

theorem wrapperStep {base : Val} {s t : Cpu} {event : Observation} (i : Fin 29)
    (loaded : HasImage base s.mem) (running : s.ms = none) (pc : s.rip = site base i.val)
    (after : step instructions[i.val]! s = t)
    (obs : observe s instructions[i.val]! = event) : Step base s t event := by
  subst t event
  exact atSite i loaded running pc

def prepared (base : Val) (s : Cpu) (i : Nat) : Cpu :=
  let n := s.mem.readSize .q (input s)
  let l := s.mem.readSize .q (state s)
  { s with
    rip := site base i
    flags := Flags.sub .q l n s.flags
    mem := (savedWords.take (i-8)).foldl (writeSlot s) s.mem
    regs := { s.regs with
      rsp := slot s 1
      r8 := n
      r9 := BitVec.ofNat 64 (length s - count s)
      rdi := if 19 ≤ i then slot s 1 else input s
      rsi := if 18 ≤ i then slot s 7 else state s
      rdx := if 17 ≤ i then state s + 8#64 else s.regs.rdx } }

theorem preparedImage {base : Val} {s : Cpu} (e : Entry base s) (i : Nat) :
    HasImage base (prepared base s i).mem :=
  imageAgree (foldAgree s s.mem (savedWords.take (i-8)) e.wrapperFrame) e.wrapperImage

theorem slot_one (s : Cpu) : s.regs.rsp - 72#64 = slot s 1 := by
  simp only [slot, frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem sub_word {s : Cpu} (valid : accepts (length s) (count s)) :
    s.mem.readSize .q (state s) - s.mem.readSize .q (input s) =
      BitVec.ofNat 64 (length s - count s) := by
  have ok : s.mem.readSize .q (input s) ≤ s.mem.readSize .q (state s) := valid.1
  unfold length count
  rw [← BitVec.toNat_sub_of_le ok, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem replaceContext (s t : Cpu) (regs : Regs) (pc : Val)
    (hr : t.regs = regs) (hm : t.mem = s.mem) (hl : t.ms = s.ms)
    (hc : context t = context s) (hp : t.rip = pc) :
    t = { s with regs, rip := pc, flags := {t.flags with df := s.flags.df} } := by
  cases s
  cases t
  simp only [context, Prod.mk.injEq] at hc
  simp only at hr hm hl hp
  simp only [Cpu.mk.injEq]
  exact ⟨hr, hp, by rw [← hc.1], hm, hc.2.1, hc.2.2.1, hc.2.2.2.1,
    hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2, hl⟩

theorem reserve {base : Val} {s t : Cpu} (e : Entry base s)
    (valid : accepts (length s) (count s))
    (regs : t.regs = {s.regs with r8 := s.mem.readSize .q (input s), r9 := s.mem.readSize .q (state s)})
    (mem : t.mem = s.mem) (live : t.ms = none) (ctx : context t = context s)
    (pc : t.rip = site base 6) :
    Retires base ([6,7].map (wrapperEvent base s)) t (prepared base s 8) := by
  let u := effect 6 t
  have code : HasImage base t.mem := mem.symm ▸ e.wrapperImage
  have first : Step base t u (wrapperEvent base s 6) := by
    apply wrapperStep 6 code live pc (instructionEffect6 t live)
    change (⟨t.rip, 4, none, none⟩ : Observation) = _
    rw [pc]
    rfl
  have next : u.rip = site base 7 := by
    change t.rip + 4 = _
    rw [pc, site, BitVec.add_assoc]
    rfl
  refine .next first (.next (wrapperStep 7 code live next (instructionEffect7 u live) ?_) ?_)
  · change (⟨u.rip, 3, none, none⟩ : Observation) = _
    rw [next]
    rfl
  · suffices effect 7 u = prepared base s 8 by rw [this]; exact .done _
    dsimp only [u]
    rw [replaceContext s t _ _ regs mem (live.trans e.running.symm) ctx pc]
    simp [effect, prepared, Cpu.setReg, Cpu.setFlags, Regs.set, Cpu.setRip, Value.writeView,
      sub_word valid, slot_one, site, offsets, BitVec.add_assoc]
    <;> rfl

end Libp2p.OutDrop.X86_64
