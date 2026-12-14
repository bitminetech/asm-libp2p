import Proofs.IdxAddX86_64Segments
import Proofs.IdxAddReduction

namespace Libp2p.IdxAdd.X86_64
open X86
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

def roundSites : List Nat := [5,6,7,8,9,10,11,12,13]

def roundsSites : Nat → List Nat
  | 0 => []
  | n+1 => roundSites ++ roundsSites n

structure Partial (base : Val) (s : Cpu) (q : Request) (t : Cpu) (x : Val) (r n : Nat) : Prop where
  pc : t.rip = base + (if n = 0 then 47#64 else 18#64)
  live : t.ms = none
  mem : t.mem = s.mem
  index : t.regs.rdi = s.regs.rdi
  slots : t.regs.rsi = BitVec.ofNat 64 q.slots
  entry : t.regs.r8 = BitVec.ofNat 64 q.entry
  hash : t.regs.rax = x
  rem : t.regs.rdx = BitVec.ofNat 64 r
  remaining : t.regs.rcx = BitVec.ofNat 64 n
  stack : t.regs.rsp = s.regs.rsp

private theorem carry (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem countdown (a : Val) (f : Flags) :
    Cc.eval .ne (Flags.dec .q a f) = !(a - 1#64 == 0#64) := by
  simp [Cc.eval, Flags.dec, Flags.fromResult, Flags.subResult, Value.isZero]

private theorem combine (x : Val) (r : Nat) :
    (x >>> (63 : Nat)) + BitVec.ofNat 64 r * 2#64 = BitVec.ofNat 64 (incoming x r) := by
  rw [← incoming_word, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

private theorem back : 47#64 + backDelta = 18#64 := by decide +kernel

private theorem one_round {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {cells : Cells} {x : Val} {r n : Nat}
    (entry : Boundary rights base s q cells) (inv : Partial base s q t x r (n+1))
    (bound : r < q.slots) (left : n < 64) :
    Located rights base t roundSites ∧
    Partial base s q (roll t roundSites) (x+x) (reduceStep q.slots x r) n ∧
    eventPath t roundSites = roundTrace base := by
  have down : BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have zeroCount : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change n % 2^64 = 0 ↔ _
    omega
  have word := reduce_word x bound entry.valid.slotsFit
  simp only [BitVec.toNat_ofNat] at word
  change (if q.slots % 18446744073709551616 ≤ incoming x r % 18446744073709551616 then _ else _) = _ at word
  refine ⟨?_, ?_, ?_⟩
  · simp [roundSites, Located, stepEffectWith, shiftRight, permits, offsets, inv.pc, inv.live,
      inv.mem, entry.codeImage, Cpu.setReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, BitVec.add_assoc]
  · constructor <;> by_cases h : n = 0 <;>
      simp [roundSites, roll, stepEffectWith, shiftRight, branch, Cpu.setReg, Cpu.undefBit, Cpu.setFlags,
        Cpu.setRip, Regs.set, Value.writeView, inv.pc, inv.live, inv.mem, inv.index, inv.slots, inv.entry,
        inv.hash, inv.rem, inv.remaining, inv.stack, countdown, down, zeroCount, carry, combine, word,
        BitVec.add_assoc, back, entry.branches.round, h]
  · simp [roundSites, eventPath, observationAt, stepEffectWith, shiftRight, Cpu.setReg, Cpu.undefBit,
      Cpu.setFlags, Cpu.setRip, inv.pc, BitVec.add_assoc, plain, roundTrace, instructions, sites]

theorem rounds {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {cells : Cells} {x : Val} {r n : Nat}
    (entry : Boundary rights base s q cells) (inv : Partial base s q t x r n)
    (bound : r < q.slots) (left : n ≤ 64) :
    Located rights base t (roundsSites n) ∧
    (∃ y, Partial base s q (roll t (roundsSites n)) y (reduce q.slots x r n) 0) ∧
    eventPath t (roundsSites n) = roundsTrace base n := by
  induction n generalizing t x r with
  | zero => exact ⟨trivial, ⟨x,inv⟩, rfl⟩
  | succ n ih =>
    obtain ⟨loc, after, trace⟩ := one_round entry inv bound left
    obtain ⟨tail, finish, rest⟩ := ih after (reduced_lt x bound) (by omega)
    rw [roundsSites, roll_append, eventPath_append, roundsTrace, trace, rest, reduce]
    exact ⟨loc.append tail, finish, rfl⟩

end Libp2p.IdxAdd.X86_64
