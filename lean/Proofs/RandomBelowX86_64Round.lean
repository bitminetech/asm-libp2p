import Proofs.RandomBelowX86_64Steps
import Proofs.RandomBelowNumber
import X86.Theorems

namespace Libp2p.RandomBelow.X86_64
open X86
open Crypto.X86_64 (platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

private theorem carry (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem countdown (a : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a 1#64 f) = !(a - 1#64 == 0#64) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero]

private theorem mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

structure Inv (b x n : Word) (s t : Cpu) (k : Nat) : Prop where
  pc : t.rip = b + (if k = 0 then 75 else 43)
  mem : t.mem = s.mem
  live : t.ms = none
  stack : t.regs.rsp = s.regs.rsp
  ok : t.regs.rax = s.regs.rax
  ptr : t.regs.rsi = s.regs.rsi
  bits : t.regs.rdx = pending x k
  bound : t.regs.rcx = n
  rem : t.regs.r8 = residue x n k
  left : t.regs.r9 = word k
  nv : ∀ j : Fin 6, t.regs.get (savedReg j) = s.regs.get (savedReg j)
  abi : platformState t = platformState s

variable {b x n : Word} {d : Relocation} {q : Layout} {s t : Cpu} {k : Nat}

theorem oneRound (h : Inv b x n s t (k+1)) (count : k < 64) (pos : 0 < n.toNat)
    (code : codeAt b d s.mem) (back : canonical (b + 43#64) = true) :
    ∃ u, Segment b d q 9 t 19 u ∧ Inv b x n s u k := by
  have pc : t.rip = b + 43 := by simpa using h.pc
  have down : word (k+1) - 1#64 = word k := by
    unfold word RandomBlock.word; rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have zero : word k = 0#64 ↔ k = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change k % 2^64 = 0 ↔ _
    omega
  have select (a n : Word) :
    (if n.toNat ≤ a.toNat then a - n else a) = reduce a n := by
    simp only [reduce,BitVec.lt_def]
    split <;> split <;> first | rfl | omega
  have seg9 : Segment b d q 9 t 9 t := .start
  have f9 : Fetched b d q 9 t := fetch_step 9 (by decide) pc h.live (by rw [h.mem]; exact code) rfl
  let s10 := execute d 9 t
  have seg10 : Segment b d q 9 t 10 s10 := .snoc seg9 f9
  have e9 := effect9 d t h.live
  have pc10 : s10.rip = b + 46 := by
    simp [s10,e9,pc,BitVec.add_assoc,Cpu.setRip,shifted]
  have mem10 : s10.mem = s.mem := by
    simp [s10,e9,h.mem,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have live10 : s10.ms = none := by
    simp [s10,e9,h.live,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have f10 : Fetched b d q 10 s10 := fetch_step 10 (by decide) pc10 live10 (by rw [mem10]; exact code) rfl
  let s11 := execute d 10 s10
  have seg11 : Segment b d q 9 t 11 s11 := .snoc seg10 f10
  have e10 := effect10 d s10 live10
  have pc11 : s11.rip = b + 50 := by
    simp [s11,e10,pc10,BitVec.add_assoc,Cpu.setRip,shifted]
  have mem11 : s11.mem = s.mem := by
    simp [s11,e10,mem10,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have live11 : s11.ms = none := by
    simp [s11,e10,live10,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have f11 : Fetched b d q 11 s11 := fetch_step 11 (by decide) pc11 live11 (by rw [mem11]; exact code) rfl
  let s12 := execute d 11 s11
  have seg12 : Segment b d q 9 t 12 s12 := .snoc seg11 f11
  have e11 := effect11 d s11 live11
  have pc12 : s12.rip = b + 53 := by
    simp [s12,e11,pc11,BitVec.add_assoc,Cpu.setRip,shifted]
  have mem12 : s12.mem = s.mem := by
    simp [s12,e11,mem11,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have live12 : s12.ms = none := by
    simp [s12,e11,live11,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have f12 : Fetched b d q 12 s12 := fetch_step 12 (by decide) pc12 live12 (by rw [mem12]; exact code) rfl
  let s13 := execute d 12 s12
  have seg13 : Segment b d q 9 t 13 s13 := .snoc seg12 f12
  have e12 := effect12 d s12 live12
  have pc13 : s13.rip = b + 56 := by
    simp [s13,e12,pc12,BitVec.add_assoc,Cpu.setRip,shifted]
  have mem13 : s13.mem = s.mem := by
    simp [s13,e12,mem12,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have live13 : s13.ms = none := by
    simp [s13,e12,live12,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have f13 : Fetched b d q 13 s13 := fetch_step 13 (by decide) pc13 live13 (by rw [mem13]; exact code) rfl
  let s14 := execute d 13 s13
  have seg14 : Segment b d q 9 t 14 s14 := .snoc seg13 f13
  have e13 := effect13 d s13 live13
  have pc14 : s14.rip = b + 59 := by
    simp [s14,e13,pc13,BitVec.add_assoc,Cpu.setRip,shifted]
  have mem14 : s14.mem = s.mem := by
    simp [s14,e13,mem13,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have live14 : s14.ms = none := by
    simp [s14,e13,live13,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have f14 : Fetched b d q 14 s14 := fetch_step 14 (by decide) pc14 live14 (by rw [mem14]; exact code) rfl
  let s15 := execute d 14 s14
  have seg15 : Segment b d q 9 t 15 s15 := .snoc seg14 f14
  have e14 := effect14 d s14 live14
  have pc15 : s15.rip = b + 62 := by
    simp [s15,e14,pc14,BitVec.add_assoc,Cpu.setRip,shifted]
  have mem15 : s15.mem = s.mem := by
    simp [s15,e14,mem14,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have live15 : s15.ms = none := by
    simp [s15,e14,live14,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have f15 : Fetched b d q 15 s15 := fetch_step 15 (by decide) pc15 live15 (by rw [mem15]; exact code) rfl
  let s16 := execute d 15 s15
  have seg16 : Segment b d q 9 t 16 s16 := .snoc seg15 f15
  have e15 := effect15 d s15 live15
  have pc16 : s16.rip = b + 65 := by
    simp [s16,e15,pc15,BitVec.add_assoc,Cpu.setRip,shifted]
  have mem16 : s16.mem = s.mem := by
    simp [s16,e15,mem15,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have live16 : s16.ms = none := by
    simp [s16,e15,live15,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have f16 : Fetched b d q 16 s16 := fetch_step 16 (by decide) pc16 live16 (by rw [mem16]; exact code) rfl
  let s17 := execute d 16 s16
  have seg17 : Segment b d q 9 t 17 s17 := .snoc seg16 f16
  have e16 := effect16 d s16 live16
  have pc17 : s17.rip = b + 69 := by
    simp [s17,e16,pc16,BitVec.add_assoc,Cpu.setRip,shifted]
  have mem17 : s17.mem = s.mem := by
    simp [s17,e16,mem16,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have live17 : s17.ms = none := by
    simp [s17,e16,live16,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have f17 : Fetched b d q 17 s17 := fetch_step 17 (by decide) pc17 live17 (by rw [mem17]; exact code) rfl
  let s18 := execute d 17 s17
  have seg18 : Segment b d q 9 t 18 s18 := .snoc seg17 f17
  have e17 := effect17 d s17 live17
  have pc18 : s18.rip = b + 73 := by
    simp [s18,e17,pc17,BitVec.add_assoc,Cpu.setRip,shifted]
  have mem18 : s18.mem = s.mem := by
    simp [s18,e17,mem17,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have live18 : s18.ms = none := by
    simp [s18,e17,live17,Cpu.setRip,Cpu.setReg,Cpu.setFlags,shifted]
  have f18 : Fetched b d q 18 s18 := fetch_step 18 (by decide) pc18 live18 (by rw [mem18]; exact code) rfl
  let s19 := execute d 18 s18
  have seg19 : Segment b d q 9 t 19 s19 := .snoc seg18 f18
  have e18 := effect18 d s18 live18
  refine ⟨s19,seg19,?_⟩
  have twice := pending_next x count
  have res := reduce_next x n pos count
  unfold incoming at res
  rw [BitVec.add_assoc] at res
  simp [reduce, BitVec.lt_def, ← Nat.not_le] at res
  by_cases lastBit : k = 0
  · have hb := eq_true lastBit
    constructor <;>
      simp [s10,e9,s11,e10,s12,e11,s13,e12,s14,e13,s15,e14,s16,e15,s17,e16,s18,e17,s19,e18,pc,h.mem,h.stack,h.ok,h.ptr,h.bits,h.bound,h.left,h.rem,h.nv,down,zero,twice,res,BitVec.add_assoc,h.live,shifted,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
        Value.writeView,Value.trunc,Size.mask,Regs.set,Regs.get,mask,back,carry,countdown,select,hb] <;> first | exact h.abi | (intro jj; refine Eq.trans ?_ (h.nv jj); interval_cases jj <;> rfl) | skip
  · have hb := eq_false lastBit
    constructor <;>
      simp [s10,e9,s11,e10,s12,e11,s13,e12,s14,e13,s15,e14,s16,e15,s17,e16,s18,e17,s19,e18,pc,h.mem,h.stack,h.ok,h.ptr,h.bits,h.bound,h.left,h.rem,h.nv,down,zero,twice,res,BitVec.add_assoc,h.live,shifted,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
        Value.writeView,Value.trunc,Size.mask,Regs.set,Regs.get,mask,back,carry,countdown,select,hb] <;> first | exact h.abi | (intro jj; refine Eq.trans ?_ (h.nv jj); interval_cases jj <;> rfl) | skip

end Libp2p.RandomBelow.X86_64
