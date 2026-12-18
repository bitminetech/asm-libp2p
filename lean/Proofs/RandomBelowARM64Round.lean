import Proofs.RandomBelowARM64Steps
import Proofs.RandomBelowNumber
import Proofs.ShellSizeARM64Steps
import Proofs.VarintLengthARM64

namespace Libp2p.RandomBelow.ARM64
open Arm64 Crypto.ARM64.Imported
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

@[simp] theorem stableFlags (s : State) (p : PState) : returnStable (s.setPState p) = returnStable s := rfl
@[simp] theorem stablePC (s : State) (pc : Word) : returnStable (s.setPC pc) = returnStable s := rfl
@[simp] theorem nvPC (s : State) (pc : Word) : nonvolatile (s.setPC pc) = nonvolatile s := rfl

structure Inv (b x n : Word) (s t : State) (k : Nat) : Prop where
  pc : t.pc = b + (if k = 0 then 76 else 44)
  mem : t.mem = s.mem
  live : t.status = .Running
  stack : t.sp = s.sp
  ok : t.readReg64 .x0 = s.readReg64 .x0
  ptr : t.readReg64 .x1 = s.readReg64 .x1
  bits : t.readReg64 .x2 = pending x k
  bound : t.readReg64 .x3 = n
  rem : t.readReg64 .x4 = residue x n k
  left : t.readReg64 .x5 = word k
  nv : nonvolatile t = nonvolatile s
  abi : returnStable t = returnStable s

variable {b x n : Word} {d : Relocation} {q : Layout} {s t : State} {k : Nat}

theorem oneRound (h : Inv b x n s t (k+1)) (count : k < 64) (pos : 0 < n.toNat)
    (code : loaded b d s.mem) :
    ∃ u, Segment b d q 11 t 19 u ∧ Inv b x n s u k := by
  have pc : t.pc = b + 44 := by simpa using h.pc
  have down : word (k+1) - 1#64 = word k := by
    unfold word RandomBlock.word; rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have zero : word k = 0#64 ↔ k = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change k % 2^64 = 0 ↔ _
    omega
  have last : word (k+1) = 1#64 ↔ k = 0 := by
    rw [ ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change (k+1) % 2^64 = 1 ↔ k = 0
    omega
  have select (a n : Word) :
    (if ¬n.toNat ≤ a.toNat then a else a - n) = reduce a n := by
    simp only [reduce,BitVec.lt_def]
    split <;> split <;> first | rfl | omega
  have seg11 : Segment b d q 11 t 11 t := .start
  have f11 : Fetched b d q 11 t := fetch_step 11 (by decide) pc h.live (by rw [h.mem]; exact code) rfl
  let s12 := retire d 11 t
  have seg12 : Segment b d q 11 t 12 s12 := .snoc seg11 f11
  have e11 := effect11 d t
  have pc12 : s12.pc = b + 48 := by
    simp [s12,e11,pc,BitVec.add_assoc]
  have mem12 : s12.mem = s.mem := by
    simp [s12,e11,h.mem]
  have live12 : s12.status = .Running := by
    simp [s12,e11,h.live]
  have f12 : Fetched b d q 12 s12 := fetch_step 12 (by decide) pc12 live12 (by rw [mem12]; exact code) rfl
  let s13 := retire d 12 s12
  have seg13 : Segment b d q 11 t 13 s13 := .snoc seg12 f12
  have e12 := effect12 d s12
  have pc13 : s13.pc = b + 52 := by
    simp [s13,e12,pc12,BitVec.add_assoc]
  have mem13 : s13.mem = s.mem := by
    simp [s13,e12,mem12]
  have live13 : s13.status = .Running := by
    simp [s13,e12,live12]
  have f13 : Fetched b d q 13 s13 := fetch_step 13 (by decide) pc13 live13 (by rw [mem13]; exact code) rfl
  let s14 := retire d 13 s13
  have seg14 : Segment b d q 11 t 14 s14 := .snoc seg13 f13
  have e13 := effect13 d s13
  have pc14 : s14.pc = b + 56 := by
    simp [s14,e13,pc13,BitVec.add_assoc]
  have mem14 : s14.mem = s.mem := by
    simp [s14,e13,mem13]
  have live14 : s14.status = .Running := by
    simp [s14,e13,live13]
  have f14 : Fetched b d q 14 s14 := fetch_step 14 (by decide) pc14 live14 (by rw [mem14]; exact code) rfl
  let s15 := retire d 14 s14
  have seg15 : Segment b d q 11 t 15 s15 := .snoc seg14 f14
  have e14 := effect14 d s14
  have pc15 : s15.pc = b + 60 := by
    simp [s15,e14,pc14,BitVec.add_assoc]
  have mem15 : s15.mem = s.mem := by
    simp [s15,e14,mem14]
  have live15 : s15.status = .Running := by
    simp [s15,e14,live14]
  have f15 : Fetched b d q 15 s15 := fetch_step 15 (by decide) pc15 live15 (by rw [mem15]; exact code) rfl
  let s16 := retire d 15 s15
  have seg16 : Segment b d q 11 t 16 s16 := .snoc seg15 f15
  have e15 := effect15 d s15
  have pc16 : s16.pc = b + 64 := by
    simp [s16,e15,pc15,BitVec.add_assoc]
  have mem16 : s16.mem = s.mem := by
    simp [s16,e15,mem15]
  have live16 : s16.status = .Running := by
    simp [s16,e15,live15]
  have f16 : Fetched b d q 16 s16 := fetch_step 16 (by decide) pc16 live16 (by rw [mem16]; exact code) rfl
  let s17 := retire d 16 s16
  have seg17 : Segment b d q 11 t 17 s17 := .snoc seg16 f16
  have e16 := effect16 d s16
  have pc17 : s17.pc = b + 68 := by
    simp [s17,e16,pc16,BitVec.add_assoc]
  have mem17 : s17.mem = s.mem := by
    simp [s17,e16,mem16]
  have live17 : s17.status = .Running := by
    simp [s17,e16,live16]
  have f17 : Fetched b d q 17 s17 := fetch_step 17 (by decide) pc17 live17 (by rw [mem17]; exact code) rfl
  let s18 := retire d 17 s17
  have seg18 : Segment b d q 11 t 18 s18 := .snoc seg17 f17
  have e17 := effect17 d s17
  have pc18 : s18.pc = b + 72 := by
    simp [s18,e17,pc17,BitVec.add_assoc]
  have mem18 : s18.mem = s.mem := by
    simp [s18,e17,mem17]
  have live18 : s18.status = .Running := by
    simp [s18,e17,live17]
  have f18 : Fetched b d q 18 s18 := fetch_step 18 (by decide) pc18 live18 (by rw [mem18]; exact code) rfl
  let s19 := retire d 18 s18
  have seg19 : Segment b d q 11 t 19 s19 := .snoc seg18 f18
  have e18 := effect18 d s18
  refine ⟨s19,seg19,?_⟩
  have twice := pending_next x count
  have res := reduce_next x n pos count
  unfold incoming at res
  rw [BitVec.add_assoc] at res
  simp [reduce, BitVec.lt_def] at res
  by_cases lastBit : k = 0
  · have hb := eq_true lastBit
    constructor <;>
      simp [s12,e11,s13,e12,s14,e13,s15,e14,s16,e15,s17,e16,s18,e17,s19,e18,pc,h.mem,h.stack,h.ok,h.ptr,h.bits,h.bound,h.left,h.rem,h.nv,down,zero,twice,res,BitVec.add_assoc,h.live,h.abi,compare_carry,ShellSize.ARM64.compare_zero,last,select,
        Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,hb]
  · have hb := eq_false lastBit
    constructor <;>
      simp [s12,e11,s13,e12,s14,e13,s15,e14,s16,e15,s17,e16,s18,e17,s19,e18,pc,h.mem,h.stack,h.ok,h.ptr,h.bits,h.bound,h.left,h.rem,h.nv,down,zero,twice,res,BitVec.add_assoc,h.live,h.abi,compare_carry,ShellSize.ARM64.compare_zero,last,select,
        Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,hb]

end Libp2p.RandomBelow.ARM64
