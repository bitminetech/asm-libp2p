import Proofs.RandomBelowRISCV64Bits
import Proofs.RandomBelowRISCV64Decode
import Proofs.RandomBelowRISCV64Jal
import Proofs.RandomBelowRISCV64Extra
import Proofs.RandomBlockGeometry

noncomputable section
namespace Libp2p.RandomBelow.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

open Crypto.ARM64.Imported (CellsOnRange allPerm_true_iff canExec_cells_eq)
variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}

set_option maxRecDepth 18000
set_option maxHeartbeats 850000

structure Text (b : Addr) (d : Relocation) (s : CPU) : Prop where
  span : b.toNat + 68 ≤ 2^64
  code : ∀ i : Nat, i < 68 → s.mem.read8 (b + word i) = (image d)[i]!.toBitVec
  wrapperAligned : b.toNat % 4 = 0
  wrapperRAM : RAMWindow b 68
  wrapperExec : s.mem.canExec b 68 = true
  drawAligned : (draw b d).toNat % 2 = 0

def TextFrame (b : Addr) (s t : CPU) := CellsOnRange t.mem s.mem b 68

theorem atByte (e : Text b d s) (h : TextFrame b s t) (off i : Nat) (hi : off + i < 68) :
    t.mem.read8 (b + word off + word i) = (image d)[off + i]!.toBitVec := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine Eq.trans ?_ (e.code _ hi)
  unfold Arm64.Memory.read8
  rw [h _ hi]

theorem atHalf (e : Text b d s) (h : TextFrame b s t) (off : Nat) (hi : off+2 ≤ 68) :
    t.mem.read16 (b + word off) = half d off := by
  unfold Arm64.Memory.read16 half
  rw [atByte e h _ 0 (by omega),atByte e h _ 1 (by omega)]
  rfl

theorem atWord (e : Text b d s) (h : TextFrame b s t) (off : Nat) (hi : off+4 ≤ 68) :
    t.mem.read32 (b + word off) = whole d off := by
  unfold Arm64.Memory.read32 whole half
  rw [atByte e h _ 0 (by omega),atByte e h _ 1 (by omega),
    atByte e h _ 2 (by omega),atByte e h _ 3 (by omega)]
  dsimp only
  rw [BitVec.append_assoc]
  rfl

theorem placedFetch (e : Text b d s) (h : TextFrame b s t)
    (k : Site) (ok : raw d k) (pc : t.pc = b + word k.offset) :
    ExactFetchPlacement t.mem t.pc ∧ instructionBits t.mem t.pc = k.encoding.fetchResult := by
  obtain ⟨even,fit,shape⟩ := ok
  have low := atHalf e h _ fit
  rw [← pc] at low
  have addr : t.pc.toNat = b.toNat + k.offset := by
    have span : b.toNat + 68 ≤ 2^64 := e.span
    rw [pc,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have base := e.wrapperAligned
  have bounds : k.offset + fetchFootprint t.mem t.pc ≤ 68 := by
    unfold fetchFootprint
    split
    · rename_i wide
      rw [low,Bool.or_eq_true] at wide
      rcases wide with aligned|tag
      · have four : t.pc.toNat % 4 = 0 := by
          simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at aligned
          have div : ((t.pc.toNat % 4 : Nat) : Int) = 0 := (Int.ofNat_tmod t.pc.toNat 4).trans aligned
          omega
        omega
      · cases enc : k.encoding <;> rw [enc] at shape
        · simp [shape.1] at tag
        · exact shape.1
    · exact fit
  have nonempty : 0 < fetchFootprint t.mem t.pc := by unfold fetchFootprint; split <;> decide
  refine ⟨⟨by omega, ?_,?_⟩,?_⟩
  · rw [pc] at bounds nonempty ⊢
    exact e.wrapperRAM.offset bounds nonempty
  · have ex : t.mem.canExec b 68 = true := (canExec_cells_eq _ _ _ _ h).trans e.wrapperExec
    rw [pc] at bounds ⊢
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp ex _ (by omega)
  · unfold instructionBits
    rw [low]
    cases enc : k.encoding <;> rw [enc] at shape
    · rw [shape.1,if_pos rfl,shape.2]; rfl
    · rw [shape.2.1,if_neg (by decide : ¬false = true), pc, atWord e h _ shape.1, shape.2.2]
      rfl

theorem decodeBits (site : Site) (n : Machine)
    (dec : site.encoding.decode.run n = .ok site.instr n) :
    decodeFetched n site.encoding.fetchResult = some (site.encoding.width,.ok site.instr n) := by
  cases enc : site.encoding <;> rw [enc] at dec <;>
    simp only [Encoding.fetchResult, Encoding.decode, Encoding.width, decodeFetched] at * <;> rw [dec]

theorem fetch_step {q : Layout} (e : Text b d s) (h : TextFrame b s t)
    (board : ScalarBoard n) (view : StateAgrees n t) (i : Nat) (hi : i < 24)
    (pc : t.pc = b + word (site d i).offset)
    (obs : accesses d i t = touches q i)
    (data : ∀ a ∈ touches q i, DataPlacement a ∧ a.permitted t.mem = true) :
    ∃ out, Fetched b d q i t n out := by
  obtain ⟨place,bits⟩ := placedFetch e h _ (bytesMatch d i hi) pc
  have fetch := board.fetch_exact view.regs.pc view.ram place
  have dec := decodeBits _ _ (decoded d n board i hi)
  rw [← bits] at dec
  have retireOk : RetiresTo n (site d i).encoding.width (site d i).instr (retire d i t) := by
    by_cases call : i = 4
    · subst i
      apply jal
      · exact view
      · exact board
      · rw [pc]
        exact e.drawAligned
    · by_cases lt : i = 14
      · subst i; exact compare_step n t view d
      by_cases sub : i = 17
      · subst i; exact subtract_step n t view d
      obtain ⟨form,valid⟩ := project d i hi call lt sub
      rw [retire,if_neg call,if_neg lt,if_neg sub]
      rw [accesses,if_neg (not_or_intro lt sub)] at obs
      exact projected_retires board view place.1 valid form
        (fun a ha => (data a (obs ▸ ha)).1) (fun a ha => (data a (obs ▸ ha)).2)
  obtain ⟨out,ran,agree,sys⟩ := retireOk
  exact ⟨out,hi,pc,place,bits,dec,obs,data,stepScalar_of_fetch fetch dec board.compressed ran,agree,sys⟩

theorem Segment.view {d : Relocation} {i first : Nat} {q : Layout}
    (run : Segment b d q first s m i t n) (v : StateAgrees m s) : StateAgrees n t := by
  cases run with
  | start => exact v
  | snoc _ h => exact h.agrees

theorem Segment.system {d : Relocation} {i first : Nat} {q : Layout}
    (run : Segment b d q first s m i t n) : SystemRegistersAgree m n := by
  induction run with
  | start => exact fun _ _ => rfl
  | snoc _ h ih => exact ih.trans h.system

theorem accessAt {p : Addr} {len : Nat} (area : RAMWindow p len)
    (align : p.toNat % 8 = 0) (k : Nat) (fit : k+8 ≤ len) (eight : k % 8 = 0) :
    RAMWindow (p + word k) 8 ∧ (p + word k).toNat % 8 = 0 := by
  refine ⟨area.offset fit (by decide),?_⟩
  have := area.noWrap
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.toNat + k < 2^64 by omega)]
  omega


end Libp2p.RandomBelow.RISCV64
