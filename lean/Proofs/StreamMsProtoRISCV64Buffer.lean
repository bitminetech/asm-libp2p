import Proofs.MsProtoPutRISCV64Equal
import Proofs.StreamMsProtoRISCV64Calls
noncomputable section
namespace Libp2p.StreamMsProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open StreamQueue (Bytes Clear)

open MsProtoPut.RISCV64 (writeByte)
theorem distinct (e : Boundary c p s) {i j : Nat} (hi : i < 144) (hj : j < 144)
    (h : p.physical (c.buf+word i) = p.physical (c.buf+word j)) : i = j := by
  have eq := e.injective _ _ (.inl (.inr ⟨i,hi,rfl⟩)) (.inl (.inr ⟨j,hj,rfl⟩)) h
  have n := congrArg BitVec.toNat (show word i = word j by change c.buf + word i = c.buf + word j at eq; bv_omega)
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at n
  exact n

theorem byteWrite (m : Machine) (p : Mapping) (a b : Word) (v : Byte) :
    (p.view (writeByte p m a v)).byteAt b =
      if p.physical a = p.physical b then v else (p.view m).byteAt b := by
  change ((m.mem.insert (p.physical a).toNat v)[(p.physical b).toNat]?).getD 0 =
    if p.physical a = p.physical b then v else (m.mem[(p.physical b).toNat]?).getD 0
  simp only [Std.ExtHashMap.getElem?_insert,beq_iff_eq,BitVec.toNat_inj]
  split <;> rfl

def buffer (e : Boundary c p s) : Buffer Machine c.buf where
  load := loadWord p
  get := fun t => (p.view t).byteAt
  store := storeWord p
  put := writeByte p
  wordSelf := fun m v => mapped_saved_word p m _ v (e.contiguous _ (.inr (.inr (.inr (.inr (.inr rfl))))))
  byteKeep := by
    intro m v j lo hi
    apply (writeFrame (v:=v) (a:=c.buf) e (.inr (.inr (.inr (.inr (.inr rfl))))) m).byteEq
    rintro ⟨_,⟨i,lt,rfl⟩,eq⟩
    have := distinct e hi (by omega : i < 144) eq
    omega
  wordKeep := by
    intro m i v lo hi
    apply mapped_equal 8
    intro j lt
    exact (byteWrite _ _ _ _ _).trans (if_neg (fun eq => by
      have := distinct e hi (by omega : j < 144) eq
      omega))
  byteStep := by
    intro m i v j _ hi _ hj
    rw [byteWrite]
    by_cases ij : i = j
    · subst j; simp
    · rw [if_neg ij,if_neg (fun eq => ij (distinct e hi hj eq))]

theorem fillEq (p : Mapping) (q : MsProtoPut.Request) (a : Word) (i n : Nat) (eq : t.mem = u.mem) :
    (MsProtoPut.fill q (writeByte p) a i t n).mem = (MsProtoPut.fill q (writeByte p) a i u n).mem := by
  induction n generalizing t u i with
  | zero => exact MsProtoPut.RISCV64.byte_congr eq
  | succ n ih =>
    rw [MsProtoPut.fill,MsProtoPut.fill]
    exact ih _ (MsProtoPut.RISCV64.byte_congr eq)

theorem encoderEq (e : Boundary c p s) (eq : t.mem = (spill c p s).mem) :
    (MsProtoPut.RISCV64.expected p t c.buf c.q.slice).mem = (encoded c p s).mem := by
  unfold encoded MsProtoPut.RISCV64.expected
  rw [←MsProtoPut.layout_eq _ _ _ e.valid.slice,←MsProtoPut.layout_eq _ _ _ e.valid.slice]
  unfold MsProtoPut.layout
  apply fillEq
  apply storeEq
  split
  · exact MsProtoPut.RISCV64.byte_congr eq
  · exact MsProtoPut.RISCV64.byte_congr (MsProtoPut.RISCV64.byte_congr eq)

theorem output (e : Boundary c p s) (eq : t.mem = (encoded c p s).mem) :
    loadWord p t c.buf = word c.q.frame.length ∧
    ∀ i (hi : i < c.q.frame.length), (p.view t).byteAt (c.frame+56+word i) = c.q.frame[i] := by
  have h := readback (buffer e) e.valid.slice (spill c p s)
  have f := (Frame.refl p (fun _ => False) (encoded c p s)).change eq
  refine ⟨(f.wordEq (fun _ _ ⟨_,a,_⟩ => a)).trans h.1,?_⟩
  intro i hi
  rw [show c.frame+56 = c.buf+8 by unfold Call.buf; bv_omega]
  exact (f.byteEq _ (fun ⟨_,a,_⟩ => a)).trans (h.2 i hi)
end Libp2p.StreamMsProto.RISCV64
