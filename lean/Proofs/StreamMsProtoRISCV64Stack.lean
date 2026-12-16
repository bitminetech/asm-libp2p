import Proofs.StreamMsProtoRISCV64Buffer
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

theorem priorWord (e : Boundary c p s) {a b v : Word} (wa : c.writable a) (wb : c.writable b)
    (ne : a ≠ b) (t : Machine) :
    loadWord p (storeWord p t b v) a = loadWord p t a :=
  (writeFrame e wb t).wordEq (e.stackApart _ wa _ wb ne)

theorem spillWords (e : Boundary c p s) (eq : t.mem = (spill c p s).mem) :
    loadWord p t (c.frame+8) = c.caller ∧ loadWord p t (c.frame+16) = c.state ∧
    loadWord p t (c.frame+24) = word c.q.stream ∧
    loadWord p t (c.frame+32) = word c.q.bytes.length ∧ loadWord p t (c.frame+40) = 0 := by
  rw [show loadWord p t = loadWord p (spill c p s) from GSAlloc.RISCV64.sameRead p eq]
  unfold spill pair saved
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [priorWord e (a:=c.frame+8) (b:=c.frame+40) (.inl rfl) (.inr (.inr (.inr (.inr (.inl rfl))))) (by bv_omega) _]
    rw [priorWord e (a:=c.frame+8) (b:=c.frame+32) (.inl rfl) (.inr (.inr (.inr (.inl rfl)))) (by bv_omega) _]
    rw [priorWord e (a:=c.frame+8) (b:=c.frame+24) (.inl rfl) (.inr (.inr (.inl rfl))) (by bv_omega) _]
    rw [priorWord e (a:=c.frame+8) (b:=c.frame+16) (.inl rfl) (.inr (.inl rfl)) (by bv_omega) _]
    exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inl rfl))
  · rw [priorWord e (a:=c.frame+16) (b:=c.frame+40) (.inr (.inl rfl)) (.inr (.inr (.inr (.inr (.inl rfl))))) (by bv_omega) _]
    rw [priorWord e (a:=c.frame+16) (b:=c.frame+32) (.inr (.inl rfl)) (.inr (.inr (.inr (.inl rfl)))) (by bv_omega) _]
    rw [priorWord e (a:=c.frame+16) (b:=c.frame+24) (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) (by bv_omega) _]
    exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inr (.inl rfl)))
  · rw [priorWord e (a:=c.frame+24) (b:=c.frame+40) (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by bv_omega) _]
    rw [priorWord e (a:=c.frame+24) (b:=c.frame+32) (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inl rfl)))) (by bv_omega) _]
    exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inr (.inr (.inl rfl))))
  · rw [priorWord e (a:=c.frame+32) (b:=c.frame+40) (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by bv_omega) _]
    exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inr (.inr (.inr (.inl rfl)))))
  · exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inr (.inr (.inr (.inr (.inl rfl))))))

theorem packedWords (e : Boundary c p s) (eq : t.mem = (packed c p s).mem) :
    loadWord p t (c.frame+8) = loadWord p (encoded c p s) (c.frame+8) ∧
    loadWord p t (c.frame+32) = 0 ∧ loadWord p t (c.frame+40) = word c.q.frame.length ∧
    loadWord p t c.buf = word c.q.stream := by
  rw [show loadWord p t = loadWord p (packed c p s) from GSAlloc.RISCV64.sameRead p eq]
  unfold packed Call.buf
  refine ⟨?_,?_,?_,?_⟩
  · rw [priorWord e (a:=c.frame+8) (b:=c.frame+48) (.inl rfl) (.inr (.inr (.inr (.inr (.inr rfl))))) (by bv_omega) _]
    rw [priorWord e (a:=c.frame+8) (b:=c.frame+40) (.inl rfl) (.inr (.inr (.inr (.inr (.inl rfl))))) (by bv_omega) _]
    rw [priorWord e (a:=c.frame+8) (b:=c.frame+32) (.inl rfl) (.inr (.inr (.inr (.inl rfl)))) (by bv_omega) _]
  · rw [priorWord e (a:=c.frame+32) (b:=c.frame+48) (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr rfl))))) (by bv_omega) _]
    rw [priorWord e (a:=c.frame+32) (b:=c.frame+40) (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by bv_omega) _]
    exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inr (.inr (.inr (.inl rfl)))))
  · rw [priorWord e (a:=c.frame+40) (b:=c.frame+48) (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr rfl))))) (by bv_omega) _]
    exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inr (.inr (.inr (.inr (.inl rfl))))))
  · exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inr (.inr (.inr (.inr (.inr rfl))))))

theorem packedBytes (e : Boundary c p s) (eq : t.mem = (packed c p s).mem) :
    ∀ i (hi : i < c.q.frame.length), (p.view t).byteAt (c.frame+56+word i) = c.q.frame[i] := by
  intro i hi
  have bound := (correct e.valid).2.1
  have lt : i < 136 := by omega
  have f := (Frame.refl p (fun _ => False) (packed c p s)).change eq
  rw [f.byteEq _ (fun ⟨_,a,_⟩ => a)]
  unfold packed
  rw [(writeFrame e (a:=c.buf) (.inr (.inr (.inr (.inr (.inr rfl))))) _).byteEq _ (e.sourceApart _ (.inr (.inr (.inr (.inr (.inr rfl))))) i lt),
      (writeFrame e (a:=c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl))))) _).byteEq _ (e.sourceApart _ (.inr (.inr (.inr (.inr (.inl rfl))))) i lt),
      (writeFrame e (a:=c.frame+32) (.inr (.inr (.inr (.inl rfl)))) _).byteEq _ (e.sourceApart _ (.inr (.inr (.inr (.inl rfl)))) i lt)]
  exact (output e (t:=encoded c p s) rfl).2 i hi
end Libp2p.StreamMsProto.RISCV64
