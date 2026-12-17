import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.MsTakeRISCV64Bytes
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.MsTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 56}


open VarintLength.RISCV64 (patchByte view_patch_peer)

theorem byteEq {m : Machine} (h : t.mem = m.mem) (a : Word) (x : Byte) (p : Mapping) :
    (storeByte p t a x).mem = (storeByte p m a x).mem := by
  simp [storeByte,patchByte,h]

theorem viewEq {m : Machine} (p : Mapping) (h : t.mem = m.mem) (x : Word) :
    (p.view t).byteAt x = (p.view m).byteAt x := by
  simp [Placement.view,h]

theorem Delta.byte (e : Boundary c p s) {m : Machine} (d : Delta p c.owned m t)
    {a : Word} (ok : c.saved a) (x : Byte) : Delta p c.owned m (storeByte p t a x) := by
  intro z away
  have nz : (p.physical a).toNat ≠ z.toNat := fun eq =>
    away a (.inl (savedPart e ok)) (BitVec.eq_of_toNat_eq eq.symm)
  simpa [storeByte,patchByte,Std.ExtHashMap.getElem?_insert,nz] using d z away

theorem dataDelta (e : Boundary c p s) {n : Nat} (h : Fits c.q n) : Delta p c.owned s (data c p s n) := by
  induction n with
  | zero => exact Delta.refl _ _ _
  | succ n ih =>
    have cap := h.2
    have ok : c.saved (buffer c.state + word (size c.q n)) :=
      ⟨_,by unfold size at *;omega,rfl⟩
    have save : c.writable (c.state+8) := .inl rfl
    rw [data,fill]
    exact Delta.word e (Delta.byte e (ih (prior h)) ok (byteAt c.q.incoming n)) save (wordOwned e save) (word (size c.q (n+1)))

theorem sourceByte (e : Boundary c p s) {n : Nat} (h : Fits c.q n) (more : n < c.q.incoming.length) :
    (p.view (data c p s n)).byteAt (source c.q c.request+word n) = byteAt c.q.incoming n := by
  have cover : c.requestMem.Contains (source c.q c.request+word n) := by
    simpa only [source,word,BitVec.ofNat_add,BitVec.add_assoc] using
      region_contains_offset _ e.requestValid (c.q.offset+n) (show c.q.offset+n < c.q.offset+c.q.incoming.length by omega)
  exact (Delta.outside e (dataDelta e h) (fun _ x => x) (.inr (.inl cover))).trans
    (e.inputs.2.2.2.2.2 _ more)

theorem clearHeader (e : Boundary c p s) (m : Machine) {i : Nat} (hi : i < c.q.capacity)
    {k : Nat} (hk : k ≤ 16) (ok : c.writable (c.state+word k)) (v : Word) :
    (p.view (storeWord p m (c.state+word k) v)).byteAt (buffer c.state+word i) =
    (p.view m).byteAt (buffer c.state+word i) := by
  have own : c.owned (buffer c.state+word i) := .inl (savedPart e ⟨i,hi,rfl⟩)
  let body := SeenFind.AtByte (c.state+word k) 8
  apply Delta.view (Delta.set e (Delta.refl p body m) ok (fun _ z => z) v)
  rintro _ ⟨j,rfl⟩ same
  have eq := e.injective _ _ own (wordOwned e ok j.val j.isLt) same
  have := e.valid.capacity
  rw [address,BitVec.add_assoc,← BitVec.ofNat_add] at eq
  exact state_ne (k:=k+j.val) (by omega) (by omega) eq

theorem savedByte (e : Boundary c p s) {n : Nat} (h : Fits c.q n) (i : Nat) (hi : i < size c.q n) :
    (p.view (data c p s n)).byteAt (buffer c.state+word i) = byteAt (prefixBytes c.q n) i := by
  induction n generalizing i with
  | zero => simpa [prefixBytes] using e.inputs.2.2.2.2.1 i (by simpa [size] using hi)
  | succ n ih =>
    have small := smallSize e.valid h
    have count : size c.q (n+1) = size c.q n+1 := by simp [size,Nat.add_assoc]
    have more := h.1
    have cap := h.2
    have next : prefixBytes c.q (n+1) = prefixBytes c.q n ++ [c.q.incoming[n]] := by
      unfold prefixBytes; rw [List.take_succ_eq_append_getElem (by omega),List.append_assoc];rfl
    rw [data,fill,next]
    refine Eq.trans (clearHeader e _ (i:=i) (k:=8) (by omega) (by decide) (.inl rfl) (word (size c.q (n+1)))) ?_
    by_cases eq : i = size c.q n
    · subst i
      rw [← prefixSize (prior h)]
      simp [storeByte,patchByte,Placement.view,Std.ExtHashMap.getElem?_insert,byteAt,
        show n < c.q.incoming.length by omega];rfl
    have apart : p.physical (buffer c.state+word i) ≠ p.physical (buffer c.state+word (size c.q n)) := by
      intro same
      have eq' := e.injective _ _ (.inl (savedPart e ⟨i,by omega,rfl⟩))
        (.inl (savedPart e ⟨size c.q n,by omega,rfl⟩)) same
      exact eq ((address_inj (by omega) (by omega) _).mp eq')
    rw [storeByte,view_patch_peer _ _ _ _ _ apart]
    refine Eq.trans (ih (prior h) i (by omega)) ?_
    unfold byteAt
    rw [List.getElem?_append_left (by rw [prefixSize (prior h)]; omega)]

end Libp2p.MsTake.RISCV64
