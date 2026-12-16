import Proofs.StreamQueueRISCV64After
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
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

def Call.changed (c : Call) (x : Word) := Writes c.state c.key c.q x

theorem stackKeep (e : Boundary c p s) {a : Address} (ok : c.stackWord a)
    (h : Frame p c.changed t u) : loadWord p u a = loadWord p t a :=
  h.wordEq (e.reserved a ok)

theorem spillKeep (e : Boundary c p s) {a b v : Address} (ha : c.stackWord a)
    (hb : c.stackWord b) (ne : a ≠ b) (t : Machine) :
    loadWord p (storeWord p t b v) a = loadWord p t a :=
  (writeFrame e (.inl hb) _).wordEq (e.stackApart a ha b hb ne)


theorem spilled (e : Boundary c p s) (mem : t.mem = (postAlloc c p s).mem) :
    loadWord p t c.frame = c.state ∧ loadWord p t (c.frame+8) = c.key ∧
    loadWord p t (c.frame+16) = c.src ∧ loadWord p t (c.frame+24) = c.caller := by
  have h : Frame p c.changed (spill c p (saved c p s)) t :=
    ((heapFrame e).1.change mem).weaken (fun _ x => .inl x)
  have a : c.stackWord c.frame := .inl rfl
  have b : c.stackWord (c.frame+8) := .inr (.inl rfl)
  have x : c.stackWord (c.frame+16) := .inr (.inr (.inl rfl))
  have d : c.stackWord (c.frame+24) := .inr (.inr (.inr rfl))
  rw [stackKeep e a h,stackKeep e b h,stackKeep e d h,stackKeep e x h,spill,pair]
  rw [spillKeep e a x (by simp),spillKeep e b x (by simp),spillKeep e d x (by simp),
    spillKeep e a b (by simp),spillKeep e d b (by simp),spillKeep e d a (by simp)]
  exact ⟨stored (u:=saved c p s) e (.inl a) rfl,
    stored (u:=storeWord p (saved c p s) c.frame c.state) e (.inl b) rfl,
    stored (u:=pair c p (saved c p s)) e (.inl x) rfl,
    stored (u:=s) e (.inl d) rfl⟩

end Libp2p.StreamQueue.RISCV64
