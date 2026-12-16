import Proofs.VarintLengthRISCV64Call
import Proofs.GSAllocRISCV64Equal
import Proofs.SeenDropTailRISCV64Enter
import Proofs.StreamMsProtoRISCV64Ops
import Proofs.StreamQueueRISCV64Equal
import Proofs.StreamMsProtoCodec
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
variable {P Q : Word → Prop}
def Frame (p : Mapping) (P : Word → Prop) (s t : Machine) :=
  ∀ a : Address, (∀ x, P x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

theorem Frame.refl (p : Mapping) (P : Word → Prop) (s : Machine) : Frame p P s s :=
  fun _ _ => rfl
theorem Frame.weaken (h : Frame p P s t) (f : ∀ x, P x → Q x) : Frame p Q s t :=
  fun a ha => h a (fun x hx => ha x (f x hx))
theorem Frame.trans (h : Frame p P s t) (l : Frame p P t u) : Frame p P s u :=
  fun a ha => (l a ha).trans (h a ha)
theorem Frame.change (h : Frame p P s t) (eq : u.mem = t.mem) : Frame p P s u := by
  intro a ha
  rw [eq]; exact h _ ha
theorem Frame.byteEq (h : Frame p P s t) (x : Word) (diff : ¬Alias p P x) :
    (p.view t).byteAt x = (p.view s).byteAt x :=
  congrArg (fun v : Option (BitVec 8) => v.getD 0)
    (h (p.physical x) (fun a ha eq => diff ⟨a,ha,eq⟩))
theorem Frame.wordEq (h : Frame p P s t) {x : Word} (diff : Clear (Alias p P) x 8) :
    loadWord p t x = loadWord p s x :=
  mapped_equal 8 (fun j hj => h.byteEq _ (diff j hj))
theorem Frame.loaded (h : Frame p P s t) (e : Boundary c p s) (inc : ∀ x, P x → c.owned x) :
    ImageMapped (p.view t) c.base :=
  fun j hj => ((h.weaken inc).byteEq _ (e.apart j hj)).trans (e.image j hj)

theorem storeEq {a v : Word} (mem : t.mem = s.mem) :
    (storeWord p t a v).mem = (storeWord p s a v).mem :=
  VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ mem

theorem storeFrame {a v : Word} (cont : ∀ j < 8, p.physical (a+word j) = p.physical a+word j) :
    Frame p (Bytes a 8) t (storeWord p t a v) := by
  intro x hx
  apply ShellPollSet.RISCV64.patchWord_outside
  intro j hj eq
  exact hx _ ⟨j,hj,rfl⟩ (eq.trans (cont j hj).symm)
theorem writeFrame (e : Boundary c p s) {a v : Word} (ok : c.writable a) (t : Machine) :
    Frame p (Bytes a 8) t (storeWord p t a v) := storeFrame (e.contiguous a ok)
theorem stackFrame (e : Boundary c p s) {a v : Word} (ok : c.writable a) (t : Machine) :
    Frame p c.localBytes t (storeWord p t a v) :=
  (writeFrame e ok t).weaken (fun _ j => .inl ⟨_,ok,j⟩)
theorem savedFrame (e : Boundary c p s) : Frame p c.localBytes s (saved c p s) :=
  stackFrame e (.inl rfl) s
theorem pairFrame (e : Boundary c p s) : Frame p c.localBytes s (pair c p s) :=
  ((savedFrame e).trans (stackFrame e (.inr (.inl rfl)) _)).trans (stackFrame e (.inr (.inr (.inl rfl))) _)
theorem spillFrame (e : Boundary c p s) : Frame p c.localBytes s (spill c p s) :=
  ((pairFrame e).trans (stackFrame e (.inr (.inr (.inr (.inl rfl)))) _)).trans (stackFrame e (.inr (.inr (.inr (.inr (.inl rfl))))) _)

theorem stored (e : Boundary c p s) {a v : Word} (ok : c.writable a) (eq : t.mem = (storeWord p u a v).mem) :
    loadWord p t a = v :=
  ((Frame.refl p (fun _ => False) (storeWord p u a v)).change eq).wordEq
    (fun _ _ ⟨_,h,_⟩ => h) |>.trans (mapped_saved_word p u a v (e.contiguous a ok))


end Libp2p.StreamMsProto.RISCV64
