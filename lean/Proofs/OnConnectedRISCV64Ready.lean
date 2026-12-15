import Proofs.MsPutRISCV64Equal
import Proofs.ObservedRISCV64
import Proofs.HeapFreeRISCV64Memory
import Proofs.OnConnectedRISCV64Unique
import Proofs.OnConnectedRISCV64Branch
import Proofs.OnConnectedReference
import Proofs.ShellRoomRISCV64Steps
noncomputable section
namespace Libp2p.OnConnected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem sameRead (p : Mapping) (eq : t.mem = u.mem) : loadWord p t = loadWord p u :=
  HeapFree.RISCV64.sameRead p eq

open VarintLength.RISCV64 (patchByte patchWord_mem_congr)
open MsPut.RISCV64 (writeByte byte_congr)

def Delta (p : Mapping) (P : Address → Prop) (s t : Machine) :=
  ∀ a : Address, (∀ x, P x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

variable {P Q : Address → Prop}
theorem Delta.refl (p : Mapping) (P : Address → Prop) (s : Machine) : Delta p P s s := fun _ _ => rfl

theorem Delta.chain (a : Delta p P s t) (b : Delta p Q t u)
    (inc : ∀ x, Q x → P x) : Delta p P s u :=
  fun k hk => (b k (fun x h => hk x (inc x h))).trans (a k hk)

theorem Delta.byte (d : Delta p P s t) {a : Address} (h : P a) (v : Byte) :
    Delta p P s (writeByte p t a v) := by
  intro x hx
  simp only [writeByte,patchByte,Std.ExtHashMap.getElem?_insert,beq_iff_eq,BitVec.toNat_inj,
    if_neg (Ne.symm (hx a h)),d _ hx]

theorem Delta.word (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    {a : Address} (ok : c.writable a) (inc : ∀ i < 8, P (address a i)) (v : Address) :
    Delta p P m (storeWord p t a v) := by
  intro x hx
  refine (ShellPollSet.RISCV64.patchWord_outside t (p.physical a) v x ?_).trans (d _ hx)
  exact fun j hj eq => hx _ (inc j hj) (eq.trans (e.contiguous _ ok j hj).symm)

theorem Delta.view (d : Delta p P s t) {a : Address} (away : ∀ x, P x → p.physical a ≠ p.physical x) :
    (p.view t).byteAt a = (p.view s).byteAt a := congrArg (fun x : Option Byte => x.getD 0) (d _ away)

theorem Delta.same (d : Delta p P s t) (eq : u.mem = t.mem) : Delta p P s u := by
  intro x hx; rw [eq];exact d _ hx

theorem Delta.outside (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    (inc : ∀ x, P x → c.owned x) {a : Address} (ha : c.protected a) :
    (p.view t).byteAt a = (p.view m).byteAt a := d.view fun x hx => e.apart x (inc x hx) _ ha

theorem keepImage (e : Boundary c p s) (d : Delta p P s t) (inc : ∀ a, P a → c.owned a) :
    ImageMapped (p.view t) c.base := by
  intro j hj
  have len : image.length ≤ executableExtent := by decide +kernel
  exact (Delta.outside e d inc (.inl (region_contains_offset _ e.textValid j
    (Nat.lt_of_lt_of_le hj len)))).trans (e.image _ hj)
theorem tableRead (e : Boundary c p s) (d : Delta p c.owned s t) (i : Nat) (hi : i < 28) :
    (p.view t).byteAt (address c.src i) = payload c.q i := by
  refine (Delta.outside e d (fun _ a => a) (.inr (.inl ?_))).trans (e.inputs.2.2.2.2 i hi)
  exact region_contains_offset _ e.outValid _ (show i < 32 by omega)

theorem altered (e : Boundary c p s) (f : commit c.q) : Delta p c.owned s (booked c p s) := by
  unfold booked book
  have w0 := Delta.word e (Delta.refl p c.owned s) (a:=c.slot) ⟨f,(.inl rfl)⟩ (wordOwned e ⟨f,(.inl rfl)⟩) (security c.q)
  have w1 := Delta.word e w0 (a:=c.slot+8) ⟨f,(.inr (.inl rfl))⟩ (wordOwned e ⟨f,(.inr (.inl rfl))⟩) (updated c.q)
  have w2 := Delta.word e w1 (a:=c.slot+152) ⟨f,(.inr (.inr (.inl rfl)))⟩ (wordOwned e ⟨f,(.inr (.inr (.inl rfl)))⟩) (word (c.q.used+28))
  have w3 := Delta.word e w2 (a:=c.slot+1624) ⟨f,(.inr (.inr (.inr rfl)))⟩ (wordOwned e ⟨f,(.inr (.inr (.inr rfl)))⟩) (word (c.q.used+28))
  exact w3

structure Loop (c : Call) (p : Mapping) (s t m : Machine) (i : Nat) : Prop where
  live : Live c p s t 34
  mem : t.mem = m.mem
  diff : Delta p c.owned s m
  src : t.regs.get? .x11 = some c.src
  idx : t.regs.get? .x12 = some (BitVec.ofNat 64 i)
  len : t.regs.get? .x13 = some (BitVec.ofNat 64 28)
  dst : t.regs.get? .x15 = some c.dst

def Final (c : Call) (p : Mapping) (s t : Machine) (v : Word) (m : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some v ∧ t.mem = m.mem

theorem storeEq {m : Machine} (h : t.mem = m.mem) (a v : Word) (p : Mapping) :
    (storeWord p t a v).mem = (storeWord p m a v).mem :=
  VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h

end Libp2p.OnConnected.RISCV64
