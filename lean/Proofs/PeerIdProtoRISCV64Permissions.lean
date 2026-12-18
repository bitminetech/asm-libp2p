import Proofs.PeerIdProtoRISCV64Fetch

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}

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

theorem localRAM (e : Entry b d s m) (k : Nat) (fit : k+8 ≤ 16) (eight : k % 8 = 0) :
    RAMWindow ((buffers b d s).pack + word k) 8 ∧
    ((buffers b d s).pack + word k).toNat % 8 = 0 := by
  have r := e.stackRAM.offset (k := 480) (size := 16) (by decide) (by decide)
  change RAMWindow ((buffers b d s).pack - 480 + 480) 16 at r
  rw [BitVec.sub_add_cancel] at r
  have := e.valid.packAligned
  exact accessAt r (by omega) _ fit eight

def Allowed (t : CPU) (a : Access) := DataPlacement a ∧ a.permitted t.mem = true

theorem localWrite (e : Entry b d s m) (st : Stable (buffers b d s) s.mem t.mem)
    (k : Nat) (fit : k+8 ≤ 16) (eight : k % 8 = 0) :
    Allowed t (.write ((buffers b d s).pack + word k) .double) := by
  have h := localRAM e k fit eight
  exact ⟨h,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr h.2,st.localWrite e.valid e.access k fit⟩⟩

theorem inputRead (e : Entry b d s m) (st : Stable (buffers b d s) s.mem t.mem)
    (k : Nat) (fit : k+8 ≤ 152) (eight : k % 8 = 0) :
    Allowed t (.read (s.reg 10 + word k) .double) := by
  have h := accessAt e.transcriptRAM e.valid.transcriptAligned k fit eight
  exact ⟨h,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr h.2,st.inputRead e.valid e.access k fit⟩⟩

theorem prefixWrite (e : Entry b d s m) (st : Stable (buffers b d s) s.mem t.mem)
    (k : Nat) (fit : k+8 ≤ 56) (eight : k % 8 = 0) :
    Allowed t (.write (s.reg 11 + word k) .double) := by
  have h := accessAt e.dstRAM e.valid.dstAligned k fit eight
  exact ⟨h,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr h.2,st.prefixWrite e.valid e.access k fit⟩⟩

theorem preservePut (s t : CPU) (w : Nat) (r : Reg) (v : Addr)
    (allowed : r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 6 ∨ r = 10 ∨ r = 11) (h : preserved s t) :
    preserved s ((t.advance w).put r v) := by
  constructor
  · refine Eq.trans ?_ h.1
    rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [savedRegisters]
  · intro x hx
    refine Eq.trans ?_ (h.2 x hx)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl <;> simp


end Libp2p.PeerIdProto.RISCV64
