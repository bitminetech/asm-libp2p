import Proofs.PeerFindARM64Serial
import Requirements.PeerFindARM64Bounds

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable {base : Address} {s u t : State} {extent table : Nat} {id : PeerID} {es : List Entry}

open ByteEquality.ARM64 (DataAccess AccessFits)
variable {p q slot : Address} {n k : Nat} {events : List Event} {a : DataAccess}

structure Within (p : Address) (n : Nat) (q : Address) (k : Nat) : Prop where
  lo : p.toNat ≤ q.toNat
  hi : q.toNat + k ≤ p.toNat + n
  fit : q.toNat + k ≤ 2^64

theorem Within.start (h : Region.Valid ⟨p,n⟩) : Within p n p n :=
  ⟨Nat.le_refl _,Nat.le_refl _,h⟩

theorem Within.part (h : Within p n q k) (off size : Nat) (bound : off + size ≤ k)
    (pos : 0 < size) : Within p n (q + BitVec.ofNat 64 off) size := by
  obtain ⟨lo,hi,fit⟩ := h
  have eq : (q + BitVec.ofNat 64 off).toNat = q.toNat + off := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  constructor <;> rw [eq] <;> omega

theorem Within.access (h : Within p n q k) (write : Bool) :
    AccessFits ⟨p,n⟩ ⟨q,k,write⟩ := by
  obtain ⟨lo,hi,fit⟩ := h
  intro i hi'
  change i < k at hi'
  change q.toNat + i < 2^64 ∧ p.toNat ≤ q.toNat + i ∧ q.toNat + i < p.toNat + n
  omega

theorem Within.lift (h : Within p n q k) (small : AccessFits ⟨q,k⟩ a) :
    AccessFits ⟨p,n⟩ a := by
  obtain ⟨lo,hi,_⟩ := h
  intro i hi'
  have mem := small i hi'
  simp only at mem ⊢
  omega

theorem stack_within (b : Boundary base s extent table id es) :
    Within (below (frame s)) 176 (frame s) 160 := by
  have lo := b.stack.low
  have hi := b.stack.high
  have eq : (below (frame s)).toNat = (frame s).toNat - 16 := by
    rw [below,BitVec.toNat_add]
    change ((frame s).toNat + 18446744073709551600) % 18446744073709551616 = _
    omega
  constructor <;> omega

theorem stack_access (b : Boundary base s extent table id es) (off : Nat)
    (bound : off + 8 ≤ 160) (write : Bool) :
    InBounds s extent ⟨frame s + BitVec.ofNat 64 off,8,write⟩ :=
  Or.inl (((stack_within b).part off 8 bound (by decide)).access write)

theorem call_bounds {l r : Nat} (b : Boundary base s extent table id es)
    (area : Within (s.readReg64 .x0) extent slot 184)
    (tr : CallTrace base (frame s) slot (s.readReg64 .x1) l r events) :
    Confined s extent events := by
  obtain ⟨v,entry,prep,sp,desc,_,rfl⟩ := tr
  intro e he a ha
  have inner := ByteComparison.ARM64.trace_bounds entry he ha
  have stack := stack_within b
  have job := stack.part 96 48 (by decide) (by decide)
  have out := stack.part 144 8 (by decide) (by decide)
  have left := area.part 24 48 (by decide) (by decide)
  have lower : Within (below (frame s)) 176 (below (frame s)) 16 := by
    obtain ⟨lo,_,fit⟩ := stack_within b
    constructor <;> omega
  unfold InBounds
  rcases inner with h | h
  · left; apply lower.lift
    simpa only [ByteComparison.ARM64.frameArea,ByteComparison.ARM64.frameBase,sp,below] using h
  · split at h
    · left; apply out.lift
      simpa only [ByteEquality.ARM64.resultRegion,prep.out,sp] using h
    · rename_i rd
      rcases h with j | x | y
      · left; apply job.lift
        simpa only [ByteComparison.ARM64.jobArea,prep.job,sp] using j
      · right; rw [if_neg rd]; left; apply left.lift
        simpa [ByteEquality.ARM64.leftRegion,prep.a,desc] using x
      · right; rw [if_neg rd]; right; left
        simpa [ByteEquality.ARM64.rightRegion,prep.b,desc] using y

#print axioms call_bounds
end Libp2p.PeerFind.ARM64
