import Proofs.YamuxStreamRISCV64Changes
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)

theorem apartStack (e : Boundary c p s) (m : Machine) (i j : Nat)
    (hi : i+8 ≤ 80) (hj : j+8 ≤ 80) (sep : i+8 ≤ j ∨ j+8 ≤ i)
    (ok : c.writable (c.frame+word j)) (v : Word) :
    loadWord p (storeWord p m (c.frame+word j) v) (c.frame+word i) = loadWord p m (c.frame+word i) := by
  apply preserved e ok (fun _ a => .inl (framePart e (i:=i) hi a))
  rintro _ ⟨⟨k,hk⟩,rfl⟩ ⟨⟨l,hl⟩,eq⟩
  unfold word at eq; bv_omega

theorem unalteredStack (e : Boundary c p s) (m : Machine) (i : Nat) (hi : i+8 ≤ 80) (v : Word) :
    loadWord p (storeWord p m c.actions v) (c.frame+word i) = loadWord p m (c.frame+word i) := by
  apply preserved e (outputW c) (fun _ a => .inl (framePart e hi a))
  exact fun _ a d => e.reserved _ (framePart e hi a) (.inr (.inl (outputPart e d)))

theorem foundValue (e : Boundary c p s) :
    loadWord p (found c p s) c.actions = lookup c.q c.q.side := latest e _ (outputW c) _

theorem connFound (e : Boundary c p s) :
    loadWord p (found c p s) (c.frame+64) = c.state+conn c.q := by
  unfold found preparedQuery connected
  refine Eq.trans (unalteredStack e _ 64 (by decide) _) ?_
  refine Eq.trans (apartStack e _ 64 56 (by decide) (by decide) (by decide) (ok56 c) _) ?_
  refine Eq.trans (apartStack e _ 64 48 (by decide) (by decide) (by decide) (ok48 c) _) ?_
  refine Eq.trans (apartStack e _ 64 40 (by decide) (by decide) (by decide) (ok40 c) _) ?_
  exact latest e _ (ok64 c) _

theorem wireFound (e : Boundary c p s) :
    loadWord p (found c p s) (c.frame+48) = c.q.stream.wire := by
  unfold found preparedQuery connected
  refine Eq.trans (unalteredStack e _ 48 (by decide) _) ?_
  refine Eq.trans (apartStack e _ 48 56 (by decide) (by decide) (by decide) (ok56 c) _) ?_
  exact latest e _ (ok48 c) _

theorem sideFound (e : Boundary c p s) :
    loadWord p (found c p s) (c.frame+56) = c.q.side := by
  unfold found preparedQuery connected
  refine Eq.trans (unalteredStack e _ 56 (by decide) _) ?_
  exact latest e _ (ok56 c) _

theorem connCreating (e : Boundary c p s) :
    loadWord p (creating c p s) (c.frame+64) = c.state+conn c.q := by
  unfold creating incremented
  exact (apartStack e _ 64 40 (by decide) (by decide) (by decide) (ok40 c) _).trans
    ((apartStack e _ 64 72 (by decide) (by decide) (by decide) (ok72 c) _).trans (connFound e))

theorem incCreating (e : Boundary c p s) :
    loadWord p (creating c p s) (c.frame+72) = c.q.backlog+1 := by
  unfold creating
  exact (apartStack e _ 72 40 (by decide) (by decide) (by decide) (ok40 c) _).trans
    (latest e _ (ok72 c) _)

theorem ownerPart (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ 1680)
    {a : Address} (h : AtByte (c.state+conn c.q+word i) 8 a) : c.stateMem.Contains a := by
  have loc : c.state+conn c.q+word i = c.state+word ((conn c.q).toNat + i) := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc] at h
  have := StreamNew.ownerRange e.valid.stream
  exact statePart e (fixed e.valid (by unfold conn; omega)) h

theorem queryChange (e : Boundary c p s) : Delta p c.localMem.Contains s (preparedQuery c p s) := by
  unfold preparedQuery connected
  apply Delta.word e _ (ok56 c) (stackWord e (show c.localWord (c.frame+56) from .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  apply Delta.word e _ (ok48 c) (stackWord e (show c.localWord (c.frame+48) from .inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  apply Delta.word e _ (ok40 c) (stackWord e (show c.localWord (c.frame+40) from .inr (.inr (.inr (.inr (.inl rfl))))))
  apply Delta.word e _ (ok64 c) (stackWord e (show c.localWord (c.frame+64) from .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))

  exact spillChange e

theorem stateFound (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ 1680) :
    loadWord p (found c p s) (c.state+conn c.q+word i) = loadWord p s (c.state+conn c.q+word i) := by
  have h : ∀ x, AtByte (c.state+conn c.q+word i) 8 x → c.owned x := fun _ a => Or.inr (Or.inl (ownerPart e i hi a))
  unfold found
  refine Eq.trans (preserved e (outputW c) h ?_ _) (Delta.read e (queryChange e) (fun _ a => .inl a) h ?_)
  · exact fun _ g d => e.separate _ (outputPart e d) (ownerPart e i hi g)
  · exact fun _ g => e.disjoint _ (ownerPart e i hi g)

end Libp2p.YamuxStream.RISCV64
