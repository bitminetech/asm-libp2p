import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open VarintLength.RISCV64 (patchByte)
open MplexHeader.RISCV64 (mapped_equal)
open ShellLayout.RISCV64 (patchWord_outside)

theorem sameStore {P : Word → Prop} (p : Placement) (h : Same P t u) (a x : Word) :
    Same P (store p t a x) (store p u a x) := by
  intro y away
  have range : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
  simp only [store,patchWord,range,List.foldl_cons,List.foldl_nil,patchByte,
    Std.ExtHashMap.getElem?_insert,h y away]

theorem otherField (b : Boundary p s base state stop) (t : Machine) (x : Word) {i j : Nat}
    (hi : i+8 ≤ state.size.toNat) (hj : j+8 ≤ state.size.toNat)
    (align : i%8 = 0) (gap : i+8 ≤ j ∨ j+8 ≤ i) :
    readAt p (store p t (state.ctx+word i) x) (state.ctx+word j) =
      readAt p t (state.ctx+word j) := by
  apply mapped_equal
  intro k hk
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply patchWord_outside
  intro l hl eq
  rw [← b.contiguous _ (dataSlot b i hi align) l hl] at eq
  have eq' := b.distinct (j+k) (by omega) (i+l) (by omega)
    (by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using eq)
  omega

def Track (p : Placement) (s : Machine) (state : Args) (lo : Nat) (t : Machine) :=
  ∀ j, j+8 ≤ state.size.toNat → Needed lo j →
    readAt p t (state.ctx+word j) = readAt p s (state.ctx+word j)

theorem afterCounts (b : Boundary p s base state stop) :
    Track p s state (index state.ctx (state.ctx+40)) (counts (store p) s state.ctx) := by
  intro j hj need
  have off : index state.ctx (state.ctx+40) = 40 := index_eq _ 40 (by decide)
  rw [off] at need
  unfold Needed at need
  have := b.header
  unfold counts
  exact (otherField b _ _ (i:=96) (by omega) hj (by decide) (by omega)).trans
    (otherField b _ _ (i:=32) (by omega) hj (by decide) (by omega))

theorem trackNext {a d : Word} {k : Nat} (b : Boundary p s base state stop)
    (aligned : a.toNat%8 = 0) (h : Track p s state (index state.ctx a) t)
    (span : ShellClose.Span state.ctx state.size.toNat a d (k+1)) :
    readAt p t a = readAt p s a ∧
    Track p s state (index state.ctx (advance a d (k+1))) (invalidate (store p) d t a) := by
  obtain ⟨i,rfl,fit,here,tail⟩ := span.info state.size.isLt
  have align : i % 8 = 0 := by
    have := b.stateAligned
    simp [word,BitVec.toNat_add] at aligned
    omega
  refine ⟨h i fit here,?_⟩
  intro j hj need
  obtain ⟨old,sep,more⟩ := tail j need
  have prior := (otherField b t noneSocket fit hj align sep).trans (h j hj old)
  unfold invalidate
  split
  · exact prior
  · rename_i hd
    obtain ⟨safe,apart⟩ := more hd
    rw [show state.ctx+word i+16 = state.ctx+word (i+16) by simp [word,BitVec.ofNat_add,BitVec.add_assoc]]
    exact (otherField b _ 0 (i:=i+16) safe hj (by omega) apart).trans prior

def Saved (p : Placement) (state : Args) (stop : Word) (t : Machine) :=
  readAt p t (state.frame+16) = state.ctx ∧ readAt p t (state.frame+56) = stop

structure Good (p : Placement) (s : Machine) (state : Args) (stop : Word) (old t : Machine) : Prop where
  same : Same (Temp p state) old t
  frame : Same (owned p state) s t
  save : Saved p state stop t

variable {m : Machine}

theorem Good.congr (h : Good p s state stop m t) (eq : u.mem = t.mem) :
    Good p s state stop m u := by
  refine ⟨h.same.congr eq,h.frame.congr eq,?_⟩
  have all : Same (fun _ => False) t u := fun a _ => by rw [eq]
  exact ⟨(all.read (fun _ _ h => h)).trans h.save.1,(all.read (fun _ _ h => h)).trans h.save.2⟩

theorem readAgree (b : Boundary p s base state stop) (g : Good p s state stop m t)
    {a : Word} (fit : Covers state.ctx state.size.toNat a) :
    readAt p t a = readAt p m a := by
  obtain ⟨j,hj,rfl⟩ := fit
  apply Same.read g.same
  rintro x ⟨k,hk,eq⟩ stack
  exact b.stackSeparate x stack ⟨j+k,by omega,by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using eq⟩

theorem update (b : Boundary p s base state stop) (g : Good p s state stop m t)
    {a : Word} (fit : Covers state.ctx state.size.toNat a) (align : a.toNat % 8 = 0) (x : Word) :
    Good p s state stop (store p m a x) (store p t a x) := by
  have prior : Same (Buffer p state) t t := fun _ _ => rfl
  have step := Same.write b (v:=x) prior ⟨align,.inr fit⟩ fit
  exact ⟨sameStore p g.same a x,g.frame.trans (fun y out => step y (fun hit => out (.inr hit))),
    (stackRead b step 16 (by decide)).trans g.save.1,
    (stackRead b step 56 (by decide)).trans g.save.2⟩

end Libp2p.ShellClose.RISCV64
