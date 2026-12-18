import Proofs.ScoreDecayGuard
import Proofs.ScoreDecayRISCV64Invariant
import Proofs.ScoreDecayRISCV64RegisterFile
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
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
variable {v w : Store} {m n : Machine}


theorem afterCall {a : Job} (e : Boundary c p s) (f : Frame c p s t v)
    (slot : Slot c.q a) (st : Stable p s u)
    (mem : u.mem = (storeWord p t (c.state+word a.counter)
      (decay (v a.counter) (v a.factor) (v 976))).mem) :
    Frame c p s u (applyOne decay v a) := by
  let y := c.state+word a.counter
  let val := decay (v a.counter) (v a.factor) (v 976)
  have fit := e.valid.scores (.counter slot)
  have ok : c.writable y := .inr ⟨_,fit,rfl⟩
  have d : Delta p (AtByte y 8) t u :=
    (Delta.set e (Delta.refl _ _ t) ok (fun _ h => h) val).same mem
  have owns : ∀ x, AtByte y 8 x → c.owned x := fun _ h => .inr (statePart e fit h)
  refine ⟨st,f.delta.chain d ?_,f.stack.move ?_,f.snap.update e.valid slot decay ?_ ?_⟩
  · rintro x ⟨⟨i,hi⟩,rfl⟩
    exact .inr ⟨_,slot,i,hi,rfl⟩
  · intro i hi
    exact d.read e owns (fun _ h => .inl (framePart e hi h))
      (fun _ h k => e.disjoint _ (statePart e fit k) (framePart e hi h))
  · unfold view
    rw [sameRead p mem]
    exact latest e t ok val
  · intro k hk ne
    apply d.read e owns (fun _ h => .inr (statePart e hk h))
    rintro x ⟨⟨i,hi⟩,rfl⟩ ⟨⟨j,hj⟩,eq⟩
    exact disjoint e.valid hk fit ne c.state i j hi hj eq

theorem invoke (e : Boundary c p s) (f : Frame c p s t v)
    {k : Edge} {a : Job} (ok : k.ok c.q) (work : k.work c.q = [a]) (args : Args c t k a) :
    ∃ u, Child c p k a v t u ∧ Frame c p s u (applyOne decay v a) ∧
      u.regs.get? .PC = some (resume c.base k) ∧
      ∀ r, Decay.RISCV64.volatile r = false → u.regs.get? r = t.regs.get? r := by
  have ha : a ∈ k.work c.q := by simp [work]
  have slot := slotOf ok ha
  have g := e.loader _ ok _ ha t f.stable f.delta args (f.stable.total e.total)
  obtain ⟨u,run,pc,det,_⟩ := Decay.RISCV64.equal.termination _ _ _ g
  obtain ⟨m,r0,_,mem,_⟩ := Decay.RISCV64.equal.reference _ _ _ g
  obtain ⟨l,r1,st,_⟩ := Decay.RISCV64.equal.effects _ _ _ g
  obtain ⟨n,r2,total⟩ := RegisterFile.run_entry g
  rw [det _ r0] at mem
  rw [det _ r1] at st
  rw [det _ r2] at total
  have ct := f.snap.field (.counter slot)
  have fa := f.snap.field (.factor slot)
  have th := f.snap.field .threshold
  refine ⟨u,⟨g,ct,fa,th,run⟩,afterCall e f slot (f.stable.trans ?_) ?_,pc,st.kept.registers⟩
  · refine ⟨?_,st.kept.tags,st.kept.effects,st.kept.cycles,st.kept.choices,st.ram,fun _ => total,st.control⟩
    intro r h nf nm
    apply st.kept.registers
    simp [volatile,nf,nm] at h
    exact h.2
  · change u.mem = (storeWord p t (c.state+word a.counter)
      (decay (view c p t a.counter) (view c p t a.factor) (view c p t 976))).mem at mem
    rwa [ct,fa,th] at mem

end Libp2p.ScoreDecay.RISCV64
