import Proofs.YamuxStreamRISCV64Create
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


theorem zeroRef (e : Boundary c p s) (empty : StreamNew.slot c.q.stream = 0) (m : Machine) :
    StreamNew.reference (storeWord p) c.state c.actions c.q.stream m =
    storeWord p m c.actions 0 := by
  have no := (StreamNew.empty e.valid.stream).mp empty
  unfold StreamNew.selection StreamNew.word at no
  rw [StreamNew.reference,if_pos empty,AllocSlot.reference,no]

theorem emptyMem (e : Boundary c p s) (empty : StreamNew.slot c.q.stream = 0)
    (mem : t.mem = (creating c p s).mem)
    (entry : StreamNew.RISCV64.Boundary (createCall c) p t)
    (run : StreamNew.RISCV64.Run (createCall c) p t u) :
    u.mem = (created c p s).mem := by
  obtain ⟨v,r,_,_,_,_,_,eq,_⟩ := StreamNew.RISCV64.verified entry
  cases StreamNew.RISCV64.unique run r
  have red (x : Machine) : StreamNew.RISCV64.result (createCall c) p x =
      storeWord p (StreamNew.RISCV64.setupMem (createCall c) p x) c.actions 0 :=
    zeroRef e empty _
  unfold StreamNew.RISCV64.Matches at eq
  rw [eq,created,red,red]
  apply storeEq
  unfold StreamNew.RISCV64.setupMem StreamNew.RISCV64.spills
  unfold StreamNew.RISCV64.storeWord
  iterate 7 apply VarintLength.RISCV64.patchWord_mem_congr
  exact mem

theorem resetDelta (e : Boundary c p s) (entry : MuxRst.RISCV64.Entry (resetCall c) p t) :
    Delta p c.rest t (MuxRst.RISCV64.resultState (resetCall c) p t) := by
  have qPart (i : Nat) (hi : i < 32) :
      c.rest ((resetCall c).state + word i) := by
    have d : AtByte (c.state+conn c.q+word (1632+(i/8)*8)) 8 ((resetCall c).state + word i) := by
      refine ⟨⟨i%8,by omega⟩,?_⟩
      change c.state+conn c.q+1632+word i =
        c.state+conn c.q+word (1632+(i/8)*8)+word (i%8)
      have eq : 1632+(i/8)*8 + i%8 = 1632 + i := by omega
      unfold word
      rw [BitVec.add_assoc (c.state+conn c.q) (1632 : Word), BitVec.add_assoc (c.state+conn c.q) (BitVec.ofNat 64 (1632+(i/8)*8)),←BitVec.ofNat_add,eq,BitVec.ofNat_add]
      rfl
    exact .inr (.inl (ownerPart e _ (by omega) d))
  unfold MuxRst.RISCV64.resultState
  split
  next room =>
    have lim := (MuxRst.slot_fits room).2
    unfold MuxRst.queueBytes at lim
    intro a ha
    rw [ShellPollSet.RISCV64.patchWord_outside, MuxRst.RISCV64.patchU32_outside]
    · intro i hi eq
      have mat := eq.trans (entry.boundary.slotContiguous i hi).symm
      rw [MuxRst.RISCV64.Call.slotAddress,BitVec.add_assoc,←BitVec.ofNat_add] at mat
      exact ha _ (qPart _ (by omega)) mat
    · intro i hi eq
      exact ha _ (qPart i (by omega)) (eq.trans (entry.boundary.countContiguous i hi).symm)
  · exact Delta.refl _ _ _

theorem runReset (e : Boundary c p s) (st : Stable p s t)
    (entry : MuxRst.RISCV64.Entry (resetCall c) p t)
    (d : Delta p c.rest (spills c p s) t)
    (same : Delta p c.scratch (storeWord p s c.actions 0) t)
    (dec : decideFrame c.q = .reset)
    (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Piece c p t u .reset ∧ Live c p s u 59 ∧ u.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) u ∧ Delta p c.scratch (result c p s) u := by
  obtain ⟨u,run,h,_,mem⟩ := MuxRst.RISCV64.closed_refinement
    entry.boundary entry.loaded entry.pc entry.link
  have localStable : Stable p t u := by
    refine ⟨?_,h.1.tags,h.1.effects,h.1.cycles,h.1.choices,h.2⟩
    intro i hi
    apply h.1.registers
    cases i <;> first | rfl | contradiction
  have pc : u.regs.get? .PC = some (c.base+236) := by
    have ends {base stop : Address} {a b : Machine} {trace : List MuxRst.RISCV64.Observation}
        (r : MuxRst.RISCV64.FirstReturn base stop a trace b) : b.regs.get? .PC = some stop := by
      induction r with
      | done _ returned => exact returned
      | next _ _ _ _ _ _ _ _ ih => exact ih
    exact ends run.serial
  have delta := d.chain ((resetDelta e entry).same mem) (fun _ x => x)
  refine ⟨u,⟨entry,run.serial⟩,⟨st.trans localStable,keepImage e (ownedChange e delta) (fun _ a => a),pc⟩,
    (h.1.registers .x2 rfl).trans sp,delta,?_⟩
  rw [result,reference,dec]
  apply (same.enqueueBoth c.state c.q).same
  rw [mem]
  simp only [MuxRst.RISCV64.resultState,MuxRst.RISCV64.Call.slotAddress,resetCall,
    enqueue,storeWord,storeShort,word]

end Libp2p.YamuxStream.RISCV64
