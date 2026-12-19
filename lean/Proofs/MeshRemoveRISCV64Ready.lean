import Proofs.MeshRemoveRISCV64Data
noncomputable section
namespace Libp2p.MeshRemove.RISCV64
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



def clear (c : Call) (p : Mapping) (m : Machine) := storeWord p m c.cell (remaining c.q)
def finish (c : Call) (p : Mapping) (m : Machine) :=
  storeWord p (clear c p m) (c.topic+288) (c.q.mesh-1)

structure Ready (c : Call) (p : Mapping) (s u : Machine) : Prop where
  live : Live c p s u 5
  sp : u.regs.get? .x2 = some c.frame
  zero : u.regs.get? .x10 = some 0
  ctl : controls u = ScoreMeshLeave.RISCV64.finalFlags c.child s
  cell : loadWord p u c.frame = c.cell
  topic : loadWord p u (c.frame+8) = c.topic
  member : loadWord p u c.cell = c.q.departure.member
  count : loadWord p (clear c p u) (c.topic+288) = c.q.mesh
  link : loadWord p (finish c p u) (c.frame+24) = c.caller
  resultMem : Delta p c.stackBytes (result c p s) (finish c p u)

theorem ready (e : Boundary c p s) (h : Entered c p s t)
    (abi : ScoreMeshLeave.RISCV64.ABI c.child p t u)
    (v : ScoreMeshLeave.RISCV64.Value c.child p t u) :
    Ready c p s u := by
  have dis (i : Nat) (hi : i ≤ 40) : c.cell+word i ≠ c.topic+288 := by
    have a := e.buffers.topicApart
    have b := e.buffers.cellFits
    have d := e.buffers.topicFits
    unfold word
    bv_omega
  have away0 : c.cell ≠ c.topic+288 := by simpa [word] using dis 0 (by decide)
  have ne {a b : Word} (l : c.localWord a) (f : c.counter b) : b ≠ a := by
    rintro rfl;exact e.frameAway _ l (.inl f)
  have delta := afterScore e h v
  have st := returned h.stable abi.1
  have loaded := keepImage e ((touched e).chain delta (stackInc c)) fun _ a => a
  have wt : c.writable (c.topic+288) := .inr (.inr (.inl rfl))
  have wc : c.writable c.cell := .inr (.inl rfl)
  have ra : c.localWord (c.frame+24) := .inr (.inr rfl)
  have wr : c.writable (c.frame+24) := .inl ra
  have fr : c.localWord c.frame := .inl rfl
  have tp : c.localWord (c.frame+8) := .inr (.inl rfl)
  have wf : c.writable c.frame := .inl fr
  have wp : c.writable (c.frame+8) := .inl tp
  have eq : ScoreMeshLeave.RISCV64.controls t = ScoreMeshLeave.RISCV64.controls s := h.ctl
  refine ⟨⟨st,loaded,abi.2.1⟩,abi.2.2.1,v.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · refine v.2.2.trans ?_
    simp only [ScoreMeshLeave.RISCV64.finalFlags,eq]
  · rw [recover e h v (canRead wf) (ne fr (.inr (.inr rfl))),locals,
      away e wp (canRead wf) (by bv_omega),latest e _ wf]
  · rw [recover e h v (canRead wp) (ne tp (.inr (.inr rfl))),locals,latest e _ wp]
  · rw [recover e h v (canRead wc) (by bv_omega),storedField e (.inl (.inl rfl))]
    exact e.inputs.fields.member
  · rw [clear,away e wc (canRead wt) away0,recover e h v (canRead wt) (dis 40 (by decide)),
      storedField e (.inl (.inr (.inl rfl)))]
    exact e.inputs.count
  · rw [finish,clear,away e wt (canRead wr) (ne ra (.inr (.inl rfl))),
      away e wc (canRead wr) (ne ra (.inl rfl)), recover e h v (canRead wr) (ne ra (.inr (.inr rfl))),
      locals,saved,away e wp (canRead wr) (by bv_omega),away e wf (canRead wr) (by bv_omega),
      latest e _ wr]
  · have goal := (delta.both c.cell (remaining c.q)).both (c.topic+288) (c.q.mesh-1)
    simpa only [finish,clear,scored,result,update,reference,ScoreMeshLeave.reference] using goal

end Libp2p.MeshRemove.RISCV64
