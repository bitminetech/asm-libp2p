import Proofs.AppStreamRISCV64Equal
import Proofs.OnStreamWriteRISCV64Stack
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

variable {q : Request}

theorem slotRange (v : Valid q) (h : selected q ≠ 0) : selected q + 368 ≤ q.row.extent :=
  (AppStream.lookup_inside v.row q.row.read q.row.handle h).2

theorem wordNZ (v : Valid q) (h : selected q ≠ 0) : word (selected q) ≠ 0 := by
  have bound := slotRange v h
  have hi := v.row.extentFits
  intro eq
  have g := congrArg BitVec.toNat eq
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at g
  exact h g

theorem probeWords (e : Boundary c p s) (mem : t.mem = (spills c p s).mem)
    (i : Nat) (hi : i+8 ≤ c.q.row.extent) :
    c.lookup.wordAt p t i = c.q.row.read i := by
  change loadWord p t (c.state+word i) = _
  rw [sameRead p mem,← e.stateWords i hi]
  apply mapped_equal
  intro j hj
  apply (spillChange e).view
  intro a ha
  apply e.dataApart a ha
  rw [word,address_offset]
  exact region_contains_offset _ e.heapValid _ (show i+j < c.q.row.extent by omega)

theorem probeHandle (e : Boundary c p s) (mem : t.mem = (spills c p s).mem) :
    c.lookup.handle p t = c.q.row.handle := by
  change loadWord p t (c.request+16) = _
  have d : Delta p c.work s t := ((spillChange e).same mem).widen (fun _ h => .inl h)
  exact (readField e d (.inl rfl)).trans e.inputs.1.1

theorem lookupWord (e : Boundary c p s) (mem : t.mem = (spills c p s).mem) :
    c.lookup.result p t = word (selected c.q) := by
  have h := probeHandle e mem
  have read := probeWords e mem
  rw [AppStream.RISCV64.Call.result,h]
  change word (AppStream.lookup c.q.row.streams (c.lookup.wordAt p t) c.q.row.handle) = _
  unfold selected OnStreamClose.selected AppStream.lookup
  have hdr := AppStream.lookupLive_congr c.q.row.streams c.q.row.handle
    (c.lookup.wordAt p t) c.q.row.read (by
      intro h
      have inside := (OnStreamClose.in_table_iff e.valid.row).mpr h
      have bound := (OnStreamClose.slot_bound e.valid.row inside).2.2
      exact read (OnStreamClose.slot c.q.row) (by omega))
  rw [hdr]
  let n := Stream.lookup c.q.row.streams c.q.row.read c.q.row.handle
  by_cases found : n = 0
  · unfold n at found
    simp [found,AppStream.visibleOffset,word]
  have fit : n+368 ≤ c.q.row.extent := (AppStream.liveOffset_geometry e.valid.row c.q.row.read _ found).2
  have k := read (n+32) (by omega)
  have f := read (n+24) (by omega)
  unfold n at k f
  simp only [AppStream.visibleOffset,AppStream.flagsField,AppStream.kindField,k,f,word]
  rfl


theorem lookup (e : Boundary c p s) :
    ∃ x t, SegmentAt c s (initial c) x ∧ AppStream.RISCV64.Entry c.lookup p x ∧
      AppStream.RISCV64.Run c.lookup p x t ∧ Live c p s t 8 ∧
      t.regs.get? .x2 = some c.frame ∧ CheckMem c p s t ∧ x.mem = (spills c p s).mem := by
  obtain ⟨x,startRun,st,args,mem⟩ := start e
  have entry := e.lookupEntry x st args mem
  obtain ⟨t,exec,stable,pc,_,sp,_,out,frame⟩ := AppStream.RISCV64.traced_execution entry
  have check : CheckMem c p s t := by
    refine ⟨?_,out.trans (lookupWord e mem)⟩
    intro a ha
    rw [← mem]
    exact frame _ ha
  have transport : Stable p x t := by
    refine ⟨?_,stable.tags,stable.effects,stable.cycles,stable.choices,stable.ordinary⟩
    intro r hr
    apply stable.registers
    cases r <;> first | rfl | contradiction
  exact ⟨x,t,startRun,entry,exec.serial,⟨st.trans transport,
    keepImage e (ownedChange e (checkRest check)) (fun _ a => a),pc⟩,sp,check,mem⟩

end Libp2p.OnStreamWrite.RISCV64
