import Proofs.PeerReleaseRISCV64Equal
import Proofs.PeerDownRISCV64ReleaseJob
namespace Libp2p.PeerRelease.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchByte applyPeerWrites view_patch_peer address_offset region_contains_offset)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem outsideForPeerDown {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (a : Address)
    (outside : ∀ x, Touched q query out x → a ≠ p.physical x) :
    (expected p s query out q).mem[a.toNat]? = s.mem[a.toNat]? := by
  have body (m : Machine) (i n : Nat) (left : i + n = q.count) :
      (clear (store p) query i m n).mem[a.toNat]? = m.mem[a.toNat]? := by
    induction n generalizing i m with
    | zero => rfl
    | succ n ih =>
      rw [clear, ih _ (i+1) (by omega)]
      apply patchWord_outside
      intro j bound
      rw [← entry.contiguous i (by omega) j bound]
      exact outside _ (.inr ⟨i * 8 + j, by unfold Request.span; omega, by
        simp [cell,displacement,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  rw [expected, reference, body _ 0 _ (Nat.zero_add _)]
  apply MuxRst.RISCV64.patchU32_outside
  intro j bound
  rw [← entry.stateContiguous j bound]
  exact outside _ (.inl ⟨j,bound,rfl⟩)

end Libp2p.PeerRelease.RISCV64
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem releaseTouches (x : Word) (h : covers (c.a.peer+4) 4 x ∨ covers c.a.child.cell c.a.q.release.span x) :
    c.a.cleaned x := by
  rcases h with ⟨i,hi,rfl⟩|row
  · apply Args.cleanWord (x:=c.a.peer) (.inl rfl)
    exact ⟨4 + i,by omega,by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩
  · exact .inr row

theorem releaseEnd {base stop : Address} {s t : Machine} {trace : List PeerRelease.RISCV64.Observation}
    (run : PeerRelease.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem releaseStable (h : Stable p s t) (z : PeerRelease.RISCV64.Stable p t u)
    : Stable p s u := by
  refine ⟨?_,z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans z.memory,?_⟩
  · intro i hi fc ms
    have smaller : PeerRelease.RISCV64.volatile i = false := by
      cases i <;> first | rfl | contradiction
    exact (z.registers _ smaller).trans (h.registers _ hi fc ms)
  · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.control


theorem release (e : Boundary c p s) (h : Live c p s t 64) (sp : t.regs.get? .x2 = some c.frame) (d : Delta p c.owned s t)
    (state : t.regs.get? .x10 = some c.a.state) (req : t.regs.get? .x11 = some c.a.request) (peer : t.regs.get? .x12 = some c.a.peer)
    (slots : Slots c p t) (old : Original c.a (loadWord p t)) :
    ∃ m u, Segment c.base c.caller t (releaseJobEvents c) m ∧
      PeerRelease.RISCV64.Boundary p m (c.base-57904) c.work c.a.child.cell c.a.peer (c.base+284) c.a.q.release ∧ (m.regs.get? .x10 = some c.work ∧ m.regs.get? .x11 = some c.a.child.cell ∧ m.regs.get? .x12 = some c.a.peer) ∧
      PeerRelease.RISCV64.Run m u (c.base-57904) c.work c.a.child.cell c.a.peer (c.base+284) c.a.q.release ∧
      Live c p s u 71 ∧ u.regs.get? .x2 = some c.frame ∧ controls u = controls t ∧
      u.regs.get? .x10 = some 0 ∧
      u.mem = (PeerRelease.RISCV64.expected p m c.a.child.cell c.a.peer c.a.q.release).mem ∧ Slots c p u ∧
      Delta p c.stackBytes t m ∧ Delta p c.a.cleaned m u ∧
      m.mem = (storeWord p t (c.frame) (word c.a.q.release.count)).mem := by
  obtain ⟨m,pre,st,pc,ra,spm,flags,work,row,out,mem⟩ := releaseJob e h sp state req peer old
  obtain ⟨d1,sl,count⟩ := releaseJobFrame (u:=m) e slots mem
  have before := d.chain d1 (fun _ => Or.inl)
  have entry := e.releaseEnvironment m st before pc ra spm work row out e.geometry.release count
  obtain ⟨u,run,fr,status,eq⟩ := PeerRelease.RISCV64.call entry
  have d2 : Delta p c.a.cleaned m u := by
    intro a outside
    rw [eq]
    exact PeerRelease.RISCV64.outsideForPeerDown entry a fun x hx => outside _ (releaseTouches x hx)
  have after := before.chain d2 cleanOwned
  refine ⟨m,u,pre,entry,⟨work,row,out⟩,run.serial,⟨releaseStable st fr,keepImage e after (fun _ => id),releaseEnd run.serial⟩,
    (fr.registers .x2 rfl).trans spm,?_,status,eq,cleanSlots e d2 sl,d1,d2,mem⟩
  rw [← flags,controls,controls,fr.registers .fcsr rfl,fr.registers .mstatus rfl]

end Libp2p.PeerDown.RISCV64
