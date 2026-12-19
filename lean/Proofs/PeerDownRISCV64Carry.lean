import Proofs.PeerDownRISCV64Descriptor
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




theorem actualCopy (e : Boundary c p s)
    (entry : Copy.RISCV64.Entry p (c.base-81344) c.work c.a.source c.a.target (c.base+164) c.buffers t)
    (job : Copy.RISCV64.readCopyJob p t c.work = jobWords c.a) :
    ∃ u, Copy.RISCV64.Serial (c.base-81344) c.work c.a.source c.a.target (c.base+164) p t u ∧
      Copy.RISCV64.Frame p ⟨c.a.target,48⟩ t u ∧
      Copy.RISCV64.Status u 0 ∧ CopyView c.a (p.view t).byteAt (p.view u).byteAt := by
  obtain ⟨u,run,frame,status,shadow⟩ := Copy.RISCV64.executeForPeerDown entry
  unfold Copy.RISCV64.Expected at status shadow
  rw [job] at frame
  rw [job,decodeJob e.geometry,jobResult e.geometry] at status
  refine ⟨u,run,frame,status,?_⟩
  apply copyView (m:=Copy.RISCV64.memoryView p t) e.geometry
  · intro x hx
    simp only [Copy.RISCV64.memoryView,hx,if_true,word]
  · intro x
    rw [job,decodeJob e.geometry] at shadow
    have view := congrFun shadow x.toNat
    simpa only [Copy.RISCV64.memoryView,x.isLt,if_true,BitVec.ofNat_toNat] using view

theorem copyFrame (e : Boundary c p s) (room : ShellEvent.Fits c.a.q.action)
    (h : Copy.RISCV64.Frame p ⟨c.a.target,48⟩ t u) : Delta p c.a.actionBytes t u := by
  intro x hx
  apply h.outside
  rintro ⟨b,hb,he⟩
  exact hx b (e.geometry.destination room b (withinCover hb)) he.symm

end Libp2p.PeerDown.RISCV64
