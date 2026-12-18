import Proofs.OnPartialSendRISCV64Subscription
import Proofs.OnPartialSendRISCV64Lookup
import Proofs.OnPartialSendRISCV64Inspect
import Proofs.OnPartialSendRISCV64Result
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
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



theorem subscribedRun (e : Boundary c p s) (good : approved c.q) (nz : msg c.q ≠ 0) (hit : found c.q)
    (l : Live c p s t 35) (mem : t.mem = (located c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (val : t.regs.get? .x13 = some (topic c.q)) : Completes c p s t (subscribedPath c) := by
  obtain ⟨u,part,d,m,g⟩ := subscribe e good.2.1 hit l mem sp val
  have same : u.mem = (ready c p s).mem := by rw [ready,if_neg nz,m]
  unfold subscribedPath
  refine beforeCode part ?_
  by_cases no : c.q.membership &&& 8 = 0#64
  · have nw : ¬wants c.q := fun h => h no
    rw [if_neg nw]
    rw [if_pos no] at d
    exact fallbackRun e good (fun h => nw h.2.2) d same g
  rw [if_pos (show wants c.q from no)]
  rw [if_neg no] at d
  obtain ⟨v,add,dv,mv,gv,arg⟩ := chooseFull e d same g
  have inc : includeMessage c.q := ⟨nz,hit,no⟩
  exact beforeCode add (launchRun e (f:=true) (by rw [selection,if_pos good,if_pos inc]) dv mv gv arg)

theorem searchedRun (e : Boundary c p s) (good : approved c.q) (nz : msg c.q ≠ 0)
    (l : Live c p s t 30) (mem : t.mem = (cached c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) : Completes c p s t (searched c) := by
  obtain ⟨u,v,r,seg,run,dv,mv,gv⟩ := lookup e good nz l mem sp state input
  obtain ⟨w,test,dw,mw,gw,val⟩ := inspect e dv mv gv
  unfold searched
  refine beforeCode seg (prepend run (beforeCode test ?_))
  by_cases miss : topic c.q = 18446744073709551615#64
  · have no : ¬found c.q := fun h => h miss
    rw [if_neg no]
    rw [if_pos miss] at dw
    exact fallbackRun e good (fun h => no h.2.1) dw (by rw [ready,if_neg nz,mw]) gw
  rw [if_pos (show found c.q from miss)]
  rw [if_neg miss] at dw
  exact subscribedRun e good nz miss dw mw gw val

end Libp2p.OnPartialSend.RISCV64
