import Proofs.OnPartialSendRISCV64Restore
import Proofs.OnPartialSendRISCV64Choice
import Proofs.OnPartialSendRISCV64Send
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



def Done (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x1 = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧ Matches c p s t ∧
  Delta p c.owned s t

def Completes (c : Call) (p : Mapping) (s t : Machine) (ks : List Block) :=
  ∃ u rs, Chain c p t u ks rs ∧ Done c p s u

theorem prepend {ks : List Block} {k : Block} {r : Record}
    (h : Piece c p t u k r) (done : Completes c p s u ks) :
    Completes c p s t (k::ks) := by
  obtain ⟨v,rs,g,d⟩ := done
  exact ⟨v,_,⟨u,r,rs,h,rfl,g⟩,d⟩

theorem beforeCode {ks : List Block} {os : List Observation}
    (h : Segment c.base c.caller t os u) (done : Completes c p s u ks) :
    Completes c p s t (.code os::ks) :=
  prepend (k:=.code os) (r:=.code os) ⟨h,rfl⟩ done

theorem close (e : Boundary c p s) (l : Live c p s t 60)
    (sp : t.regs.get? .x2 = some c.frame) (d : Delta p c.rest (spills c p s) t)
    (m : Matches c p s t) : Completes c p s t (finish c) := by
  obtain ⟨u,seg,stable,pc,stack,ra,status,mem⟩ := restore e l sp d
  refine ⟨u,_,⟨u,.code (exitPath c),[],⟨seg,rfl⟩,rfl,rfl,rfl⟩,
    stable,pc,stack,ra,status,?_,(ownedChange e d).same mem⟩
  unfold Matches reference at m ⊢
  cases sel : selection c.q <;> rw [sel] at m <;> simpa only [mem] using m

theorem launchRun (e : Boundary c p s) {f : Bool} (sel : selection c.q = some f)
    (l : Live c p s t 55) (m : t.mem = (ready c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (src : t.regs.get? .x11 = some (c.request+offset f)) :
    Completes c p s t (launch c f) := by
  obtain ⟨u,v,r,seg,call,h,g,d,a⟩ := transmit e sel l m sp src
  exact beforeCode seg (prepend call (close e h g d a))

theorem unchanged (e : Boundary c p s) (l : Live c p s t 60)
    (sp : t.regs.get? .x2 = some c.frame) (d : Delta p c.tail (spills c p s) t)
    (noneSelected : selection c.q = none) : Completes c p s t (finish c) := by
  refine close e l sp (rest d) ?_
  rw [Matches,reference,noneSelected]
  exact localChange e d

theorem fallbackRun (e : Boundary c p s) (good : approved c.q) (empty : ¬includeMessage c.q)
    (l : Live c p s t 51) (mem : t.mem = (ready c p s).mem) (sp : t.regs.get? .x2 = some c.frame) :
    Completes c p s t (fallback c) := by
  obtain ⟨u,part,d,m,g,input⟩ := chooseMetadata e l mem sp
  unfold fallback
  refine beforeCode part ?_
  by_cases z : metaLen c.q = 0
  · rw [if_pos z]
    rw [if_pos (show metaLen c.q = 0#64 from z)] at d
    exact unchanged e d g ((readyTail e).same m) (by simp [selection,good,empty,z])
  rw [if_neg z]
  rw [if_neg (show metaLen c.q ≠ 0#64 from z)] at d
  obtain ⟨v,add,dv,mv,gv,arg⟩ := chooseShort e d m g input
  exact beforeCode add (launchRun e (f:=false) (by rw [selection,if_pos good,if_neg empty,if_pos z]) dv mv gv arg)

end Libp2p.OnPartialSend.RISCV64
