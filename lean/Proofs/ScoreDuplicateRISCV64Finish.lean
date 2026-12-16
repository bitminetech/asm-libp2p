import Proofs.ScoreDuplicateRISCV64Invalid
import Proofs.ScoreDuplicateRISCV64Delivery
import Proofs.ScoreDuplicateRISCV64Restore
import Proofs.ScoreDuplicateRISCV64Prepare
import Proofs.ScoreDuplicateRISCV64Append
import Proofs.ScoreDuplicateRISCV64Window
import Proofs.ScoreDuplicateRISCV64Pending
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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



def Complete (c : Call) (p : Mapping) (s t : Machine) (ks : List Block) : Prop :=
  ∃ v rs, Chain c p t v ks rs ∧ Stable p s v ∧ v.regs.get? .PC = some c.caller ∧
    v.regs.get? .x2 = some c.stack ∧ v.regs.get? .x1 = some c.caller ∧
    v.regs.get? .x10 = some 0#64 ∧ controls v = nextFlags c s ∧
    Delta p c.scratch (result c p s) v ∧ Delta p c.owned s v

theorem Complete.prepend {ks : List Block} {k : Block} {o : Record}
    (tail : Complete c p s u ks) (h : Piece c p t u k o) : Complete c p s t (k::ks) := by
  obtain ⟨v,rs,r,d⟩ := tail
  exact ⟨v,_,⟨u,o,rs,h,rfl,r⟩,d⟩

theorem Complete.code {ks : List Block} {xs : List Observation}
    (tail : Complete c p s u ks) (h : Segment c.base c.caller t xs u) :
    Complete c p s t (.code xs::ks) := tail.prepend (o:=.code xs) ⟨h,rfl⟩

theorem close (e : Boundary c p s) (l : Live c p s t 54) (sp : t.regs.get? .x2 = some c.frame)
    (d : Delta p c.rest (spills c p s) t) (same : Delta p c.scratch (result c p s) t)
    (fp : controls t = nextFlags c s) : Complete c p s t (finish c) := by
  obtain ⟨v,seg,stable,pc,stack,link,zero,mem,ctrl⟩ := restore e l sp d
  exact ⟨v,_,⟨v,.code (exitPath c),[],⟨seg,rfl⟩,rfl,rfl,rfl⟩,stable,pc,stack,link,zero,
    ctrl.trans fp,same.same mem,(ownedChange e d).same mem⟩


theorem unchanged (e : Boundary c p s) (l : Live c p s t 54) (r : Ready s t)
    (sp : t.regs.get? .x2 = some c.frame) (mem : t.mem = (spills c p s).mem)
    (nr : ¬record c.q) (no : ¬accept c.q) (ok : ¬penalize c.q) : Complete c p s t (finish c) := by
  apply close e l sp ((Delta.refl _ _ _).same mem)
  · rw [result,reference,if_neg nr,if_neg no,if_neg ok]
    exact ((spillChange e).same mem).widen fun _ g => .inl g
  · rw [nextFlags,if_neg (not_or.mpr ⟨no,ok⟩)]
    exact r.fp

theorem deliveryFinish (e : Boundary c p s) (ac : accept c.q)
    (l : Live c p s t 26) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (z : t.regs.get? .x15 = some (word c.q.peer)) (x : t.regs.get? .x16 = some (word c.q.topic)) :
    Complete c p s t (delivered c) := by
  obtain ⟨u,pre,l',h,m,d,ptr,src⟩ := prepareArgs e l armed mem sp st z x
  obtain ⟨x,y,o,call,piece,lr,stack,rest,same,fp⟩ := callDelivery e ac l' h m d ptr src
  obtain ⟨edge,l54⟩ := jump32 e lr
  let z := redirect c.base 32 54 y
  have seg : Segment c.base c.caller y (resumePath c) z := edge.recorded rfl (.done _)
  have regs (r : Register) (h1 : r ≠ .PC) (h2 : r ≠ .nextPC) : z.regs.get? r = y.regs.get? r :=
    redirected _ _ _ _ _ h1 h2
  have sp' := (regs .x2 (by decide) (by decide)).trans stack
  have ctrl : controls z = controls y := by
    simp (disch := decide) only [controls,ScoreDelivery.RISCV64.controls,regs]
  have last := close e l54 sp' (rest.same (u:=z) rfl) (same.same (u:=z) rfl) (ctrl.trans fp)
  exact (((last.code seg).prepend piece).code call).code pre

theorem invalidFinish (e : Boundary c p s) (ac : penalize c.q)
    (l : Live c p s t 33) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (z : t.regs.get? .x15 = some (word c.q.peer)) (x : t.regs.get? .x16 = some (word c.q.topic)) :
    Complete c p s t (rejectedPath c) := by
  obtain ⟨u,pre,l',h,m,d,ptr,src⟩ := penaltyArgs e l armed mem sp st z x
  obtain ⟨x,y,o,call,piece,lr,stack,rest,same,fp⟩ := callInvalid e ac l' h m d ptr src
  obtain ⟨edge,l54⟩ := jump39 e lr
  let z := redirect c.base 39 54 y
  have seg : Segment c.base c.caller y (skipPath c) z := edge.recorded rfl (.done _)
  have regs (r : Register) (h1 : r ≠ .PC) (h2 : r ≠ .nextPC) : z.regs.get? r = y.regs.get? r :=
    redirected _ _ _ _ _ h1 h2
  have sp' := (regs .x2 (by decide) (by decide)).trans stack
  have ctrl : controls z = controls y := by
    simp (disch := decide) only [controls,ScoreDelivery.RISCV64.controls,regs]
  have last := close e l54 sp' (rest.same (u:=z) rfl) (same.same (u:=z) rfl) (ctrl.trans fp)
  exact (((last.code seg).prepend piece).code call).code pre

end Libp2p.ScoreDuplicate.RISCV64
