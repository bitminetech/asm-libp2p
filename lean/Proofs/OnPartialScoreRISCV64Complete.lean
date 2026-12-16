import Proofs.OnPartialScoreRISCV64Invalid
import Proofs.OnPartialScoreRISCV64Delivery
import Proofs.OnPartialScoreRISCV64Restore
import Proofs.OnPartialScoreRISCV64Prepare
import Proofs.OnPartialScoreRISCV64Inspect
import Proofs.OnPartialScoreRISCV64Lookup
noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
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

theorem close (e : Boundary c p s) (l : Live c p s t 36) (sp : t.regs.get? .x2 = some c.frame)
    (d : Delta p c.rest (spills c p s) t) (same : Delta p c.scratch (result c p s) t)
    (fp : controls t = nextFlags c s) : Complete c p s t (finish c) := by
  obtain ⟨v,seg,stable,pc,stack,link,zero,mem,ctrl⟩ := restore e l sp d
  exact ⟨v,_,⟨v,.code (exitPath c),[],⟨seg,rfl⟩,rfl,rfl,rfl⟩,stable,pc,stack,link,zero,
    ctrl.trans fp,same.same mem,(ownedChange e d).same mem⟩

theorem unchanged (e : Boundary c p s) (l : Live c p s t 36) (armed : Ready s t)
    (sp : t.regs.get? .x2 = some c.frame) (mem : t.mem = (spills c p s).mem)
    (no : ¬(connected c.q ∧ found c.q)) : Complete c p s t (finish c) := by
  apply close e l sp ((Delta.refl _ _ _).same mem)
  · rw [result,reference,if_neg no]
    exact ((spillChange e).same mem).widen fun _ g => .inl g
  · rw [nextFlags,if_neg no]
    exact armed.fp

theorem score (e : Boundary c p s) (good : connected c.q) (key : found c.q)
    (l : Live c p s t 26) (armed : Ready s t) (mem : t.mem = (located c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) : Complete c p s t (scored c) := by
  obtain ⟨u,pre,l',h,m,d,ptr,src⟩ := prepare e l armed mem sp
  by_cases ac : accept c.q
  · rw [scored,if_pos ac]
    rw [if_neg (not_not_intro (show c.q.decision = 1#64 from ac))] at l'
    obtain ⟨x,y,o,call,piece,l34,stack,rest,same,fp⟩ := callDelivery e good key ac l' h m d ptr src
    obtain ⟨edge,l36⟩ := jump34 e l34
    let z := redirect c.base 34 36 y
    have seg : Segment c.base c.caller y (resumePath c) z := edge.recorded rfl (.done _)
    have regs (r : Register) (h1 : r ≠ .PC) (h2 : r ≠ .nextPC) : z.regs.get? r = y.regs.get? r :=
      redirected _ _ _ _ _ h1 h2
    have sp' := (regs .x2 (by decide) (by decide)).trans stack
    have ctrl : controls z = controls y := by
      simp (disch := decide) only [controls,ScoreDelivery.RISCV64.controls,regs]
    have last := close e l36 sp' (rest.same (u:=z) rfl) (same.same (u:=z) rfl) (ctrl.trans fp)
    exact (((last.code seg).prepend piece).code call).code pre
  · rw [scored,if_neg ac]
    rw [if_pos (show c.q.decision ≠ 1#64 from ac)] at l'
    obtain ⟨x,y,o,call,piece,l36,stack,rest,same,fp⟩ := callInvalid e good key ac l' h m d ptr src
    exact (((close e l36 stack rest same fp).prepend piece).code call).code pre

theorem find (e : Boundary c p s) (good : connected c.q)
    (l : Live c p s t 20) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (a : t.regs.get? .x11 = some c.request) (ix : t.regs.get? .x14 = some (peer c.q)) :
    Complete c p s t (searched c) := by
  obtain ⟨x,y,o,call,piece,l23,r,m,d⟩ := lookup e good l armed mem sp st a ix
  obtain ⟨z,post,live,h,m',d'⟩ := inspect e l23 r m d
  unfold searched
  by_cases key : found c.q
  · rw [if_pos key]
    rw [if_neg (show topic c.q ≠ 18446744073709551615#64 from key)] at live
    exact (((score e good key live h m' d').code post).prepend piece).code call
  · rw [if_neg key]
    have no : ¬(connected c.q ∧ found c.q) := fun g => key g.2
    have miss : topic c.q = 18446744073709551615#64 := Classical.byContradiction key
    rw [if_pos miss] at live
    have last : Complete c p s z (finish c) := by
      apply close e live d' ((locatedRest e).same m')
      · rw [result,reference,if_neg no]
        have a := (spillChange e).set e (ok40 c) (fun _ a => framePart e (i:=40) (by decide) a) (peer c.q)
        have b := a.set e (ok48 c) (fun _ a => framePart e (i:=48) (by decide) a) (topic c.q)
        exact (b.same m').widen fun _ g => .inl g
      · rw [nextFlags,if_neg no]
        exact h.fp
    exact ((last.code post).prepend piece).code call

theorem verified (e : Boundary c p s) : Complete c p s s (route c) := by
  obtain ⟨t,p0,l,r,m,d,st,a,hh,ix⟩ := start e
  unfold route
  by_cases lt : index c.q < c.q.peers.count
  case neg =>
    rw [if_neg lt]
    rw [if_pos (Nat.le_of_not_lt lt)] at l
    exact (unchanged e l r d m (fun h => lt ((connectedIff e.valid).mp h.1).1)).code p0
  rw [if_pos lt,checked]
  rw [if_neg (Nat.not_le_of_gt lt)] at l
  obtain ⟨u,p1,l1,r1,m1,d1,st1,a1,ix1⟩ := checkPeer e lt l r m d st a hh ix
  by_cases good : connected c.q
  · rw [if_pos good]
    have eq : c.q.header (row c.q) = expected c.q := ((connectedIff e.valid).mp good).2
    rw [if_neg (not_not_intro eq)] at l1
    exact ((find e good l1 r1 m1 d1 st1 a1 ix1).code p1).code p0
  · rw [if_neg good]
    have ne : c.q.header (row c.q) ≠ expected c.q := fun h => good ((connectedIff e.valid).mpr ⟨lt,h⟩)
    rw [if_pos ne] at l1
    exact ((unchanged e l1 r1 d1 m1 (fun h => good h.1)).code p1).code p0

end Libp2p.OnPartialScore.RISCV64
