import Proofs.CtlPruneX86_64Removal
import Models.CtlPruneX86_64Leave

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat

private abbrev stickyOnly (flags : BitVec 32) : Prop := flags &&& 0xffc0#32 = 0#32

private theorem sticky_union {a b : BitVec 32} (ha : stickyOnly a) (hb : stickyOnly b) :
    stickyOnly (a ||| b) := by
  unfold stickyOnly at *
  rw [BitVec.and_or_distrib_right, ha, hb]
  rfl

private theorem sticky_round_choices (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    stickyOnly (if p then (if q then 0 else if r then 0x30 else 0x20) else 0x28) := by
  unfold stickyOnly
  split
  · split
    · decide
    · split <;> decide
  · decide

private theorem round_flags_sticky (f : Fmt) (rc : Nat) (neg : Bool) (m : Nat) (e : Int) :
    stickyOnly (roundPack f rc neg m e).2 := by
  unfold roundPack
  change stickyOnly ((if _ then ((_ : Word), if _ then 0 else if _ then 0x30 else 0x20)
    else ((_ : Word), 0x28)).2)
  rw [apply_ite (fun p : Word × BitVec 32 => p.2)]
  exact sticky_round_choices _ _ _

private theorem product_flags_sticky (f : Fmt) (rc : Nat) (a b : Word) :
    stickyOnly (fmul f rc a b).2 := by
  have snan : stickyOnly (if f.isSNaN a || f.isSNaN b then fIE else 0) := by
    split <;> rfl
  have de : stickyOnly (if f.isDenormal a || f.isDenormal b then fDE else 0) := by
    split <;> rfl
  unfold fmul
  dsimp only
  split
  · exact snan
  · split
    · exact snan
    · split
      · split
        · change stickyOnly fIE
          unfold stickyOnly
          decide
        · exact de
      · split
        · exact de
        · generalize sig f a = sa
          generalize sig f b = sb
          cases sa
          cases sb
          exact sticky_union (round_flags_sticky _ _ _ _ _) de


private theorem sumFlags (f : Fmt) (rc : Nat) (sub : Bool) (a b : Word) :
    stickyOnly (faddsub f rc sub a b).2 := by
  have snan : stickyOnly (if f.isSNaN a || f.isSNaN b then fIE else 0) := by
    split <;> rfl
  have de : stickyOnly (if f.isDenormal a || f.isDenormal b then fDE else 0) := by
    split <;> rfl
  unfold faddsub
  dsimp only
  by_cases ha : f.isNaN a
  · rw [if_pos ha]; exact snan
  rw [if_neg ha]
  by_cases hb : f.isNaN b
  · rw [if_pos hb]; exact snan
  rw [if_neg hb]
  by_cases hi : (f.isInf a && f.isInf b) = true
  · rw [if_pos hi]
    split <;> first | exact (show stickyOnly 0 from by decide) | exact (show stickyOnly fIE from by decide)
  rw [if_neg hi]
  by_cases ia : f.isInf a
  · rw [if_pos ia]; exact de
  rw [if_neg ia]
  by_cases ib : f.isInf b
  · rw [if_pos ib]; exact de
  rw [if_neg ib]
  by_cases hz : (f.isZero a && f.isZero b) = true
  · rw [if_pos hz]; exact (show stickyOnly 0 from by decide)
  rw [if_neg hz]
  by_cases zb : f.isZero b
  · rw [if_pos zb]; exact de
  rw [if_neg zb]
  by_cases za : f.isZero a
  · rw [if_pos za]; exact de
  rw [if_neg za]
  generalize sig f a = sa
  generalize sig f b = sb
  rcases sa with ⟨ma,ea⟩
  rcases sb with ⟨mb,eb⟩
  dsimp only
  let d := ea-eb
  generalize (if d.natAbs ≤ f.mw + 3 then
    (if 0 ≤ d then (ma <<< d.toNat,mb,eb) else (ma,mb <<< d.natAbs,ea))
    else if 0 < d then (ma <<< 3,1,ea-3) else (1,mb <<< 3,eb-3) : Nat × Nat × Int) = triple
  rcases triple with ⟨x,y,e⟩
  dsimp only
  generalize (if f.sign a then -(x : Int) else x) + (if f.sign b != sub then -(y : Int) else y) = v
  by_cases hv : (v == 0) = true
  · rw [if_pos hv]; exact de
  rw [if_neg hv]
  exact sticky_union (round_flags_sticky _ _ _ _ _) de


private theorem comparisonFlags (a b : Word) :
    stickyOnly (preFlags binary64 false a b) := by
  unfold preFlags
  split <;> split <;> rfl

private theorem preserveControl (m f : BitVec 32) (ok : stickyOnly f) :
    (m ||| f) &&& 0xffc0#32 = m &&& 0xffc0#32 := by
  unfold stickyOnly at ok
  rw [BitVec.and_or_distrib_right,ok,BitVec.or_zero]

theorem scoringControl (m : BitVec 32) (q : ScoreMeshLeave.Request) :
    ScoreMeshLeave.X86_64.finalFlags m q &&& 0xffc0#32 = m &&& 0xffc0#32 := by
  unfold ScoreMeshLeave.X86_64.finalFlags
  split
  · dsimp only
    split
    · rw [preserveControl _ _ (sumFlags _ _ _ _ _),preserveControl _ _ (product_flags_sticky _ _ _ _),
        preserveControl _ _ (sumFlags _ _ _ _ _),preserveControl _ _ (comparisonFlags _ _)]
    · exact preserveControl _ _ (comparisonFlags _ _)
  · rfl

variable {pos i : Nat}

theorem removeCall (e : Boundary rights c s) (h : Removing c s t pos i)
    (found : CtlPrune.target c.a.q = some i) (active : joined (c.a.q.row i)) :
    ∃ u es, LeaveRun rights c i t u es ∧ Waiting c s u pos i := by
  have hi := targetBound _ found
  have data := h.fresh.records i hi
  rw [← show read t.mem = (view t.mem).read64 from funext (readView _)] at data
  have entry := e.removeEnvironment i found t h.frame h.pc h.live h.stack h.link
    h.cell h.topic (congrArg Prod.snd h.keep) h.clock h.scoring ⟨active,e.geometry.consistent i hi active⟩ data
  obtain ⟨u,run,abi,_,post,flags,foot⟩ := MeshRemove.X86_64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.read x = t.mem.read x :=
    foot x (fun hy => no (removeBytes h found active hy))
  have saved : Slots c s (view u.mem) pos (fields c.a.q) (c.a.cell i) := by
    apply h.saved.keep
    intro x k y hy
    have eq := outside y (shield e k hy)
    exact eq
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have staged := afterRemoval e h found active post
  have frame : Same c s u.mem := by
    exact fun x no => (outside x (sub x no)).trans (h.frame x no)
  obtain ⟨pc,sp,status,reg⟩ := abi
  have stack : u.regs.rsp = c.frame := by rw [sp,h.stack];bv_omega
  have same : kept u = kept t := by
    refine Prod.ext reg ?_
    change u.mxcsr &&& 0xffc0#32 = t.mxcsr &&& 0xffc0#32
    rw [show u.mxcsr = _ from flags]
    exact scoringControl _ _
  exact ⟨u,_,⟨entry,run,rfl,h.stack,h.link,h.cell,h.topic,h.clock,h.scoring⟩,
    ⟨⟨⟨status,frame,same.trans h.keep,saved⟩,pc.trans h.link,stack⟩,staged⟩⟩

end Libp2p.CtlPrune.X86_64
