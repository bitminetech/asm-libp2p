import Proofs.OnPartialScoreRISCV64Timing
import Proofs.OnPartialScoreRISCV64Bound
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



theorem sameRoute {d : Call} (pub : Public c d) : route c = route d := by
  have f : c.frame = d.frame := by rw [Call.frame,Call.frame,pub.stack]
  have addr := pub.address
  rw [pub.state] at addr
  simp only [route,checked,searched,scored,finish,startPath,checkPath,findPath,inspectPath,
    preparePath,deliverPath,invalidPath,resumePath,exitPath,pub.base,pub.state,pub.input,
    pub.range,pub.status,pub.matchTopic,pub.verdict,addr,f]

theorem samePiece {d : Call} {k : Block} {x y : Machine} {a b : Record} (pub : Public c d)
    (h : Piece c p s t k a) (g : Piece d p x y k b) : a = b := by
  have f : c.frame = d.frame := by rw [Call.frame,Call.frame,pub.stack]
  cases k with
  | code => exact h.2.trans g.2.symm
  | find =>
    obtain ⟨l,_,rfl⟩ := h
    obtain ⟨r,_,rfl⟩ := g
    unfold FindEntry at l
    rw [pub.base,pub.state,pub.input,f] at l ⊢
    have tr : TopicFind.RISCV64.PublicTraceClaim := TopicFind.RISCV64.equal.publicTrace
    obtain ⟨_,_,left,right,eq⟩ := tr _ _ _ _ _ _ _ _ _ _ l r pub.lookup
    exact congrArg Record.find (eq _ _ left right)
  | deliver =>
    obtain ⟨good,key,ac,l,_,_,left,rfl⟩ := h
    obtain ⟨_,_,_,r,_,_,right,rfl⟩ := g
    have call : deliveryCall c = deliveryCall d := by
      rw [deliveryCall,deliveryCall,pub.base,pub.state,f,pub.positive good key ac]
    rw [call] at l left ⊢
    have tr : ScoreDelivery.RISCV64.PublicTraceClaim := ScoreDelivery.RISCV64.equal.publicTrace
    obtain ⟨_,_,_,_,_,_,eq⟩ := tr _ _ _ _ _ l r
    obtain ⟨rfl,rfl,_⟩ := eq _ _ _ _ _ _ left right
    rfl
  | invalid =>
    obtain ⟨good,key,ac,l,_,left,rfl⟩ := h
    obtain ⟨_,_,_,r,_,right,rfl⟩ := g
    have call : invalidCall c = invalidCall d := by
      rw [invalidCall,invalidCall,pub.base,pub.state,f,pub.negative good key ac]
    rw [call] at l left ⊢
    have tr : ScoreInvalid.RISCV64.PublicTraceClaim := ScoreInvalid.RISCV64.equal.publicTrace
    obtain ⟨_,_,_,_,_,eq⟩ := tr _ _ _ _ _ l r
    obtain ⟨rfl,_⟩ := eq _ _ _ _ left right
    rfl

theorem sameChain {d : Call} {ks : List Block} {x y : Machine} {a b : List Record}
    (pub : Public c d) (h : Chain c p s t ks a) (g : Chain d p x y ks b) : a = b := by
  induction ks generalizing s x a b with
  | nil => exact h.2.trans g.2.symm
  | cons k ks ih =>
    obtain ⟨_,_,_,p,rfl,l⟩ := h
    obtain ⟨_,_,_,q,rfl,r⟩ := g
    rw [samePiece pub p q,ih l r]

theorem publicTrace : PublicTraceClaim := by
  intro c d p s t e f pub
  obtain ⟨x,a,left,_⟩ := verified e
  obtain ⟨y,b,right,_⟩ := verified f
  have l := left
  rw [sameRoute pub] at l
  exact ⟨x,y,a,left,by rw [sameChain pub l right]; exact right⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,_,run,_,_,_,_,_,_,_,foot⟩ := verified e
    exact ⟨_,_,run,foot,safe c,TopicFind.RISCV64.equal,ScoreDelivery.RISCV64.equal,ScoreInvalid.RISCV64.equal⟩
  have ref : ReferenceClaim := by
    intro c p s e
    obtain ⟨_,_,run,_,_,_,_,z,f,m,_⟩ := verified e
    exact ⟨_,_,run,z,f,m⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,_,run,h,pc,sp,link,_,f,m,_⟩ := verified e
    exact ⟨_,_,run,h,pc,sp,link,f,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,TopicFind.RISCV64.equal.timing,
    ScoreDelivery.RISCV64.equal.timing,ScoreInvalid.RISCV64.equal.timing,publicTrace⟩,effects⟩
  · intro c p s e
    obtain ⟨_,_,run,h,pc,sp,link,_⟩ := verified e
    exact ⟨_,_,run,h,pc,sp,link⟩
  · intro c p s e
    obtain ⟨_,_,run,_⟩ := verified e
    exact ⟨_,_,run,Nat.le_trans (chainCost run) (routeLimit c),fun _ _ other => chainUnique other run⟩

end Libp2p.OnPartialScore.RISCV64
