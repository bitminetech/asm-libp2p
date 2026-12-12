import Proofs.OnAppScoreX86_64Peer

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (Disjoint Span subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

omit placement peerPlacement in
theorem words_apart (base : Val) {x y : Nat} (gap : x + 8 ≤ y) (endFits : y+8 ≤ 2^64) :
    Disjoint (base + BitVec.ofNat 64 x) 8 (base + BitVec.ofNat 64 y) 8 := by
  rintro a ⟨i,hi,p⟩ ⟨j,hj,q⟩
  have equality : BitVec.ofNat 64 (x + i) = BitVec.ofNat 64 (y + j) := by
    apply (BitVec.add_right_inj base).mp
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using p.symm.trans q
  have eqNat := congrArg BitVec.toNat equality
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x+i < 2^64 by omega),
    Nat.mod_eq_of_lt (show y+j < 2^64 by omega)] at eqNat
  omega

omit peerPlacement in
theorem saved_read (base : Val) (s : Cpu) (g : Peer.Geometry)
    (i : Fin 2) : (peerMemory base s g).readSize .q (frame s + BitVec.ofNat 64 (32+8*i.val)) =
      (if i.val = 0 then node s else input s) := by
  let off := 32+8*i.val
  have fit : 104+off+8 ≤ 168 := by have := i.isLt; dsimp [off]; omega
  have code := frame_from_stack s off
  have outside : Disjoint (frame s + BitVec.ofNat 64 off) 8
      (Peer.X86_64.privateStack (ready base s)) 104 := by
    change Disjoint (frame s + BitVec.ofNat 64 off) 8 (childSP s - 96#64) 104
    rw [stack_child, code]
    have separated := MplexHeader.partition (base := stack s) (left := 104) (right := 64) (by decide)
    intro a access child
    have within : Span (stack s + BitVec.ofNat 64 104) 64 a := by
      apply subspan (offset := off) (size := 8) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact access
    exact separated a child within
  have outputAway : Disjoint (frame s + BitVec.ofNat 64 off) 8 (ready base s).regs.rdx 8 := by
    change Disjoint (frame s + BitVec.ofNat 64 off) 8 (frame s + BitVec.ofNat 64 48) 8
    exact words_apart _ (by have := i.isLt; dsimp [off]; omega) (by decide)
  have agree := Peer.X86_64.return_agree (base := leaf base) (g := g) outside outputAway
  unfold peerMemory
  change (Peer.X86_64.returnMemory (leaf base) (ready base s) g).readSize .q (frame s + BitVec.ofNat 64 off) = _
  rw [agree.readWord]
  have childAway : Disjoint (frame s + BitVec.ofNat 64 off) 8 (childSP s) 8 := by
    intro a area pushed
    apply outside a area
    change Span (childSP s - 96#64) 104 a
    rw [stack_child, child_from_stack s] at *
    exact subspan (offset := 96) (by decide) pushed
  change (before base s).readSize .q (frame s + BitVec.ofNat 64 off) = _
  unfold before
  rw [readWord_disjoint _ _ _ _ childAway]
  have cases : i = 0 ∨ i = 1 := by
    have h := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with a | a
    · exact .inl (Fin.ext a)
    · exact .inr (Fin.ext a)
  rcases cases with rfl | rfl
  · change ((s.mem.writeSize .q (frame s + 32#64) (node s)).writeSize .q
        (frame s + 40#64) (input s)).readSize .q (frame s + 32#64) = node s
    rw [readWord_disjoint _ _ _ _ (words_apart (frame s) (x := 32) (y := 40)
      (by decide) (by decide)), readSize_writeSize_q]
  · exact readSize_writeSize_q _ _ _

omit placement peerPlacement in
theorem hit_bounds {s : Cpu} {extent : Nat} {g : Peer.Geometry} (valid : Peer.Valid extent g)
    (hit : result s g ≠ 0#64) :
    ∃ i, i + 8 ≤ extent ∧ i % 8 = 0 ∧ scoreAddress s g = node s + BitVec.ofNat 64 i := by
  have present : Peer.lookup g (header s) (handle s) ≠ 0 := by
    intro h
    exact hit (by simp [result, h])
  let i := Peer.lookup g (header s) (handle s) + fieldOffset
  have selected : update g (header s) ⟨handle s, bits s⟩ = some (i, bits s) := by
    simp [update, i, present]
  have ⟨align, fit, _⟩ := update_in_state valid (header s) ⟨handle s, bits s⟩ selected
  refine ⟨i,fit,align,?_⟩
  unfold scoreAddress result i fieldOffset
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

omit peerPlacement in
def updated (base : Val) (s : Cpu) (g : Peer.Geometry) : Mem :=
  if result s g = 0 then peerMemory base s g
  else (peerMemory base s g).writeSize .q (scoreAddress s g) (bits s)

theorem updated_loaded {base s extent g} (e : Entry base s extent g) :
    HasImage base (updated base s g) := by
  unfold updated
  split
  · exact peer_loaded e
  next hit =>
    obtain ⟨i,fit,_,address⟩ := hit_bounds e.valid hit
    apply image_agree (Agree.writeWord (fun _ _ => rfl) ?_) (peer_loaded e)
    rw [address]
    exact fun a code word => e.stateCode.1 a (subspan fit word) code

omit placement peerPlacement in
theorem caller_word (s : Cpu) : s.regs.rsp = stack s + 160#64 := by
  change s.regs.rsp = s.regs.rsp - 160#64 + 160#64
  rw [BitVec.sub_add_cancel]

theorem return_read {base s extent g} (e : Entry base s extent g) :
    (updated base s g).readSize .q s.regs.rsp = ret s := by
  have before : Agree (peerMemory base s g) s.mem s.regs.rsp 8 := by
    unfold peerMemory
    have loc := caller_word s
    have inner : Disjoint s.regs.rsp 8 (Peer.X86_64.privateStack (ready base s)) 104 := by
      change Disjoint s.regs.rsp 8 (childSP s - 96#64) 104
      rw [stack_child, loc]
      have sep := MplexHeader.partition (base := stack s) (left := 160) (right := 8) (by decide)
      exact fun a hi ⟨i,bound,eq⟩ => sep a ⟨i,by omega,eq⟩ hi
    have out : Disjoint s.regs.rsp 8 (ready base s).regs.rdx 8 := by
      change Disjoint s.regs.rsp 8 (output s) 8
      rw [loc, output_from_stack]
      exact fun a x y => words_apart (stack s) (x := 152) (y := 160) (by decide) (by decide) a y x
    have prior : Agree (OnAppScore.X86_64.before base s) s.mem s.regs.rsp 8 := by
      change Agree (((s.mem.writeSize .q (frame s + 32#64) (node s)).writeSize .q
        (frame s + 40#64) (input s)).writeSize .q (childSP s) (base + 24)) s.mem s.regs.rsp 8
      rw [loc, frame_from_stack s 32, frame_from_stack s 40, child_from_stack s]
      apply Agree.writeWord
      · apply Agree.writeWord
        · refine Agree.writeWord (fun _ _ => rfl) (fun a x y => ?_)
          exact words_apart (stack s) (x := 136) (y := 160) (by decide) (by decide) a y x
        · exact fun a x y => words_apart (stack s) (x := 144) (y := 160) (by decide) (by decide) a y x
      · exact fun a x y => words_apart (stack s) (x := 96) (y := 160) (by decide) (by decide) a y x
    have child := Peer.X86_64.return_agree (base := leaf base) (g := g) inner out
    exact fun a region => (child a region).trans (prior a region)
  unfold updated
  split
  · exact before.readWord
  next hit =>
    obtain ⟨i,fit,_,address⟩ := hit_bounds e.valid hit
    have stays : Disjoint s.regs.rsp 8 (scoreAddress s g) 8 := by
      rw [address, caller_word s]
      exact fun a stk word => e.stateStack a (subspan fit word) (subspan (offset := 160) (by decide) stk)
    exact (before.writeWord stays).readWord

end Libp2p.OnAppScore.X86_64
