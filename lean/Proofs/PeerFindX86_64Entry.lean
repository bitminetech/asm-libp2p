import Proofs.PeerFindX86_64Fields
import Models.PeerFindX86_64Layout

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open Discv5.Baseline (Region)
open MplexHeader (Disjoint subspan)
open ByteComparison.X86_64 (leafInput callSlot)
open ByteEquality.X86_64 (leftRegion rightRegion)

variable {base sp left right : Val} {s : Cpu} {m n : Mem}

theorem Loaded.keep {p : Val} {size : Nat} (code : Loaded base m)
    (apart : TextApart base p size) (frame : Changes p size m n) : Loaded base n :=
  ⟨frame.image apart.wrapper code.wrapper, frame.compare apart.comparison code.comparison,
   frame.leaf apart.leaf code.leaf⟩

theorem TextApart.part {p q : Val} {size len : Nat} (apart : TextApart base p size)
    (off : Nat) (pos : q = p + BitVec.ofNat 64 off) (fit : off + len ≤ size) :
    TextApart base q len := by
  subst q
  exact ⟨fun a h k => apart.wrapper a h (subspan fit k),
    fun a h k => apart.comparison a h (subspan fit k),
    fun a h k => apart.leaf a h (subspan fit k)⟩

theorem StackLayout.outputCode (h : StackLayout base sp) : TextApart base (resultPtr sp) 8 :=
  h.code.part 104 (by unfold resultPtr innerStack; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl) (by decide)

theorem StackLayout.descriptorCode (h : StackLayout base sp) : TextApart base (sp + 32) 56 :=
  h.code.part 56 (by unfold innerStack; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl) (by decide)

theorem StackLayout.leafCode (h : StackLayout base sp) : TextApart base (innerStack sp) 8 :=
  h.code.part 0 (BitVec.add_zero _).symm (by decide)

theorem IDLayout.slot (h : IDLayout sp left) : Disjoint left 48 (innerStack sp) 8 := by
  rintro a ha ⟨i,hi,e⟩
  exact h.apart a ha ⟨i,by omega,e⟩

structure Ready (base sp left right x y : Val) (s : Cpu) : Prop where
  pc : s.rip = compareAt base
  live : s.ms = none
  loaded : Loaded base s.mem
  job : s.regs.rdi = jobPtr sp
  lhs : s.regs.rsi = left
  rhs : s.regs.rdx = right
  output : s.regs.rcx = resultPtr sp
  stack : s.regs.rsp = sp - 8
  link : ByteComparison.X86_64.returnAddress s = resume base
  data : Fields s.regs.rdi x y s.mem

variable {x y : Val}

theorem Ready.slot (r : Ready base sp left right x y s) : callSlot s = innerStack sp := by
  rw [callSlot, r.stack]; rfl

theorem Ready.leafFields (r : Ready base sp left right x y s) (h : StackLayout base sp) :
    Fields (leafInput (compareAt base) s).regs.rdi x y (leafInput (compareAt base) s).mem := by
  have frame := (Changes.refl (callSlot s) 8 s.mem).write 0 (by decide)
    (a := callSlot s) (BitVec.add_zero _).symm (innerReturn base)
  exact r.data.keep (frame.agree (by rw [r.job,r.slot]; exact h.slotJob))

theorem Ready.leafEntry (r : Ready base sp left right x y s) (h : StackLayout base sp)
    (places : CodeAddresses base) (a : IDLayout sp left) (b : IDLayout sp right) :
    ByteEquality.X86_64.Entry (innerCode base) (leafInput (compareAt base) s) := by
  let t := leafInput (compareAt base) s
  have slot : t.regs.rsp = innerStack sp := r.slot
  have out : t.regs.rcx = resultPtr sp := r.output
  have job : t.regs.rdi = jobPtr sp := r.job
  have l : t.regs.rsi = left := r.lhs
  have q : t.regs.rdx = right := r.rhs
  have data := (r.leafFields h).job.1
  have lr : leftRegion t = (⟨left,48⟩ : Region) := by
    unfold leftRegion; rw [l, data]; rfl
  have rr : rightRegion t = (⟨right,48⟩ : Region) := by
    unfold rightRegion; rw [q, data]; rfl
  have ret : ByteEquality.X86_64.returnAddress t = innerReturn base :=
    ByteComparison.X86_64.leaf_return _ _
  have frame := (Changes.refl (callSlot s) 8 s.mem).write 0 (by decide)
    (a := callSlot s) (BitVec.add_zero _).symm (innerReturn base)
  have code := r.loaded.keep (by rw [r.slot]; exact h.leafCode) frame
  change ByteEquality.X86_64.Entry _ t
  refine ⟨?_, r.live, code.leaf, places.innerSites, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change innerCode base = innerCode base + 0#64
    exact (BitVec.add_zero _).symm
  · rw [ret]; exact places.sites 21
  · rw [ret]; exact places.innerExternal
  · rw [slot]; exact h.stackAlign
  · rw [job]; exact h.descriptorAlign
  · rw [l]; exact a.align
  · rw [q]; exact b.align
  · rw [out]; exact h.outputAlign
  · unfold ByteEquality.X86_64.jobRegion; rw [job]
    have fit : (jobPtr sp).toNat + 48 ≤ 2^64 := h.descriptorFit
    change (jobPtr sp).toNat + 40 ≤ 2^64
    omega
  · rw [lr]; exact a.fit
  · rw [rr]; exact b.fit
  · unfold ByteEquality.X86_64.resultRegion; rw [out]; exact h.outFit
  · unfold ByteEquality.X86_64.stackRegion; rw [slot]; exact h.slotFit
  · unfold ByteEquality.X86_64.resultRegion ByteEquality.X86_64.jobRegion
    rw [out,job]; exact h.outJob
  · unfold ByteEquality.X86_64.resultRegion; rw [out,lr]; exact a.output
  · unfold ByteEquality.X86_64.resultRegion; rw [out,rr]; exact b.output
  · rw [out]
    intro i hi j hj eq
    exact h.outputCode.leaf _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  · rw [slot,out]; exact h.leafReturn

end Libp2p.PeerFind.X86_64
