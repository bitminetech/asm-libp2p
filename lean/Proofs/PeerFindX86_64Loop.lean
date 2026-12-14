import Proofs.PeerFindX86_64Attempt
import Proofs.PeerFind

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open VarintLength.X86_64 (ambient)

variable {base sp q row : Val} {id : PeerID} {es : List Entry} {s u t : Cpu} {offset : Nat}

theorem LoopTrace.bound {log : List Observation} (h : LoopTrace base sp q id row es log) :
    log.length ≤ 497 * es.length + 3 := by
  induction es generalizing row log with
  | nil => rw [LoopTrace] at h; rw [h]; exact Nat.le_refl _
  | cons e es ih =>
    rw [LoopTrace] at h
    obtain ⟨a,h,rest⟩ := h
    have n := h.bound
    split at rest
    · rw [rest,List.length_append,List.length_cons]
      have k : (foundEvents base).length = 3 := rfl
      omega
    · obtain ⟨b,k,rfl⟩ := rest
      have m := ih k
      simp only [List.length_append,List.length_cons]
      have k : (advanceEvents base).length = 3 := rfl
      omega

structure Exit (base : Val) (s t : Cpu) (result : Nat) : Prop where
  pc : t.rip = base + 184
  live : t.ms = none
  stack : t.regs.rsp = s.regs.rsp
  output : t.regs.r14 = s.regs.r14
  value : t.regs.rax = BitVec.ofNat 64 result
  env : ambient t = ambient s
  frame : Changes (innerStack s.regs.rsp) 128 s.mem t.mem

theorem exhausted (ctx : Context base id s) (places : Targets base)
    (pc : s.rip = base + 43) (count : s.regs.r13.toNat = 0) :
    ∃ t, Run base (noMatch base) s t ∧ Exit base s t 0 := by
  have empty : s.regs.r13 = 0 := BitVec.eq_of_toNat_eq count
  have test := site14 base s.regs s.mem places.miss
  rw [if_pos empty] at test
  have stop := test.thenBlock (site42 _ _ _) ctx.code.wrapper
  obtain ⟨t,run,⟨atEnd,live,regs,mem⟩,env⟩ := stop s ⟨pc,ctx.live,rfl,rfl⟩ ctx.code.wrapper
  refine ⟨t,run,atEnd,live,?_,?_,?_,env,?_⟩
  · rw [regs]
  · rw [regs]
  · rw [regs]; rfl
  · rw [mem]; exact Changes.refl _ _ _

theorem matched (ctx : Context base id s) (places : Targets base)
    (cursor : s.regs.r12 = s.regs.r15 + BitVec.ofNat 64 offset)
    (pc : u.rip = base + 159) (live : u.ms = none) (keep : Preserved s u) :
    ∃ t, Run base (foundEvents base) u t ∧ Exit base s t offset := by
  have code := ctx.code.keep ctx.stack.code keep.frame
  obtain ⟨t,run,⟨atEnd,ok,regs,mem⟩,env⟩ := found base u.regs u.mem code.wrapper places.done
    u ⟨pc,live,rfl,rfl⟩ code.wrapper
  refine ⟨t,run,atEnd,ok,?_,?_,?_,env.trans keep.env,?_⟩
  · rw [regs]; exact keep.sp
  · rw [regs]; exact keep.r14
  · simp only [regs, keep.r12,keep.r15,cursor]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · rw [mem]; exact keep.frame

theorem advanceContext (ctx : Context base id s) (places : Targets base)
    (cursor : s.regs.r12 = s.regs.r15 + BitVec.ofNat 64 offset)
    (count : s.regs.r13.toNat = es.length + 1)
    (records : Records s.regs.rsp (s.regs.r12 + 184) s.mem es)
    (pc : u.rip = base + 167) (live : u.ms = none) (keep : Preserved s u) :
    ∃ t, Run base (advanceEvents base) u t ∧ Context base id t ∧
      t.rip = base + 43 ∧ t.regs.r12 = t.regs.r15 + BitVec.ofNat 64 (offset + stride) ∧
      t.regs.r13.toNat = es.length ∧ Records t.regs.rsp t.regs.r12 t.mem es ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.r12 = s.regs.r12 + 184 ∧ ambient t = ambient s ∧
      Changes (innerStack s.regs.rsp) 128 s.mem t.mem := by
  have code := ctx.code.keep ctx.stack.code keep.frame
  obtain ⟨t,run,⟨pos,ok,regs,mem⟩,env⟩ := advance base u.regs u.mem code.wrapper places.again
    u ⟨pc,live,rfl,rfl⟩ code.wrapper
  have sp : t.regs.rsp = s.regs.rsp := by rw [regs]; exact keep.sp
  have bx : t.regs.rbx = s.regs.rbx := by rw [regs]; exact keep.rbx
  have row : t.regs.r12 = s.regs.r12 + 184 := by simp only [regs, keep.r12]
  refine ⟨t, run, ⟨mem ▸ code, ?_, ?_, ?_, ok⟩,pos,?_,?_,?_,sp,?_,bx,row,env.trans keep.env,?_⟩
  · rw [sp]; exact ctx.stack
  · rw [sp,bx,mem]; exact ctx.query.keep keep.frame
  · rw [regs]; exact keep.rbp.trans ctx.len
  · rw [row,cursor,BitVec.ofNat_add,BitVec.add_assoc]
    simp only [regs,keep.r15]; rfl
  · simp only [regs, keep.r13]
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ s.regs.r13.toNat; omega), count]
    exact Nat.add_sub_cancel _ _
  · rw [sp,row,mem]; exact records.keep keep.frame
  · rw [regs]; exact keep.r14
  · rw [mem]; exact keep.frame

end Libp2p.PeerFind.X86_64
