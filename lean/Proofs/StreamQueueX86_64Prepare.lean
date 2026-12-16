import Proofs.StreamQueueX86_64Check
namespace Libp2p.StreamQueue.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def Prepared (b : Word) (s t : Cpu) (q : Request) :=
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = b+93 ∧
  t.mem = writeWord (postAlloc b s q) (link (ptr s) q) q.offset ∧
  ptr t = ptr s ∧ src t = src s ∧ t.regs.r8 = q.offset ∧
  t.regs.r9 = StreamQueue.slot (ptr s) q ∧ t.regs.r10 = word q.count ∧
  t.regs.rax = word q.pending

theorem linkStable (v : Valid q) (nz : q.offset ≠ 0) (b : Word) (s : Cpu) :
    Stable (owned s q) s.mem (writeWord (postAlloc b s q) (link (ptr s) q) q.offset) :=
  wordStable (widenBefore (allocStable v b s)) (fun _ x => .inr (.inr ⟨nz,.inl x⟩))

theorem headPath (e : Boundary r b s q) (nz : q.offset ≠ 0)
    (tail : q.tail = none) (h : Ready b s t q) :
    ∃ u, Segment r b t (inspectTrace b s q ++ attachTrace b s q) u ∧ Prepared b s u q := by
  obtain ⟨⟨live,kept⟩,sp,pc,mem,p,key,source,off⟩ := h
  have st := allocStable e.valid b s
  have im := loaded e (widenBefore st)
  have im2 := loaded e (linkStable e.valid nz b s)
  have v0 := (keep st e.rowApart).trans e.data.stream
  have v1 := (keep st e.countApart).trans e.data.count
  have v2 := (keep st e.tailApart).trans e.data.tail
  have v3 := (keep st e.totalApart).trans e.data.pending
  have edge : link (ptr s) q = StreamQueue.slot (ptr s) q+88 := by
    simp [link,Request.link,tail,StreamQueue.slot,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [tail] at v2
  change _ = 18446744073709551615#64 at v2
  have jump := e.joinPC
  have branchPC := e.linkPC
  have flip : word q.stream + s.regs.rdi = s.regs.rdi + word q.stream := BitVec.add_comm ..
  rw [edge] at im2
  simp [ptr,arg,src,StreamQueue.slot,writeWord,BitVec.add_assoc] at v0 v1 v2 v3 im2 p key source off edge jump branchPC
  let xs : List (Fin 41) := [14, 15, 16, 17, 18, 19, 20, 21, 22]
  have check : Located b t xs ∧ trace t xs = (inspectTrace b s q ++ attachTrace b s q) ∧
      Prepared b s (roll t xs) q := by
    simp [Fixed,Kept,xs,roll,trace,Located,effect,load,store,plus,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,writeWord,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,OnStreamClose.X86_64.neFlag,
      ptr,arg,src,live,pc,sp,im,
      Prepared,inspectTrace,attachTrace,headTrace,tailTrace,tail,StreamQueue.slot,mem,p,key,source,off,edge,im2,
      v0,v1,v2,v3,jump,branchPC,flip]
    exact kept
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    have wh := e.linkW nz
    simp [inspectTrace,attachTrace,headTrace,tailTrace,tail,permits]
    exact ⟨e.rowR,e.countR,e.tailR,e.totalR,by simpa [edge,ptr,StreamQueue.slot,BitVec.add_assoc] using wh⟩
  have run := loc.run e.code grant
  rw [tr] at run
  exact ⟨_,run,ready⟩

theorem tailPath (e : Boundary r b s q) (nz : q.offset ≠ 0)
    {z : Nat} (tail : q.tail = some z) (h : Ready b s t q) :
    ∃ u, Segment r b t (inspectTrace b s q ++ attachTrace b s q) u ∧ Prepared b s u q := by
  obtain ⟨⟨live,kept⟩,sp,pc,mem,p,key,source,off⟩ := h
  have st := allocStable e.valid b s
  have im := loaded e (widenBefore st)
  have im2 := loaded e (linkStable e.valid nz b s)
  have v0 := (keep st e.rowApart).trans e.data.stream
  have v1 := (keep st e.countApart).trans e.data.count
  have v2 := (keep st e.tailApart).trans e.data.tail
  have v3 := (keep st e.totalApart).trans e.data.pending
  have edge : link (ptr s) q = ptr s+word z := by
    simp [link,Request.link,tail,StreamQueue.slot,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [tail] at v2
  change _ = word z at v2
  have nonnil : word z ≠ 18446744073709551615#64 := tailNotNil e.valid tail
  have jump := e.joinPC
  have branchPC := e.linkPC
  have flip : word q.stream + s.regs.rdi = s.regs.rdi + word q.stream := BitVec.add_comm ..
  rw [edge] at im2
  simp [ptr,arg,src,StreamQueue.slot,writeWord,BitVec.add_assoc] at v0 v1 v2 v3 im2 p key source off edge jump branchPC
  have back : word z + s.regs.rdi = s.regs.rdi + word z := BitVec.add_comm ..
  let xs : List (Fin 41) := [14, 15, 16, 17, 18, 19, 20, 23, 24]
  have check : Located b t xs ∧ trace t xs = (inspectTrace b s q ++ attachTrace b s q) ∧
      Prepared b s (roll t xs) q := by
    simp [Fixed,Kept,xs,roll,trace,Located,effect,load,store,plus,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,writeWord,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,OnStreamClose.X86_64.neFlag,
      ptr,arg,src,live,pc,sp,im,
      Prepared,inspectTrace,attachTrace,headTrace,tailTrace,tail,StreamQueue.slot,mem,p,key,source,off,edge,im2,
      v0,v1,v2,v3,jump,branchPC,flip,back,nonnil]
    exact kept
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    have wh := e.linkW nz
    simp [inspectTrace,attachTrace,headTrace,tailTrace,tail,permits]
    exact ⟨e.rowR,e.countR,e.tailR,e.totalR,by simpa [edge,ptr,StreamQueue.slot,BitVec.add_assoc] using wh⟩
  have run := loc.run e.code grant
  rw [tr] at run
  exact ⟨_,run,ready⟩


end Libp2p.StreamQueue.X86_64
