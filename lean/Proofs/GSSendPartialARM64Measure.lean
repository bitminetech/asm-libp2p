import Proofs.GSSendPartialARM64Begin
import Proofs.GSSendPartialSlices
namespace Libp2p.GSSendPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

open GSRpc (code emit encoding emit_append)


theorem fieldSpilled (e : CallBoundary b s q) {x : Word} (h : FieldSlot (arg s) x) :
    peek (spills s) x = s.mem.read64 x ∧ (spills s).canRead x 8 = true := by
  obtain ⟨i,_,hi,al,rfl⟩ := h
  exact ⟨kept (spilled s) (fun y hy z => e.unaliased y (.inl z) (requestRange hi hy)),(spilled s).2.1 _ _ (e.request i al hi).1⟩

variable {d acc old : Word}

theorem sizeStop (e : CallBoundary b s q) (h : Counting d s t (b+24) old acc (spills s))
    (room : Room (arg s) d 0) (key : s.mem.read64 (d+48) = 0) :
    ∃ u, Segment b t (sizeKey b d) u ∧ Counting d s u (b+64) 0 acc (spills s) := by
  obtain ⟨ip,live,stk,env,regs,fp,pt,ar,_,tot,mem⟩ := h
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  obtain ⟨k,g⟩ := fieldSpilled e room.key
  have rd := k.trans key
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp mem pt ar tot im rd g
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 61) := [6, 7]
  have all : Located b t path ∧ trace b t path = sizeKey b d ∧
      Counting d s (roll b t path) (b+64) 0 acc (spills s) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      sizeKey,Counting,ip,live,stk,env,fp,mem,pt,ar,tot,im,rd,g,ambient,other,Kept]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem sizePart (e : CallBoundary b s q) (h : Counting d s t (b+24) old acc (spills s))
    {f : Part} {n : Nat} (room : Room (arg s) d (n+1))
    (key : s.mem.read64 (d+48) = f.tag) (len : s.mem.read64 (d+56) = f.size) :
    ∃ u, Segment b t (sizeKey b d ++ lengthStart b d) u ∧
      Counting d s u (b+44) f.size (acc+f.size+1) (spills s) := by
  obtain ⟨ip,live,stk,env,regs,fp,pt,ar,_,tot,mem⟩ := h
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  obtain ⟨k,g⟩ := fieldSpilled e room.key
  obtain ⟨l,g1⟩ := fieldSpilled e room.len
  have rd := k.trans key
  have rl := l.trans len
  have ne : f.tag ≠ 0#64 := tagNZ f
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp mem pt ar tot im rd g rl g1
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 61) := [6, 7, 8, 9, 10]
  have all : Located b t path ∧ trace b t path = sizeKey b d ++ lengthStart b d ∧
      Counting d s (roll b t path) (b+44) f.size (acc+f.size+1) (spills s) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      sizeKey,lengthStart,Counting,ne,ip,live,stk,env,fp,mem,pt,ar,tot,im,rd,g,rl,g1,ambient,other,Kept]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem sizeContinue (e : CallBoundary b s q) (h : Counting d s t (b+56) 0 acc (spills s)) :
    ∃ u, Segment b t (sizeNext b) u ∧ Counting (d+24) s u (b+24) 0 acc (spills s) := by
  obtain ⟨ip,live,stk,env,regs,fp,pt,ar,z,tot,mem⟩ := h
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp mem pt ar tot im z
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 61) := [14, 15]
  have all : Located b t path ∧ trace b t path = sizeNext b ∧
      Counting (d+24) s (roll b t path) (b+24) 0 acc (spills s) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      sizeNext,Counting,ip,live,stk,env,fp,mem,pt,ar,tot,im,z,ambient,other,Kept]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem measureRun (e : CallBoundary b s q) (fs : List Part)
    (h : Counting d s t (b+24) old acc (spills s))
    (room : Room (arg s) d fs.length) (desc : Descriptors s.mem.read64 d fs) :
    ∃ u d', Segment b t (measure b d fs) u ∧
      Counting d' s u (b+64) 0 (acc + word (pack fs).length) (spills s) := by
  induction fs generalizing d old acc t with
  | nil =>
    obtain ⟨u,p,j⟩ := sizeStop e h room desc
    exact ⟨u,d,p,by simpa [pack,word,GSRpc.word,GSAlloc.word] using j⟩
  | cons f fs ih =>
    obtain ⟨key,len,_,ds⟩ := desc
    obtain ⟨_,p1,h1⟩ := sizePart e h room key len
    obtain ⟨_,p2,h2⟩ := outerLoop e (GSRpc.encoding f.size) h1 (widen (spilled s) (fun _ z => .inl z))
    obtain ⟨_,p3,h3⟩ := sizeContinue e h2
    obtain ⟨u,d',p4,h4⟩ := ih h3 room.next ds
    rw [addSize] at h4
    exact ⟨u,d',((p1.append p2).append p3).append p4,h4⟩

end Libp2p.GSSendPartial.ARM64
