import Proofs.GSSendPartialX86_64Begin
import Proofs.GSSendPartialSlices
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




open GSRpc (code emit encoding emit_append)


theorem fieldSpilled (e : Boundary r b s q) {x : Word} (h : FieldSlot s.regs.rsi x) :
    peek (spills s) x = (read s.mem) x ∧ r.read x 8 := by
  obtain ⟨i,_,hi,al,rfl⟩ := h
  exact ⟨kept (spilled s) (fun y hy z => e.unaliased y (.inl z) (requestRange hi hy)),(e.request i al hi).1⟩

variable {d acc old : Word}

theorem sizeStop (e : Boundary r b s q) (h : Counting d s t (b+23) old acc (spills s))
    (room : Room s.regs.rsi d 0) (key : (read s.mem) (d+48) = 0) :
    ∃ u, Segment r b t (sizeKey b d) u ∧ Counting d s u (b+62) 0 acc (spills s) := by
  obtain ⟨ip,live,regs,stk,pt,ar,_,tot,mem⟩ := h
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  obtain ⟨k,g⟩ := fieldSpilled e room.key
  have rd := k.trans key
  have cj := e.c62
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk regs mem pt ar tot im rd g cj
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [5, 6, 7]
  have all : Located b t path ∧ trace t path = sizeKey b d ∧
      (∀ o ∈ sizeKey b d, permits r o) ∧
      Counting d s (roll t path) (b+62) 0 acc (spills s) := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,jump39,jump98,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,
      Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept,
      sizeKey,Counting,ip,live,stk,mem,pt,ar,tot,im,rd,g,cj,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem sizePart (e : Boundary r b s q) (h : Counting d s t (b+23) old acc (spills s))
    {f : Part} {n : Nat} (room : Room s.regs.rsi d (n+1))
    (key : (read s.mem) (d+48) = f.tag) (len : (read s.mem) (d+56) = f.size) :
    ∃ u, Segment r b t (sizeKey b d ++ lengthStart b d) u ∧
      Counting d s u (b+43) f.size (acc+f.size+1) (spills s) := by
  obtain ⟨ip,live,regs,stk,pt,ar,_,tot,mem⟩ := h
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  obtain ⟨k,g⟩ := fieldSpilled e room.key
  obtain ⟨l,g1⟩ := fieldSpilled e room.len
  have rd := k.trans key
  have rl := l.trans len
  have ne : f.tag ≠ 0#64 := tagNZ f
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk regs mem pt ar tot im rd g rl g1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [5, 6, 7, 8, 9, 10]
  have all : Located b t path ∧ trace t path = sizeKey b d ++ lengthStart b d ∧
      (∀ o ∈ sizeKey b d ++ lengthStart b d, permits r o) ∧
      Counting d s (roll t path) (b+43) f.size (acc+f.size+1) (spills s) := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,jump39,jump98,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,
      Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept,
      sizeKey,lengthStart,Counting,ne,ip,live,stk,mem,pt,ar,tot,im,rd,g,rl,g1,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem sizeContinue (e : Boundary r b s q) (h : Counting d s t (b+56) 0 acc (spills s)) :
    ∃ u, Segment r b t (sizeNext b) u ∧ Counting (d+24) s u (b+23) 0 acc (spills s) := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,tot,mem⟩ := h
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  have cj := e.c23
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk regs mem pt ar tot im z cj
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [15, 16]
  have all : Located b t path ∧ trace t path = sizeNext b ∧
      (∀ o ∈ sizeNext b, permits r o) ∧
      Counting (d+24) s (roll t path) (b+23) 0 acc (spills s) := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,jump39,jump98,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,
      Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept,
      sizeNext,Counting,ip,live,stk,mem,pt,ar,tot,im,z,cj,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem measureRun (e : Boundary r b s q) (fs : List Part)
    (h : Counting d s t (b+23) old acc (spills s))
    (room : Room s.regs.rsi d fs.length) (desc : Descriptors (read s.mem) d fs) :
    ∃ u d', Segment r b t (measure b d fs) u ∧
      Counting d' s u (b+62) 0 (acc + word (pack fs).length) (spills s) := by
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

end Libp2p.GSSendPartial.X86_64
