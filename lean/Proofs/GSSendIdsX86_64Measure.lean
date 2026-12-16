import Proofs.GSSendIdsX86_64Begin
import Proofs.GSSendIdsSlices
namespace Libp2p.GSSendIds.X86_64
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

theorem sizePart (e : Boundary r b s q) (h : Counting d s t (b+23) old acc (spills s))
    {f : Part} {n : Nat} (room : Room s.regs.rsi d (n+1))
    (len : (read s.mem) (d+56) = f.size) :
    ∃ u, Segment r b t (lengthStart b d) u ∧
      Counting d s u (b+34) f.size (acc+f.size+1) (spills s) := by
  obtain ⟨ip,live,regs,stk,pt,ar,_,tot,mem⟩ := h
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  obtain ⟨l,g1⟩ := fieldSpilled e room.len
  have rl := l.trans len
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk regs mem pt ar tot im rl g1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 62) := [5, 6, 7]
  have all : Located b t path ∧ trace t path = lengthStart b d ∧
      (∀ o ∈ lengthStart b d, permits r o) ∧
      Counting d s (roll t path) (b+34) f.size (acc+f.size+1) (spills s) := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,jump103,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,
      Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept,
      lengthStart,Counting,ip,live,stk,mem,pt,ar,tot,im,rl,g1,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem measureRun (e : Boundary r b s q)
    (h : Counting s.regs.rsi s t (b+23) old 0 (spills s)) :
    ∃ u, Segment r b t (measure b s.regs.rsi q.parts) u ∧
      Counting s.regs.rsi s u (b+47) 0 (rpc q).length (spills s) := by
  obtain ⟨k,xs,eq,_,_⟩ := e.valid.ordered
  have desc := e.fields.desc
  have room := startRoom e.valid s.regs.rsi
  rw [eq] at desc room
  obtain ⟨_,len,_,_⟩ := desc
  obtain ⟨_,p1,h1⟩ := sizePart e h room len
  obtain ⟨u,p2,h2⟩ := outerLoop e (GSRpc.encoding (control k xs).size) h1 (widen (spilled s) (fun _ z => .inl z))
  simp only [show (0 : Word) = 0#64 from rfl,BitVec.zero_add, firstSize] at h2
  simp only [rpc,payload,eq,measure]
  exact ⟨u,p1.append p2,h2⟩

end Libp2p.GSSendIds.X86_64
