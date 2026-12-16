import Proofs.GSSendIdsARM64Begin
import Proofs.GSSendIdsSlices
namespace Libp2p.GSSendIds.ARM64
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

theorem sizePart (e : CallBoundary b s q) (h : Counting d s t (b+24) old acc (spills s))
    {f : Part} {n : Nat} (room : Room (arg s) d (n+1))
    (len : s.mem.read64 (d+56) = f.size) :
    ∃ u, Segment b t (lengthStart b d) u ∧
      Counting d s u (b+36) f.size (acc+f.size+1) (spills s) := by
  obtain ⟨ip,live,stk,env,regs,fp,pt,ar,_,tot,mem⟩ := h
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  obtain ⟨l,g1⟩ := fieldSpilled e room.len
  have rl := l.trans len
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp mem pt ar tot im rl g1
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 57) := [6, 7, 8]
  have all : Located b t path ∧ trace b t path = lengthStart b d ∧
      Counting d s (roll b t path) (b+36) f.size (acc+f.size+1) (spills s) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      lengthStart,Counting,ip,live,stk,env,fp,mem,pt,ar,tot,im,rl,g1,ambient,other,Kept]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem measureRun (e : CallBoundary b s q)
    (h : Counting (arg s) s t (b+24) old 0 (spills s)) :
    ∃ u, Segment b t (measure b (arg s) q.parts) u ∧
      Counting (arg s) s u (b+48) 0 (rpc q).length (spills s) := by
  obtain ⟨k,xs,eq,_,_⟩ := e.valid.ordered
  have desc := e.fields.desc
  have room := startRoom e.valid (arg s)
  rw [eq] at desc room
  obtain ⟨_,len,_,_⟩ := desc
  obtain ⟨_,p1,h1⟩ := sizePart e h room len
  obtain ⟨u,p2,h2⟩ := outerLoop e (GSRpc.encoding (control k xs).size) h1 (widen (spilled s) (fun _ z => .inl z))
  simp only [show (0 : Word) = 0#64 from rfl,BitVec.zero_add, firstSize] at h2
  simp only [rpc,payload,eq,measure]
  exact ⟨u,p1.append p2,h2⟩

end Libp2p.GSSendIds.ARM64
