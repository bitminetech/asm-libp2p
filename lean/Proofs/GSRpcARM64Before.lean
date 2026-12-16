import Proofs.GSRpcARM64Lengths
namespace Libp2p.GSRpc.ARM64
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

def buffered (s : State) (q : Request) := poke (spills s) ((arg s)+32) (body q)
theorem bufferedOk (s : State) (q : Request) : Stable (owned s q) s.mem (buffered s q) :=
  changed (widen (spilled s) (fun _ z => .inl z)) _ _
    (fun _ z => .inr (.inr (requestRange (j:=32) (by decide) z)))

theorem saveBodyRun (e : CallBoundary b s q)
    (h : Counting s t (b+36) 0 (body q) (spills s)) :
    ∃ u, Segment b t (saveBody b s) u ∧ Counting s u (b+44) (body q) (body q) (buffered s q) := by
  obtain ⟨ip,live,stk,env,regs,pt,ar,z,d,mem⟩ := h
  have st := widen (spilled s) (Q:=owned s q) (fun _ z => .inl z)
  have im := loaded e st
  have st1 := changed st ((arg s)+32) (body q) (fun _ z => .inr (.inr (requestRange (j:=32) (by decide) z)))
  have im1 := loaded e st1
  have allow := (e.request 32 (by decide) (by decide)).2
  have grant := st.2.2.1 _ _ |>.trans allow
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,buffered] at ip live stk env pt ar z d mem im im1 grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 52) := [9, 10]
  have all : Located b t path ∧ trace b t path = saveBody b s ∧
      Counting s (roll b t path) (b+44) (body q) (body q) (buffered s q) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,pt,ar,z,d,mem,im,im1,grant,ambient,other,Kept,saveBody,Counting,buffered,saved,prepare]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem reserveRun (e : CallBoundary b s q)
    (h : Counting s t (b+56) 0 (word (total q)) (buffered s q)) :
    ∃ u, Segment b t (reserve b s) u ∧ Args b s u q := by
  obtain ⟨ip,live,stk,env,regs,pt,ar,z,d,mem⟩ := h
  have st := bufferedOk s q
  have im := loaded e st
  have st1 := changed st ((arg s)+8) (word (total q)) (fun _ z => .inr (.inr (requestRange (j:=8) (by decide) z)))
  have im1 := loaded e st1
  have allow := (e.request 8 (by decide) (by decide)).2
  have grant := st.2.2.1 _ _ |>.trans allow
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,buffered] at ip live stk env pt ar z d mem im im1 grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 52) := [14, 15]
  have all : Located b t path ∧ trace b t path = reserve b s ∧
      (roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧ Kept s (roll b t path) ∧ (roll b t path).pc = b-1744 ∧ (roll b t path).mem = saved s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+64 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,pt,ar,z,d,mem,im,im1,grant,ambient,other,Kept,reserve,Counting,buffered,saved,prepare]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  obtain ⟨l,tr,ok,o,j,k,c,w,p,y,g⟩ := all
  exact ⟨_,tr ▸ l.run,⟨ok,o,j,k⟩,c,w,p,y,g⟩

theorem beforeRun (e : CallBoundary b s q) : ∃ t, Segment b s (before b s q) t ∧ Args b s t q := by
  obtain ⟨_,p,h⟩ := beginHeader e
  obtain ⟨_,p1,h1⟩ := innerLoop e (encoding q.length) h (widen (spilled s) (fun _ z => .inl z))
  rw [bodyEq e.valid] at h1
  obtain ⟨_,p2,h2⟩ := saveBodyRun e h1
  obtain ⟨_,p3,h3⟩ := outerLoop e (encoding (body q)) h2 (bufferedOk s q)
  rw [totalEq] at h3
  obtain ⟨t,p4,g⟩ := reserveRun e h3
  exact ⟨t,(((p.append p1).append p2).append p3).append p4,g⟩

end Libp2p.GSRpc.ARM64
