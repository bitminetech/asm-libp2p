import Proofs.GSSendSubARM64Lengths
namespace Libp2p.GSSendSub.ARM64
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

theorem saveBodyRun (e : CallBoundary b s q)
    (h : Counting s t (b+44) 0 (topicSize q) (spills s)) :
    ∃ u, Segment b t (saveBody b s) u ∧ Counting s u (b+76) (inner q) (bodySize q+1) (buffered s q) := by
  obtain ⟨ip,live,stk,env,regs,fp,pt,ar,z,d,mem⟩ := h
  have st := widen (spilled s) (Q:=owned s q) (fun _ z => .inl z)
  have im := loaded e st
  have rd56 : peek (spills s) ((arg s)+56) = inner q :=
    (kept (spilled s) (fun x h hs =>
      e.unaliased x (.inl hs) (requestRange (j:=56) (by decide) h))).trans e.fields.subscribe
  have allow56 := (e.request 56 (by decide) (by decide)).1
  have g56 := st.2.1 _ _ allow56
  have rd64 : peek (spills s) ((arg s)+64) = flag (wants q) :=
    (kept (spilled s) (fun x h hs =>
      e.unaliased x (.inl hs) (requestRange (j:=64) (by decide) h))).trans e.fields.wantsBit
  have allow64 := (e.request 64 (by decide) (by decide)).1
  have g64 := st.2.1 _ _ allow64
  have rd72 : peek (spills s) ((arg s)+72) = flag (sends q) :=
    (kept (spilled s) (fun x h hs =>
      e.unaliased x (.inl hs) (requestRange (j:=72) (by decide) h))).trans e.fields.sendsBit
  have allow72 := (e.request 72 (by decide) (by decide)).1
  have g72 := st.2.1 _ _ allow72
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,buffered] at ip live stk env fp pt ar z d mem im rd56 rd64 rd72 g56 g64 g72
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 91) := [11, 12, 13, 14, 15, 16, 17, 18]
  have all : Located b t path ∧ trace b t path = saveBody b s ∧
      Counting s (roll b t path) (b+76) (inner q) (bodySize q+1) (buffered s q) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,pt,ar,z,d,mem,im,rd56,rd64,rd72,g56,g64,g72,bodySize,ambient,other,Kept,saveBody,Counting,buffered,saved,prepare]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem reserveRun (e : CallBoundary b s q) (h : Counting s t (b+88) 0 (rpc q).length (buffered s q)) :
    ∃ u, Segment b t (reservePhase b s) u ∧ Args s u (b+51488) (b+104) (submitted b s q) := by
  obtain ⟨ip,live,stk,env,regs,fp,pt,ar,z,d,mem⟩ := h
  have im := loaded e (widen (bufferOk s q) (inside s q))
  have im1 := loaded e (widen (firstStore s q) (inside s q))
  have im2 := loaded e (widen (preparedOk s q) (inside s q))
  have w1 := (e.request 16 (by decide) (by decide)).2
  have w2 := (e.request 24 (by decide) (by decide)).2
  have g1 := ((bufferOk s q).2.2.1 _ _).trans w1
  have g2 := ((firstStore s q).2.2.1 _ _).trans w2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,saved,prepare,rpc,sized,buffered,Kept] at d ip live stk env fp mem pt ar im im1 im2 g1 g2
  have same := env
  simp [ambient,stk,live] at same
  let path : List (Fin 91) := [22, 23, 24, 25]
  have all : Located b t path ∧ trace b t path = reservePhase b s ∧
      (roll b t path).pc = b+51488 ∧ (roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧ Kept s (roll b t path) ∧ (roll b t path).readReg64 .x29 = frame s ∧ (roll b t path).mem = submitted b s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+104 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,Kept,ambient,same,pt,ar,d,im,im1,im2,g1,g2,reservePhase,saved,prepare,rpc,sized,buffered,submitted]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  obtain ⟨l,tr,pc,lv,st,am,rg,ft,me,pt,ar,lr⟩ := all
  exact ⟨_,tr ▸ l.run,pc,lv,st,am,rg,ft,me,pt,ar,lr⟩

theorem beforeRun (e : CallBoundary b s q) : ∃ t, Segment b s (before b s q) t ∧ Args s t (b+51488) (b+104) (submitted b s q) := by
  obtain ⟨_,p,h⟩ := beginHeader e
  obtain ⟨_,p1,h1⟩ := innerLoop e (GSRpc.encoding (count q)) h (widen (spilled s) (fun _ z => .inl z))
  rw [innerEq q] at h1
  obtain ⟨_,p2,h2⟩ := saveBodyRun e h1
  obtain ⟨_,p3,h3⟩ := outerLoop e (GSRpc.encoding (inner q)) h2 (widen (bufferOk s q) (inside s q))
  rw [outerEq q] at h3
  obtain ⟨t,p4,g⟩ := reserveRun e h3
  exact ⟨t,(((p.append p1).append p2).append p3).append p4,g⟩


end Libp2p.GSSendSub.ARM64
