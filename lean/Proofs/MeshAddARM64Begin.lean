import Proofs.MeshAddARM64Memory
namespace Libp2p.MeshAdd.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem beginHeader (e : CallBoundary b s q) :
    ∃ t, Segment b s (initial b s q) t ∧ AtPC s t (b-9984) (joined s q) ∧
      t.readReg64 .lr = b+112 ∧ ptr t = ptr s ∧ arg t = arg s := by
  have d0 : Saved s q (spills s) := unchanged _ _
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have h0 : fields s q ((arg s)) := .inl rfl
  have r0 := (spilled s).2.1 _ _ (e.read _ h0)
  have v0 := (original e h0).trans e.inputs.peer
  have h1 : fields s q ((arg s)+8) := .inr (.inl rfl)
  have r1 := (spilled s).2.1 _ _ (e.read _ h1)
  have v1 := (original e h1).trans e.inputs.topic
  have h2 : fields s q ((arg s)+16) := .inr (.inr (.inl rfl))
  have r2 := (spilled s).2.1 _ _ (e.read _ h2)
  have v2 := (original e h2).trans e.inputs.now
  have h3 : fields s q ((ptr s)+1352) := .inr (.inr (.inr (.inl rfl)))
  have r3 := (spilled s).2.1 _ _ (e.read _ h3)
  have v3 := (original e h3).trans e.inputs.count
  have h4 : fields s q ((ptr s)+1360) := .inr (.inr (.inr (.inr (.inl rfl))))
  have r4 := (spilled s).2.1 _ _ (e.read _ h4)
  have v4 := (original e h4).trans e.inputs.matrix
  have h5 : fields s q ((ptr s)+1328) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  have r5 := (spilled s).2.1 _ _ (e.read _ h5)
  have v5 := (original e h5).trans e.inputs.peers
  have h6 : fields s q ((ptr s)+1344) := .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  have r6 := (spilled s).2.1 _ _ (e.read _ h6)
  have v6 := (original e h6).trans e.inputs.topics
  have h7 : fields s q (cell (ptr s) q) := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have r7 := (spilled s).2.1 _ _ (e.read _ h7)
  have v7 := (original e h7).trans e.inputs.flags
  have h8 : fields s q (topicSlot (ptr s) q+288) := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))
  have r8 := (spilled s).2.1 _ _ (e.read _ h8)
  have v8 := (original e h8).trans e.inputs.mesh
  have c0 : changes s q (cell (ptr s) q) := .inl rfl
  have g0 := ((full d0).2.2.1 _ _).trans (e.write _ c0)
  have d1 : Saved s q _ := changed d0 _ (q.membership ||| 2) (part e (.inr c0))
  have c1 : changes s q (cell (ptr s) q+8) := .inr (.inl rfl)
  have g1 := ((full d1).2.2.1 _ _).trans (e.write _ c1)
  have d2 : Saved s q _ := changed d1 _ (q.now) (part e (.inr c1))
  have c2 : changes s q (topicSlot (ptr s) q+288) := .inr (.inr (.inl rfl))
  have g2 := ((full d2).2.2.1 _ _).trans (e.write _ c2)
  have d3 : Saved s q _ := changed d2 _ (q.mesh+1) (part e (.inr c2))
  have c3 : changes s q ((arg s)+40) := .inr (.inr (.inr (.inl rfl)))
  have g3 := ((full d3).2.2.1 _ _).trans (e.write _ c3)
  have d4 : Saved s q _ := changed d3 _ (peerOffset q) (part e (.inr c3))
  have c4 : changes s q ((arg s)+48) := .inr (.inr (.inr (.inr (rfl))))
  have g4 := ((full d4).2.2.1 _ _).trans (e.write _ c4)
  have d5 : Saved s q _ := changed d4 _ (topicOffset q) (part e (.inr c4))
  have im0 := loaded e (full d0)
  have im1 := loaded e (full d1)
  have im2 := loaded e (full d2)
  have im3 := loaded e (full d3)
  have im4 := loaded e (full d4)
  have im5 := loaded e (full d5)
  have plus (a b : Word) : b + a = a + b := BitVec.add_comm b a
  have mul1 : word q.topic + word q.peer * word q.topics =
      word q.peer * word q.topics + word q.topic := plus _ _
  have mul2 : word q.matrix + (word q.peer * word q.topics + word q.topic) * 64 =
      (word q.peer * word q.topics + word q.topic) * 64 + word q.matrix := plus _ _
  have mul3 : word q.peerStart + word q.peer * 184 = word q.peer * 184 + word q.peerStart := plus _ _
  have mul4 : word q.topicStart + word q.topic * 456 = word q.topic * 456 + word q.topicStart := plus _ _
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,cell,cellOffset,topicSlot,topicOffset,peerOffset] at al sp w0 w1 r0 v0 r1 v1 r2 v2 r3 v3 r4 v4 r5 v5 r6 v6 r7 v7 r8 v8 g0 g1 g2 g3 g4 im0 im1 im2 im3 im4 im5
  have mul5 : word q.topicStart + (word q.topic * 456 + 288) =
      word q.topic * 456 + (word q.topicStart + 288) := by rw [← BitVec.add_assoc,mul4,BitVec.add_assoc]
  have mul6 : word q.matrix + ((word q.peer * word q.topics + word q.topic) * 64 + 8) =
      (word q.peer * word q.topics + word q.topic) * 64 + (word q.matrix + 8) := by
    rw [← BitVec.add_assoc,mul2,BitVec.add_assoc]
  simp [word] at mul1 mul2 mul3 mul4 mul5 mul6
  let path : List (Fin 30) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
  have all : Located b s path ∧ trace b s path = initial b s q ∧
      AtPC s (roll b s path) (b-9984) (joined s q) ∧ (roll b s path).readReg64 .lr = b+112 ∧
      ptr (roll b s path) = ptr s ∧ arg (roll b s path) = arg s := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,cell,cellOffset,topicSlot,topicOffset,peerOffset,
      e.code,e.start,e.running,ambient,Kept,initial,AtPC,joined,joinMesh,mul1,mul2,mul3,mul4,mul5,mul6,
      al,sp,w0,w1,r0,v0,r1,v1,r2,v2,r3,v3,r4,v4,r5,v5,r6,v6,r7,v7,r8,v8,g0,g1,g2,g3,g4,im0,im1,im2,im3,im4,im5]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide),keepSmall hi 8#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.MeshAdd.ARM64
