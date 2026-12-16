import Proofs.PruneToARM64Memory
namespace Libp2p.PruneTo.ARM64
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
    ∃ t, Segment b s (initial b s q) t ∧ AtPC s t (b-64) (joined s q) ∧
      t.readReg64 .lr = b+120 ∧ ptr t = frame s+24 ∧ arg t = frame s+96 := by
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
  have h7 : fields s q (arg s+24) := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have r7 := (spilled s).2.1 _ _ (e.read _ h7)
  have v7 := (original e h7).trans e.inputs.duration
  have h8 : fields s q (cell (ptr s) q+16) := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))
  have r8 := (spilled s).2.1 _ _ (e.read _ h8)
  have v8 := (original e h8).trans e.inputs.previous

  have pair := widen (firstPair s) (Q:=owned s q) (fun _ => Or.inl)
  have w2 := (pair.2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have im5 := loaded e pair
  have c0 : changes s q (cell (ptr s) q+16) := rfl
  have g0 := ((full d0).2.2.1 _ _).trans (e.write _ c0)
  have d1 := extension e
  have g1 := ((full d1).2.2.1 _ _).trans (e.stack 72 (by decide)).2
  have d2 := packed d1 72 (by decide) (by decide) (peerOffset q)
  have g2 := ((full d2).2.2.1 _ _).trans (e.stack 80 (by decide)).2
  have d3 := packed d2 80 (by decide) (by decide) (topicOffset q)
  have g3 := ((full d3).2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have d4 := packed d3 24 (by decide) (by decide) q.duration
  have im0 := loaded e (full d0)
  have im1 := loaded e (full d1)
  have im2 := loaded e (full d2)
  have im3 := loaded e (full d3)
  have im4 := loaded e (full d4)
  have plus (a b : Word) : b + a = a + b := BitVec.add_comm b a
  have mul1 : word q.topic + word q.peer * word q.topics =
      word q.peer * word q.topics + word q.topic := plus _ _
  have mul2 : word q.matrix + (word q.peer * word q.topics + word q.topic) * 64 =
      (word q.peer * word q.topics + word q.topic) * 64 + word q.matrix := plus _ _
  have mul3 : word q.peerStart + word q.peer * 184 = word q.peer * 184 + word q.peerStart := plus _ _
  have mul4 : word q.topicStart + word q.topic * 456 = word q.topic * 456 + word q.topicStart := plus _ _
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,cell,cellOffset,topicSlot,topicOffset,peerOffset,deadline] at al sp w0 w1 r0 v0 r1 v1 r2 v2 r3 v3 r4 v4 r5 v5 r6 v6 r7 v7 r8 v8 g0 g1 g2 g3 w2 im0 im1 im2 im3 im4 im5
  have mul6 : word q.matrix + ((word q.peer * word q.topics + word q.topic) * 64 + 16) =
      (word q.peer * word q.topics + word q.topic) * 64 + (word q.matrix + 16) := by
    rw [← BitVec.add_assoc,mul2,BitVec.add_assoc]
  simp [word] at mul1 mul2 mul3 mul4 mul6
  let path : List (Fin 35) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
  have all : Located b s path ∧ trace b s path = initial b s q ∧
      AtPC s (roll b s path) (b-64) (joined s q) ∧ (roll b s path).readReg64 .lr = b+120 ∧
      ptr (roll b s path) = frame s+24 ∧ arg (roll b s path) = frame s+96 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,cell,cellOffset,topicSlot,topicOffset,peerOffset,
      e.code,e.start,e.running,ambient,Kept,initial,AtPC,joined,extendBackoff,above,deadline,mul1,mul2,mul3,mul4,mul6,
      al,sp,w0,w1,r0,v0,r1,v1,r2,v2,r3,v3,r4,v4,r5,v5,r6,v6,r7,v7,r8,v8,g0,g1,g2,g3,w2,im0,im1,im2,im3,im4,im5]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide),keepSmall hi 8#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.PruneTo.ARM64
