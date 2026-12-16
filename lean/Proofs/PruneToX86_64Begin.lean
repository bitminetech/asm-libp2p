import Proofs.PruneToX86_64Memory
namespace Libp2p.PruneTo.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem beginHeader (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s q) t ∧ AtPC s t (b-64) (frame s) (saveLink b s (joined s q)) ∧
      t.regs.rdi = frame s+24 ∧ t.regs.rsi = frame s+96 := by

  have st := (e.stack 0 (by decide)).2
  have st1 := (e.stack 8 (by decide)).2
  have dest := e.canonicalConvert
  have im4 := loaded e (widen (spilled s) (fun _ => Or.inl))
  have h0 : fields s q (s.regs.rsi) := .inl rfl
  have r0 := e.readField _ h0
  have v0 := (original e h0).trans e.inputs.peer
  have h1 : fields s q (s.regs.rsi+8) := .inr (.inl rfl)
  have r1 := e.readField _ h1
  have v1 := (original e h1).trans e.inputs.topic
  have h2 : fields s q (s.regs.rsi+16) := .inr (.inr (.inl rfl))
  have r2 := e.readField _ h2
  have v2 := (original e h2).trans e.inputs.now
  have h3 : fields s q (s.regs.rdi+1352) := .inr (.inr (.inr (.inl rfl)))
  have r3 := e.readField _ h3
  have v3 := (original e h3).trans e.inputs.count
  have h4 : fields s q (s.regs.rdi+1360) := .inr (.inr (.inr (.inr (.inl rfl))))
  have r4 := e.readField _ h4
  have v4 := (original e h4).trans e.inputs.matrix
  have h5 : fields s q (s.regs.rdi+1328) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  have r5 := e.readField _ h5
  have v5 := (original e h5).trans e.inputs.peers
  have h6 : fields s q (s.regs.rdi+1344) := .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  have r6 := e.readField _ h6
  have v6 := (original e h6).trans e.inputs.topics
  have h7 : fields s q (s.regs.rsi+24) := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have r7 := e.readField _ h7
  have v7 := (original e h7).trans e.inputs.duration
  have h8 : fields s q (cell s.regs.rdi q+16) := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))
  have r8 := e.readField _ h8
  have v8 := (original e h8).trans e.inputs.previous

  have g0 := e.writeField (cell s.regs.rdi q+16) rfl
  have d := extension e
  have im0 := loaded e (full d)
  have g1 := (e.stack 72 (by decide)).2
  have d := packed d 72 (by decide) (by decide) (peerOffset q)
  have im1 := loaded e (full d)
  have g2 := (e.stack 80 (by decide)).2
  have d := packed d 80 (by decide) (by decide) (topicOffset q)
  have im2 := loaded e (full d)
  have g3 := (e.stack 24 (by decide)).2
  have d := packed d 24 (by decide) (by decide) q.duration
  have im3 := loaded e (full d)
  have mul := BitVec.mul_comm (word q.topics) (word q.peer)
  have addr1 := BitVec.add_comm (cellOffset q) s.regs.rdi
  have addr2 := BitVec.add_comm (topicOffset q) s.regs.rdi
  have addr3 := BitVec.add_comm (cellOffset q) (s.regs.rdi+16)
  have addr4 := BitVec.add_comm (topicOffset q) (s.regs.rdi+288)
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,cell,cellOffset,topicSlot,topicOffset,peerOffset,slot,spills,deadline,BitVec.lt_def] at st dest r0 v0 r1 v1 r2 v2 r3 v3 r4 v4 r5 v5 r6 v6 r7 v7 r8 v8 g0 im0 g1 im1 g2 im2 g3 im3 st1 im4 mul addr1 addr2 addr3 addr4
  let path : List (Fin 32) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
  have all : Located b s path ∧ trace s path = initial b s q ∧
      (∀ o ∈ initial b s q, permits r o) ∧
      AtPC s (roll s path) (b-64) (frame s) (saveLink b s (joined s q)) ∧
      (roll s path).regs.rdi = frame s+24 ∧ (roll s path).regs.rsi = frame s+96 := by
    simp [path,trace,Located,roll,effect,plus,store,load,callEffect,ShellSize.X86_64.multiplied,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,ShellSize.X86_64.trunc_quad,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,cell,cellOffset,topicSlot,topicOffset,peerOffset,saveLink,slot,spills,joined,extendBackoff,above,deadline,BitVec.lt_def,
      e.codeImage,e.entry,e.live,Kept,initial,AtPC,mul,addr1,addr2,addr3,addr4,
      st,dest,r0,v0,r1,v1,r2,v2,r3,v3,r4,v4,r5,v5,r6,v6,r7,v7,r8,v8,g0,im0,g1,im1,g2,im2,g3,im3,st1,im4]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.PruneTo.X86_64
