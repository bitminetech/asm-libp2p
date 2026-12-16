import Proofs.MeshAddX86_64Memory
namespace Libp2p.MeshAdd.X86_64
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
    ∃ t, Segment r b s (initial b s q) t ∧ AtPC s t (b-11104) (frame s) (save b s (joined s q)) ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi := by
  have d := unchanged s.mem (owned s q)
  have st := e.stack.2
  have dest := e.canonicalBody
  have r0 := e.readField (s.regs.rsi) (.inl rfl)
  have v0 := e.inputs.peer
  have r1 := e.readField (s.regs.rsi+8) (.inr (.inl rfl))
  have v1 := e.inputs.topic
  have r2 := e.readField (s.regs.rsi+16) (.inr (.inr (.inl rfl)))
  have v2 := e.inputs.now
  have r3 := e.readField (s.regs.rdi+1352) (.inr (.inr (.inr (.inl rfl))))
  have v3 := e.inputs.count
  have r4 := e.readField (s.regs.rdi+1360) (.inr (.inr (.inr (.inr (.inl rfl)))))
  have v4 := e.inputs.matrix
  have r5 := e.readField (s.regs.rdi+1328) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  have v5 := e.inputs.peers
  have r6 := e.readField (s.regs.rdi+1344) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have v6 := e.inputs.topics
  have r7 := e.readField (cell s.regs.rdi q) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have v7 := e.inputs.flags
  have r8 := e.readField (topicSlot s.regs.rdi q+288) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl)))))))))
  have v8 := e.inputs.mesh
  have c0 : changes s q (cell s.regs.rdi q) := .inl rfl
  have g0 := e.writeField _ c0
  have d := edit e d c0 (q.membership ||| 2)
  have im0 := loaded e d
  have c1 : changes s q (cell s.regs.rdi q+8) := .inr (.inl rfl)
  have g1 := e.writeField _ c1
  have d := edit e d c1 (q.now)
  have im1 := loaded e d
  have c2 : changes s q (topicSlot s.regs.rdi q+288) := .inr (.inr (.inl rfl))
  have g2 := e.writeField _ c2
  have d := edit e d c2 (q.mesh+1)
  have im2 := loaded e d
  have c3 : changes s q (s.regs.rsi+40) := .inr (.inr (.inr (.inl rfl)))
  have g3 := e.writeField _ c3
  have d := edit e d c3 (peerOffset q)
  have im3 := loaded e d
  have c4 : changes s q (s.regs.rsi+48) := .inr (.inr (.inr (.inr (rfl))))
  have g4 := e.writeField _ c4
  have d := edit e d c4 (topicOffset q)
  have im4 := loaded e d
  have mul := BitVec.mul_comm (word q.topics) (word q.peer)
  have addr1 := BitVec.add_comm (cellOffset q) s.regs.rdi
  have addr2 := BitVec.add_comm (topicOffset q) s.regs.rdi
  have addr3 := BitVec.add_comm (cellOffset q) (s.regs.rdi+8)
  have addr4 := BitVec.add_comm (topicOffset q) (s.regs.rdi+288)
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,cell,cellOffset,topicSlot,topicOffset,peerOffset] at st dest r0 v0 r1 v1 r2 v2 r3 v3 r4 v4 r5 v5 r6 v6 r7 v7 r8 v8 g0 im0 g1 im1 g2 im2 g3 im3 g4 im4 mul addr1 addr2 addr3 addr4
  let path : List (Fin 28) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
  have all : Located b s path ∧ trace s path = initial b s q ∧
      (∀ o ∈ initial b s q, permits r o) ∧
      AtPC s (roll s path) (b-11104) (frame s) (save b s (joined s q)) ∧
      (roll s path).regs.rdi = s.regs.rdi ∧ (roll s path).regs.rsi = s.regs.rsi := by
    simp [path,trace,Located,roll,effect,plus,store,load,callEffect,ShellSize.X86_64.multiplied,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,ShellSize.X86_64.trunc_quad,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,cell,cellOffset,topicSlot,topicOffset,peerOffset,save,joined,joinMesh,
      e.codeImage,e.entry,e.live,Kept,initial,AtPC,mul,addr1,addr2,addr3,addr4,
      st,dest,r0,v0,r1,v1,r2,v2,r3,v3,r4,v4,r5,v5,r6,v6,r7,v7,r8,v8,g0,im0,g1,im1,g2,im2,g3,im3,g4,im4]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.MeshAdd.X86_64
