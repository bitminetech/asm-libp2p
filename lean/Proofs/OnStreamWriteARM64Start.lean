import Proofs.OnStreamWriteARM64Lookup
namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream

theorem start (e : CallBoundary b s q) : Part b s q startPath s (probe b s) := by
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have im1 := localImage e (paired s)
  have im2 := localImage e (savedPair s)
  have im3 := localImage e (savedAll s)
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (paired s).2.2.1 (frame s+16) 8
  have g3 := (paired s).2.2.1 (frame s+24) 8
  have g4 := (savedPair s).2.2.1 (frame s+32) 8
  have w2 := (e.stack 16 (by decide)).2
  have w3 := (e.stack 24 (by decide)).2
  have w4 := (e.stack 32 (by decide)).2
  simp [pair,inputs,saved,frame,ptr,arg,actions,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.spAligned,Reg.x29,Reg.lr,State.readReg64,RegFile.read,word] at a d im1 im2 im3 g0 g1 g2 g3 g4 w2 w3 w4
  have loc : Located b s startPath := by
    simp [startPath,Located,scalar,r64,address,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,allowed,e.start,e.running,
      e.code,State.spAligned,a,d,im1,im2,im3,g0,g1,g2,g3,g4,w2,w3,w4]
  have tr : trace b s startPath = startPath.map (event b s q) := by
    simp [trace,startPath,event,accesses,instructions,PeerRelease.ARM64.accesses,scalar,
      State.setPC,State.writeReg64,State.readReg64,State.setMem,evalAddrMode,
      RegFile.read,RegFile.write,frame,r64,address,word,e.start,MemWidth.bytes]
    constructor <;> bv_omega
  have eq : roll b s startPath = probe b s := by
    simp [roll,startPath,probe,child,pair,inputs,saved,scalar,r64,address,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ptr,arg,
      HeapFree.ARM64.ptr,HeapFree.ARM64.arg,actions,frame]
  unfold Part
  rw [← tr,← eq]
  exact loc.run

structure Live (s t : State) (atPC : Word) : Prop where
  pc : t.pc = atPC
  running : t.status = .Running
  sp : t.sp = frame s
  fp : t.readReg64 .x29 = frame s
  env : ambient t = ambient {s with sp := frame s}
  regs : Kept s t

theorem lookup (e : CallBoundary b s q) :
    ∃ x, AppStream.ARM64.Run (b-80) (probe b s) q.row.streams x ∧
      Live s x (b+28) ∧ x.mem = checked b s q := by
  obtain ⟨x,r⟩ := AppStream.ARM64.serial e.lookupEntry
  refine ⟨x,r.run,⟨r.pc,r.status.trans e.running,r.stack,r.regs 29 (by decide),r.ambient,?_⟩,r.mem⟩
  intro i hi ha hb hc
  rw [r.regs i (by omega)]
  have h1 : i ≠ 1#5 := by intro eq; subst i; contradiction
  have h2 : i ≠ 2#5 := by intro eq; subst i; contradiction
  simp [probe,child,State.readReg64,State.setMem,State.writeReg64,State.setPC,Reg.x29,Reg.lr,
    RegFile.read,RegFile.write,ha,hb,hc,h1,h2]

end Libp2p.OnStreamWrite.ARM64
