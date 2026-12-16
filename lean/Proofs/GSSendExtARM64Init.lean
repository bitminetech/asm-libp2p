import Proofs.OnStreamCloseARM64Ready
import Proofs.GSSendExtARM64Memory
namespace Libp2p.GSSendExt.ARM64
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
def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 → i ≠ 31#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem keepSmall {i : BitVec 5} (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro h; subst j; omega




def AtPC (s t : State) (loc : Word) (m : Memory) :=
  t.pc = loc ∧ t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧ Kept s t ∧ t.readReg64 .x29 = frame s ∧ t.mem = m

def Start (s t : State) (loc : Word) :=
  AtPC s t loc (spills s) ∧ ptr t = ptr s ∧ arg t = arg s

structure Args (s t : State) (dest resume : Word) (m : Memory) : Prop where
  pc : t.pc = dest
  live : t.status = .Running
  stack : t.sp = frame s
  other : ambient t = ambient {s with sp := frame s}
  regs : Kept s t
  fp : t.readReg64 .x29 = frame s
  memory : t.mem = m
  state : ptr t = ptr s
  request : arg t = arg s
  link : t.readReg64 .lr = resume

theorem beginSend (e : CallBoundary b s q) :
    ∃ t, Segment b s (initial b s) t ∧ Start s t (if q.enabled = 0 then b+108 else b+24) := by
  have first := flag e
  have h := (e.rights _ (flagSlot e.valid)).1
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))

  have pair := changed (changed (unchanged s.mem (localBytes s)) (frame s) (s.readReg64 .x29)
    (fun _ z => stackBase z)) (frame s+8) (s.readReg64 .lr) (fun _ z => stackRange (j:=8) (by decide) z)
  have st := changed pair (frame s+16) (ptr s) (fun _ z => stackRange (j:=16) (by decide) z)
  have im0 := loaded e (widen pair (fun _ z => .inl z))
  have im1 := loaded e (widen st (fun _ z => .inl z))
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (pair.2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have g3 := (st.2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have g4 := (spilled s).2.1 _ _ h
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at im im0 im1 first g0 g1 g2 g3 g4 al sp
  let path : List (Fin 30) := [0, 1, 2, 3, 4, 5]
  have all : Located b s path ∧ trace b s path = initial b s ∧
      Start s (roll b s path) (if q.enabled = 0 then b+108 else b+24) := by
    by_cases cfg : q.enabled = 0#64 <;> simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      e.code,e.start,e.running,ambient,Kept,initial,im,im0,im1,first,g0,g1,g2,g3,g4,al,sp,AtPC,Start,cfg]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendExt.ARM64
