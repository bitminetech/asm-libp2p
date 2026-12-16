import Proofs.GossipOutReadyARM64Flags
namespace Libp2p.GossipOutReady.ARM64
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
variable {r : Entry} {rs : List Entry}
theorem enterLoop (e : CallBoundary b s q) (h : AtPC s t (b+60) m)
    (st : Saved s q m) :
    ∃ u, Segment b t (enter b s) u ∧ AtPC s u (b+72) (m) ∧
      u.readReg64 .x2 = q.start ∧ u.readReg64 .x4 = word q.rows.length ∧ input u = input s := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have first := readRequest e st.stable 0 (by decide)
  simp [word,peek] at first
  have pos := first.trans e.header.1
  have cnt := (readRequest e st.stable 8 (by decide)).trans e.header.2.1
  have g1 := st.stable.2.1 _ _ (e.requestRead 0 (by decide))
  have g2 := st.stable.2.1 _ _ (e.requestRead 8 (by decide))
  have g3 := st.stable.2.1 _ _ (e.stack 40 (by decide)).1
  have req := st.request
  have im := loaded e st.stable
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.xzr,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5] at ip live stk fp mem sp pos cnt im req g1 g2 g3
  have context := env
  simp [ambient,stk,live,frame,BitVec.sub_eq_add_neg] at context
  let path : List (Fin 50) := [15, 16, 17]
  have all : Located b t path ∧ trace b t path = enter b s ∧
      AtPC s (roll b t path) (b+72) (m) ∧ (roll b t path).readReg64 .x2 = q.start ∧ (roll b t path).readReg64 .x4 = word q.rows.length ∧ input (roll b t path) = input s := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.xzr,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,
      ip,live,stk,fp,mem,sp,Kept,AtPC,ambient,context,pos,cnt,im,req,g1,g2,g3,enter]
    repeat' apply And.intro
    all_goals first | exact env | skip
    all_goals
      intro i hi h29 h30 h31
      have prev := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at prev
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,prev,
        keepSmall hi 0#5 (by decide), keepSmall hi 1#5 (by decide), keepSmall hi 2#5 (by decide), keepSmall hi 3#5 (by decide), keepSmall hi 4#5 (by decide), keepSmall hi 5#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩



end Libp2p.GossipOutReady.ARM64
