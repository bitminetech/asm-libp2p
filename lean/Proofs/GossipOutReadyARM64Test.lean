import Proofs.GossipOutReadyARM64Memory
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
theorem deliver (e : CallBoundary b s q) (h : AtPC s t (b+160) m)
    (st : Saved s q m) {v : Word} (val : m.read64 (frame s+16) = v) (branch : v = ptr s) :
    ∃ u, Segment b t (dispatch b s) u ∧ AtPC s u (b-3632) m ∧ ptr u = ptr s ∧ input u = arg s ∧ (u).readReg64 .lr = b+172 := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have g1 := st.stable.2.1 _ _ (e.stack 16 (by decide)).1
  have im := loaded e st.stable
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.xzr,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5] at ip live stk fp mem sp val branch im g1
  have context := env
  simp [ambient,stk,live,frame,BitVec.sub_eq_add_neg] at context
  let path : List (Fin 50) := [40,41,42]
  have all : Located b t path ∧ trace b t path = dispatch b s ∧
      AtPC s (roll b t path) (b-3632) m ∧ ptr (roll b t path) = ptr s ∧ input (roll b t path) = arg s ∧ ((roll b t path)).readReg64 .lr = b+172 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.xzr,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,
      ip,live,stk,fp,mem,sp,Kept,AtPC,ambient,context,im,g1,val,branch,beq_eq_false_iff_ne,dispatch]
    repeat' apply And.intro
    all_goals first | exact env | skip
    all_goals
      intro i hi h29 h30 h31
      have prev := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at prev
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,prev,
        keepSmall hi 0#5 (by decide), keepSmall hi 1#5 (by decide), keepSmall hi 2#5 (by decide), keepSmall hi 3#5 (by decide), keepSmall hi 4#5 (by decide), keepSmall hi 5#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩


theorem offer (e : CallBoundary b s q) (h : AtPC s t (b+52) m)
    (st : Saved s q m) (branch : ptr t = ptr s) :
    ∃ u, Segment b t (extensionTrace b s) u ∧ AtPC s u (b+40256) m ∧ ptr u = ptr s ∧ input u = arg s ∧ (u).readReg64 .lr = b+60 := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have im := loaded e st.stable
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.xzr,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5] at ip live stk fp mem sp branch im
  have context := env
  simp [ambient,stk,live,frame,BitVec.sub_eq_add_neg] at context
  let path : List (Fin 50) := [13,14]
  have all : Located b t path ∧ trace b t path = extensionTrace b s ∧
      AtPC s (roll b t path) (b+40256) m ∧ ptr (roll b t path) = ptr s ∧ input (roll b t path) = arg s ∧ ((roll b t path)).readReg64 .lr = b+60 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.xzr,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,
      ip,live,stk,fp,mem,sp,Kept,AtPC,ambient,context,im,branch,beq_eq_false_iff_ne,extensionTrace]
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
