import Proofs.StreamResetARM64Memory

namespace Libp2p.StreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 → i ≠ 31#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

structure Fixed (s t : State) : Prop where
  live : t.status = .Running
  stack : t.sp = frame s
  other : ambient t = ambient {s with sp := frame s}
  regs : Kept s t

variable {xs : List Node} {h : Node}

structure ReadyAt (b : Word) (s t : State) (q : Request) (xs : List Node) : Prop extends Fixed s t where
  pc : t.pc = b+24
  memory : Stable (dirty s q) (spills s q) t.mem
  state : ptr t = ptr s
  stream : t.readReg64 .x12 = record (ptr s) q
  atHead : AtHead q (ptr s) xs t.mem.read64

def saved (s t : State) (q : Request) (h : Node) (xs : List Node) :=
  marshal s (t.mem.write64 (record (ptr s) q+88) (head xs)) h.offset

structure Args (b : Word) (s t u : State) (q : Request) (h : Node) (xs : List Node) : Prop extends Fixed s u where
  pc : u.pc = b-35472
  memory : u.mem = saved s t q h xs
  state : ptr u = ptr s
  request : arg u = frame s+24
  link : u.readReg64 .lr = b+60

theorem init (e : CallBoundary b s q) :
    ∃ t, Segment b s (entry b s) t ∧ ReadyAt b s t q q.nodes ∧ t.mem = spills s q := by
  have im := loaded e (widen (paired s) (fun _ h => .inl h))
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := ((paired s).2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have st := initialStable s
  have im1 := loaded e (widen st (fun _ h => .inl h))
  have g3 := st.2.1 _ _ e.request
  have g4 := (st.2.2.1 _ _).trans (e.stack 32 (by decide)).2
  have req := (st.read64 (a:=arg s) (fun i hi h =>
    (e.separate _ (.inl h)).2.2.1 ⟨⟨i,hi⟩,rfl⟩)).trans e.fields.1
  let pre : List (Fin 29) := [0,1,2,3,4,5]
  simp [initialFrame,Reg.x0,Reg.x1,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,pair,frame,address,State.spAligned,State.readReg64,Reg.x29,Reg.lr,word,HeapFree.word,RegFile.read] at im a d g0 g1 g2 req g3 g4 im1
  have loc : Located b s pre := by
    simp [pre,Located,allowed,scalar,address,r64,State.setMem,State.setPC,State.writeReg64,
      State.spAligned,Reg.lr,Reg.x29,State.readReg64,RegFile.read,RegFile.write,e.start,e.running,e.code,a,d,im,g0,g1,g2,g3,g4,im1,req]
  have recd : trace b s pre = entry b s := by
    simp [pre,trace,entry,scalar,frame,address,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      Reg.lr,Reg.x29,arg,HeapFree.ARM64.arg,MemWidth.bytes,evalAddrMode,e.start]
    bv_omega
  refine ⟨roll b s pre,recd ▸ loc.run,⟨⟨e.running,rfl,rfl,?_⟩,rfl,?_,?_,?_,?_⟩,?_⟩
  · intro i hi h29 h30 h31
    have ne : i ≠ 12#5 := by intro eq; subst i; contradiction
    simp [roll,pre,scalar,address,r64,State.setPState,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      Reg.x29,Reg.lr,RegFile.read,RegFile.write,h29,h30,h31,ne]
  all_goals simp [roll,pre,scalar,address,r64,State.setPState,State.setPC,State.setMem,State.writeReg64,State.readReg64,
    Reg.x29,Reg.lr,Reg.x0,RegFile.read,RegFile.write,frame,spills,initialFrame,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,record,word,HeapFree.word,req]
  · exact Stable.refl _ _
  · exact initial e

theorem setup (e : CallBoundary b s q) (a : ReadyAt b s t q (h::xs)) :
    ∃ u, Segment b t (before b s q h) u ∧ Args b s t u q h xs := by
  have st := stable a.memory
  have w : Stable (owned s q) s.mem (t.mem.write64 (record (ptr s) q+88) (head xs)) :=
    st.word (fun _ z => .inr (stateField s e.valid 88 rfl (by decide) z))
  have z : Stable (owned s q) s.mem (saved s t q h xs) :=
    w.word (fun _ l => .inl (frameWord s 24 (by decide) l))
  have im := loaded e st
  have im1 := loaded e w
  have im2 := loaded e z
  have d := spAlignedOf t (by rw [a.stack]; exact (alignment e).1)
  have g0 := st.2.1 _ _ (fieldRights e 88 rfl (by decide)).1
  have g1 := (st.2.2.1 _ _).trans (fieldRights e 88 rfl (by decide)).2
  have g2 := (w.2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have mem := a.atHead.1 h List.mem_cons_self
  have g3 := st.2.1 _ _ (e.rights _ mem.next).1
  rw [←mem.address] at g3
  have nz : h.offset ≠ 18446744073709551615#64 := mem.notEnd
  have noEnd : (AddWithCarry64 h.offset (1#64) false).2.z = false := by
    exact (HeapFree.ARM64.nilFlag h.offset).trans (decide_eq_false nz)
  have first : t.mem.read64 (record (ptr s) q+88) = h.offset := a.atHead.2.1
  have next := a.atHead.next
  have pt := a.state
  have stream := a.stream
  let pre : List (Fin 29) := [6,7,8,9,10,11,12,13,14]
  simp [saved,marshal,record,State.spAligned,a.stack,State.readReg64,Reg.x0,ptr,HeapFree.ARM64.ptr,
    word,HeapFree.word,RegFile.read] at im1 im2 d g0 g1 g2 g3 first next pt stream
  have loc : Located b t pre := by
    simp [pre,Located,allowed,scalar,address,r64,State.setMem,State.setPC,State.writeReg64,
      State.spAligned,Reg.lr,Reg.x0,Reg.x1,Reg.x9,Reg.x10,Reg.x11,State.readReg64,RegFile.read,RegFile.write,
      a.pc,a.stack,a.live,d,im,im1,im2,g0,g1,g2,g3,pt,first,next,nz,stream,record,noEnd,State.setPState,word,HeapFree.word]
  have recd : trace b t pre = before b s q h := by
    simp [pre,trace,before,scalar,address,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      Reg.lr,Reg.x0,Reg.x1,Reg.x9,Reg.x10,Reg.x11,ptr,HeapFree.ARM64.ptr,
      MemWidth.bytes,evalAddrMode,a.pc,a.stack,pt,first,next,nz,stream,record,noEnd,State.setPState,word,HeapFree.word,BitVec.sub_eq_add_neg]
  refine ⟨_,recd ▸ loc.run,?_⟩
  apply Args.mk
  · refine ⟨?_,?_,?_,?_⟩
    all_goals simp [roll,pre,scalar,address,r64,State.setPState,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      Reg.lr,Reg.x9,Reg.x10,Reg.x11,Reg.x1,RegFile.read,RegFile.write,noEnd,first,stream,record,word,HeapFree.word,a.live,a.stack]
    · have o := a.other
      simp [ambient,a.stack,a.live] at o ⊢
      exact o
    intro i hi h29 h30 h31
    have small (k : BitVec 5) (h : k.toNat < 16) : i ≠ k := by intro eq; subst i; omega
    refine Eq.trans ?_ (a.regs i hi h29 h30 h31)
    simp [roll,pre,scalar,address,r64,State.setPState,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      Reg.lr,Reg.x9,Reg.x10,Reg.x11,Reg.x1,RegFile.read,RegFile.write,noEnd,first,stream,record,word,HeapFree.word,h29,h30,h31,small 1#5 (by decide),
      small 9#5 (by decide),small 10#5 (by decide),small 11#5 (by decide)]
  all_goals simp [roll,pre,scalar,address,r64,State.setPState,State.setPC,State.setMem,State.writeReg64,State.readReg64,
    Reg.lr,Reg.x0,Reg.x1,Reg.x9,Reg.x10,Reg.x11,RegFile.read,RegFile.write,saved,marshal,
    ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,pt,a.stack,first,next,nz,stream,record,noEnd,State.setPState,word,HeapFree.word]

end Libp2p.StreamReset.ARM64
