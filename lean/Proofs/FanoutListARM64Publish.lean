import Proofs.FanoutListARM64Stop

namespace Libp2p.FanoutList.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 96000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


private theorem passIn (e : Boundary c s) (h : ReportAt c s t) :
    Segment c.base t (publishEvents c) (roll c.base t [40,41,42,43,44,45,46]) ∧
      (roll c.base t [40,41,42,43,44,45,46]).mem = restore c.a t.mem := by
  have w1 : c.writable (c.a.transfer) := .inr (.inr (.inr (.inl rfl)))
  have w2 : c.writable (c.a.transfer+16) := .inr (.inr (.inr (.inr (.inl rfl))))
  have w3 : c.writable (c.a.transfer+32) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  have f0 := h.frame
  have code0 := loaded e f0
  let n1 := poke t.mem (c.a.transfer) (word c.a.q.count)
  have f1 : Same c s n1 := Same.writeAt e f0 w1 _
  have code1 := loaded e f1
  have wr1 := (f0).write (c.a.transfer) 8 (e.writes (c.a.transfer) w1)
  let n2 := poke n1 (c.a.transfer+16) (4)
  have f2 : Same c s n2 := Same.writeAt e f1 w2 _
  have code2 := loaded e f2
  have wr2 := (f1).write (c.a.transfer+16) 8 (e.writes (c.a.transfer+16) w2)
  let n3 := poke n2 (c.a.transfer+32) (0xfff0000000000000)
  have f3 : Same c s n3 := Same.writeAt e f2 w3 _
  have code3 := loaded e f3
  have wr3 := (f2).write (c.a.transfer+32) 8 (e.writes (c.a.transfer+32) w3)
  have rd := (f0).read (c.frame+64) 8 (e.reads (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have count : peek t.mem (c.frame+64) = word c.a.q.count := by
    rw [readView]
    exact h.saved.count
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have alive := h.live
  have aipAt := h.ipAt
  have apeers := h.peers
  have acolumn := h.column
  have atransfer := h.transfer
  have alist := h.list
  have astack := h.stack
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,publishEvents,n1,n2,n3] at code0 code1 wr1 code2 wr2 code3 wr3 count rd align alive aipAt apeers acolumn atransfer alist astack
  let path : List (Fin 49) := [40, 41, 42, 43, 44, 45, 46]
  have run : Located c.base t path ∧ trace c.base t path = publishEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      publishEvents,n1,n2,n3,
      code0,code1,wr1,code2,wr2,code3,wr3,count,rd,align,alive,aipAt,apeers,acolumn,atransfer,alist,astack]
  let u := roll c.base t path
  have mem : u.mem = n3 := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      publishEvents,n1,n2,n3,
      code0,code1,wr1,code2,wr2,code3,wr3,count,rd,align,alive,aipAt,apeers,acolumn,atransfer,alist,astack]
  have ran : Segment c.base t (publishEvents c) u := by
    rw [← run.2]
    exact run.1.run
  exact ⟨ran,mem⟩

private theorem passKept (_e : Boundary c s) (h : ReportAt c s t) :
    kept s (roll c.base t [40,41,42,43,44,45,46]) := by
  let u := roll c.base t [40,41,42,43,44,45,46]
  refine ⟨h.keep.1,?_⟩
  intro j lo hi
  have a : j ≠ 4#5 := by rintro rfl;contradiction
  have b : j ≠ 30#5 := by rintro rfl;contradiction
  simpa [u,roll,scalar,r64,State.setPC,State.setMem,State.writeReg64,RegFile.write,
    Reg.lr,Reg.x4,State.readReg64,RegFile.read,a,b] using h.keep.2 j lo hi

private theorem publishSteps (e : Boundary c s) (h : ReportAt c s t) :
    ∃ u, Segment c.base t (publishEvents c) u ∧
      u.mem = restore c.a t.mem ∧ u.status = .Running ∧ kept s u ∧
      u.pc = c.candidates ∧ u.sp = c.frame ∧ u.readReg64 .lr = c.base+188 ∧
      u.readReg64 .x0 = c.a.peers ∧ u.readReg64 .x1 = c.a.column ∧
      u.readReg64 .x2 = c.a.transfer ∧ u.readReg64 .x3 = c.a.list := by
  let u := roll c.base t [40,41,42,43,44,45,46]
  exact ⟨u,(passIn e h).1,(passIn e h).2,h.live,passKept e h,rfl,h.stack,rfl,h.peers,h.column,h.transfer,h.list⟩

theorem publish (e : Boundary c s) (h : ReportAt c s t) :
    ∃ u, Segment c.base t (publishEvents c) u ∧ ScanAt c s u (c.base+188) ∧
      Ready c.a u.mem ∧ Candidates.Transfer u.mem.read64 c.a.transfer (finalScan c.a.q) := by
  obtain ⟨u,ran,mem,live,save,pc,sp,link,peers,column,transfer,list⟩ := publishSteps e h
  have frame := ((h.frame.writeAt e (x:=c.a.transfer) (.inr (.inr (.inr (.inl rfl)))) (word c.a.q.count)).writeAt e
    (x:=c.a.transfer+16) (.inr (.inr (.inr (.inr (.inl rfl))))) 4).writeAt e
    (x:=c.a.transfer+32) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) 0xfff0000000000000
  refine ⟨u,ran,⟨⟨live,?_,save,?_⟩,pc,sp,link,peers,column,transfer,list⟩,?_⟩
  · rw [mem]; exact frame
  · rw [mem]; exact h.saved.restored e
  · rw [mem]; exact h.data.restored e.geometry

theorem report (e : Boundary c s) (h : ReportAt c s t) :
    ∃ u v, Segment c.base t (publishEvents c) u ∧ ScanRun c (c.base+188) (finalScan c.a.q) u v ∧
      At c s v (c.base+188) ∧ v.readReg64 .x0 = 0 ∧ Output c.a v.mem.read64 v.mem.read32 := by
  obtain ⟨u,ran,entry,pre,hdr⟩ := publish e h
  obtain ⟨v,scan,atV,zero,away,count,items⟩ :=
    invokeScan e entry (.inr rfl) (.inr rfl) pre.inputs hdr
  exact ⟨u,v,ran,scan,atV,zero,pre.output e.geometry hdr away count items⟩

end Libp2p.FanoutList.ARM64
