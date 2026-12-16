import Proofs.McShiftARM64Read
namespace Libp2p.McShift.ARM64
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
variable {r : Row} {rs : List Row}


def Ready (s t : State) (c : Config) (r : Row) :=
  ptr t = ptr s ∧ t.readReg64 .x5 = word r.del.target.index ∧
  t.readReg64 .x6 = word c.capacity ∧ t.readReg64 .x3 = word c.stride ∧
  t.readReg64 .x2 = offset c r ∧ t.readReg64 .x4 = ptr s + offset c r

def Selected (s t : State) (c : Config) (r : Row) :=
  ptr t = ptr s ∧ t.readReg64 .x5 = word r.del.target.index ∧ t.readReg64 .x6 = word c.capacity

def Heads (s t : State) (c : Config) (rs : List Row) :=
  ptr t = ptr s ∧ t.readReg64 .x4 = word (rs.length+1) ∧
    t.readReg64 .x5 = word c.head ∧ t.readReg64 .x6 = word c.capacity

def TableRegs (s t : State) (c : Config) (r : Row) :=
  ptr t = ptr s ∧ t.readReg64 .x5 = word r.del.target.index ∧ t.readReg64 .x6 = word c.capacity ∧
    t.readReg64 .x2 = word c.entries ∧ t.readReg64 .x3 = word c.stride

theorem readHead (e : CallBoundary b s q) (h : AtPC s t (b+24) m)
    (st : Saved s q m) (args : Params s t)
    (v : RowValid q.cfg r rs)
    (used : t.readReg64 .x4 = word (rs.length+1))
    (fields : Fields m.read64 (ptr s) q.cfg)
    :
    ∃ u, Segment b t (loadIndex b s) u ∧ AtPC s u (b+32) m ∧ Heads s u q.cfg rs := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have total := full st
  have im := loaded e total
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  have idx : ptr t = ptr s := args
  obtain ⟨head,cap,stride,entries,now,ttl⟩ := fields
  have slotOk := slot_eq v
  unfold McTail.adjustedRow at slotOk
  have off : word r.del.target.index * word q.cfg.stride + word q.cfg.entries = offset q.cfg r :=
    (BitVec.add_comm _ _).trans (offset_eq _ _)
  have rd1544 := total.2.1 _ _ (e.header 1544 (by decide))
  have rd1400 := total.2.1 _ _ (e.header 1400 (by decide))
  have rd1416 := total.2.1 _ _ (e.header 1416 (by decide))
  have rd1392 := total.2.1 _ _ (e.header 1392 (by decide))
  have rd808 := total.2.1 _ _ (e.header 808 (by decide))
  have rd1568 := total.2.1 _ _ (e.header 1568 (by decide))
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at ip live stk env fp mem im sp idx head cap stride entries now ttl rd1544 rd1400 rd1416 rd1392 rd808 rd1568 slotOk off used
  have same := env
  simp [ambient,stk,live,live0] at same
  let path : List (Fin 35) := [6,7]
  have firstLoad : scalar b t 6 = (t.writeReg64 .x5 (word q.cfg.head)).setPC (b+28) := by
    simp [scalar,r64,address,word,Reg.x0,State.readReg64,RegFile.read,mem,idx,head]
  simp [State.writeReg64,State.setPC,RegFile.write,Reg.x5,word] at firstLoad
  have all : Located b t path ∧ trace b t path = loadIndex b s ∧
      AtPC s (roll b t path) (b+32) m ∧ Heads s (roll b t path) q.cfg rs := by
    simp only [path,Located,trace,roll,firstLoad,fin6]
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ip,live,stk,fp,mem,Kept,ambient,same,im,sp,live0,AtPC,Params,
      loadIndex,used,head,cap,stride,entries,now,ttl,idx,Heads,off,
      rd1544,rd1400,rd1416,rd1392,rd808,rd1568,slotOk]
    all_goals try
      intro i hi x y z
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,prev,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem wrapHead (e : CallBoundary b s q) (h : AtPC s t (b+32) m)
    (st : Saved s q m) (args : Heads s t q.cfg rs)
    (v : RowValid q.cfg r rs)
    (fields : Fields m.read64 (ptr s) q.cfg)
    :
    ∃ u, Segment b t (wrapIndex b) u ∧ AtPC s u (b+48) m ∧ Selected s u q.cfg r := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have total := full st
  have im := loaded e total
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  obtain ⟨idx,used2,hreg,creg⟩ := args
  obtain ⟨head,cap,stride,entries,now,ttl⟩ := fields
  have slotOk := slot_eq v
  unfold McTail.adjustedRow at slotOk
  have off : word r.del.target.index * word q.cfg.stride + word q.cfg.entries = offset q.cfg r :=
    (BitVec.add_comm _ _).trans (offset_eq _ _)
  have rd1544 := total.2.1 _ _ (e.header 1544 (by decide))
  have rd1400 := total.2.1 _ _ (e.header 1400 (by decide))
  have rd1416 := total.2.1 _ _ (e.header 1416 (by decide))
  have rd1392 := total.2.1 _ _ (e.header 1392 (by decide))
  have rd808 := total.2.1 _ _ (e.header 808 (by decide))
  have rd1568 := total.2.1 _ _ (e.header 1568 (by decide))
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at used2 hreg creg ip live stk env fp mem im sp idx head cap stride entries now ttl rd1544 rd1400 rd1416 rd1392 rd808 rd1568 slotOk off
  have same := env
  simp [ambient,stk,live,live0] at same
  let path : List (Fin 35) := [8,9,10,11]
  have all : Located b t path ∧ trace b t path = wrapIndex b ∧
      AtPC s (roll b t path) (b+48) m ∧ Selected s (roll b t path) q.cfg r := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ip,live,stk,fp,mem,Kept,ambient,same,im,sp,live0,AtPC,Params,
      wrapIndex,used2,hreg,creg,head,cap,stride,entries,now,ttl,idx,Selected,off,
      rd1544,rd1400,rd1416,rd1392,rd808,rd1568,slotOk]
    all_goals try
      intro i hi x y z
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,prev,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem readTable (e : CallBoundary b s q) (h : AtPC s t (b+48) m)
    (st : Saved s q m) (args : Selected s t q.cfg r)
    (fields : Fields m.read64 (ptr s) q.cfg)
    :
    ∃ u, Segment b t (loadBase b s) u ∧ AtPC s u (b+56) m ∧ TableRegs s u q.cfg r := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have total := full st
  have im := loaded e total
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  obtain ⟨idx,used,slotOk⟩ := args
  obtain ⟨head,cap,stride,entries,now,ttl⟩ := fields
  have off : word r.del.target.index * word q.cfg.stride + word q.cfg.entries = offset q.cfg r :=
    (BitVec.add_comm _ _).trans (offset_eq _ _)
  have rd1544 := total.2.1 _ _ (e.header 1544 (by decide))
  have rd1400 := total.2.1 _ _ (e.header 1400 (by decide))
  have rd1416 := total.2.1 _ _ (e.header 1416 (by decide))
  have rd1392 := total.2.1 _ _ (e.header 1392 (by decide))
  have rd808 := total.2.1 _ _ (e.header 808 (by decide))
  have rd1568 := total.2.1 _ _ (e.header 1568 (by decide))
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at ip live stk env fp mem im sp idx head cap stride entries now ttl rd1544 rd1400 rd1416 rd1392 rd808 rd1568 slotOk off used
  have same := env
  simp [ambient,stk,live,live0] at same
  let path : List (Fin 35) := [12,13]
  have firstLoad : scalar b t 12 = (t.writeReg64 .x3 (word q.cfg.stride)).setPC (b+52) := by
    simp [scalar,r64,address,word,Reg.x0,State.readReg64,RegFile.read,mem,idx,stride]
  simp [State.writeReg64,State.setPC,RegFile.write,Reg.x3,word] at firstLoad
  have all : Located b t path ∧ trace b t path = loadBase b s ∧
      AtPC s (roll b t path) (b+56) m ∧ TableRegs s (roll b t path) q.cfg r := by
    simp only [path,Located,trace,roll,firstLoad,fin12]
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ip,live,stk,fp,mem,Kept,ambient,same,im,sp,live0,AtPC,Params,
      loadBase,used,head,cap,stride,entries,now,ttl,idx,TableRegs,off,
      rd1544,rd1400,rd1416,rd1392,rd808,rd1568,slotOk]
    all_goals try
      intro i hi x y z
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,prev,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem makeAddress (e : CallBoundary b s q) (h : AtPC s t (b+56) m)
    (st : Saved s q m) (args : TableRegs s t q.cfg r)
    (fields : Fields m.read64 (ptr s) q.cfg)
    :
    ∃ u, Segment b t (mulBase b) u ∧ AtPC s u (b+64) m ∧ Ready s u q.cfg r := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have total := full st
  have im := loaded e total
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  obtain ⟨idx,used,slotOk,rr2,rr3⟩ := args
  obtain ⟨head,cap,stride,entries,now,ttl⟩ := fields
  have off : word r.del.target.index * word q.cfg.stride + word q.cfg.entries = offset q.cfg r :=
    (BitVec.add_comm _ _).trans (offset_eq _ _)
  have rd1544 := total.2.1 _ _ (e.header 1544 (by decide))
  have rd1400 := total.2.1 _ _ (e.header 1400 (by decide))
  have rd1416 := total.2.1 _ _ (e.header 1416 (by decide))
  have rd1392 := total.2.1 _ _ (e.header 1392 (by decide))
  have rd808 := total.2.1 _ _ (e.header 808 (by decide))
  have rd1568 := total.2.1 _ _ (e.header 1568 (by decide))
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at rr2 rr3 ip live stk env fp mem im sp idx head cap stride entries now ttl rd1544 rd1400 rd1416 rd1392 rd808 rd1568 slotOk off used
  have same := env
  simp [ambient,stk,live,live0] at same
  let path : List (Fin 35) := [14,15]
  have all : Located b t path ∧ trace b t path = mulBase b ∧
      AtPC s (roll b t path) (b+64) m ∧ Ready s (roll b t path) q.cfg r := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ip,live,stk,fp,mem,Kept,ambient,same,im,sp,live0,AtPC,Params,
      mulBase,rr2,rr3,used,head,cap,stride,entries,now,ttl,idx,Ready,off,
      rd1544,rd1400,rd1416,rd1392,rd808,rd1568,slotOk]
    all_goals try
      intro i hi x y z
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,prev,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem locate (e : CallBoundary b s q) (h : AtPC s t (b+24) m)
    (st : Saved s q m) (args : Params s t)
    (v : RowValid q.cfg r rs)
    (used : t.readReg64 .x4 = word (rs.length+1))
    (fields : Fields m.read64 (ptr s) q.cfg)
    :
    ∃ u, Segment b t (takeRow b s) u ∧ AtPC s u (b+64) m ∧ Ready s u q.cfg r := by
  obtain ⟨u,a,hu,x⟩ := readHead e h st args v used fields
  obtain ⟨w,d,hw,y⟩ := wrapHead e hu st x v fields
  obtain ⟨z,f,hz,zr⟩ := readTable e hw st y fields
  obtain ⟨i,g,hi,ir⟩ := makeAddress e hz st zr fields
  exact ⟨i,(a.append d).append (f.append g),hi,ir⟩

end Libp2p.McShift.ARM64
