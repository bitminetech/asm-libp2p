import Proofs.OnStreamResetARM64Memory
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.OnStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open OnStreamClose (route hit inTable matchesGeneration live app visible header kind flags location_eq)
open OnStreamClose.ARM64 (record_eq low_high compare_z cmp32_zero carry)
open Slot (low32 high32)

def path (q : Request) : List (Fin 28) :=
  route q.row [0,1,2,3,4,5,6] [7,8,9,10,11,12,13,14] [15,16] [17,18,19] [20,21] [22,23,24] []

def Ready (b : Word) (s t : State) (q : Request) :=
  t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧
  t.readReg64 .x29 = frame s ∧
  (if found q then t.pc = b+464 ∧ ptr t = ptr s ∧ arg t = frame s+16 ∧
    t.readReg64 .lr = b+100 ∧ t.mem = staged s q
   else t.pc = b+100 ∧ t.mem = paired s)

theorem rowAt (e : CallBoundary b s q) (a : inTable q.row)
    (st : Stable (localBytes s) s.mem n) (i : Nat) (al : i % 8 = 0) (le : i ≤ 32) :
    n.read64 (OnStreamClose.record (ptr s) q.row + word i) =
      s.mem.read64 (OnStreamClose.record (ptr s) q.row + word i) ∧
    n.canRead (OnStreamClose.record (ptr s) q.row + word i) 8 = true := by
  obtain ⟨_,ok,hi⟩ := OnStreamClose.slot_bound e.valid.table a
  have address : OnStreamClose.record (ptr s) q.row + word i = ptr s + word (OnStreamClose.slot q.row+i) := by
    simp [OnStreamClose.record,word,StreamReset.word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [address]
  exact ⟨untouched e st (by omega),st.2.1 _ _ (e.read _ (by omega) (by omega))⟩

theorem setup (e : CallBoundary b s q) :
    ∃ t, Segment b s (before b s q) t ∧ Ready b s t q ∧ StreamReset.ARM64.Kept s t := by
  have head := OnStreamClose.header_fits e.valid.table
  have st := pairStable s
  have cnt := st.2.1 _ _ (e.read 1320 rfl (by omega))
  have tab := st.2.1 _ _ (e.read 1312 rfl (by omega))
  have ev := st.2.1 _ _ e.event
  have im := loaded e (StreamReset.ARM64.widen st (fun _ h => .inl h))
  have im2 := loaded e (StreamReset.ARM64.widen (stageStable s q) (fun _ h => .inl h))
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf ({s with sp := frame s} : State) (aligned e)
  have g0 := (stack e 0 (by decide)).2
  have g1 := (stack e 8 (by decide)).2
  have g2 := (st.2.2.1 _ _).trans (stack e 16 (by decide)).2
  have handle := (st.read64 (a:=arg s+16) (fun i hi h =>
    (e.separate _ (.inl h)).2.2.2.1 (subrange 16 (by decide) ⟨⟨i,hi⟩,rfl⟩))).trans e.fields.1.1
  have count := (untouched e st (i:=1320) (by omega)).trans e.fields.1.2.1
  have table := (untouched e st (i:=1312) (by omega)).trans e.fields.1.2.2.1
  have rowRead (inside : inTable q.row) :=
    And.intro (rowAt e inside st 0 rfl (by decide)).2
      (And.intro (rowAt e inside st 32 rfl (by decide)).2 (rowAt e inside st 24 rfl (by decide)).2)
  have row (inside : inTable q.row) := And.intro
    ((rowAt e inside st 0 rfl (by decide)).1.trans (by simpa [word,StreamReset.word,HeapFree.word] using (e.fields.1.2.2.2 inside).1))
    (And.intro ((rowAt e inside st 32 rfl (by decide)).1.trans (e.fields.1.2.2.2 inside).2.1)
       ((rowAt e inside st 24 rfl (by decide)).1.trans (e.fields.1.2.2.2 inside).2.2))
  simp [paired,staged,frame,State.spAligned,State.readReg64,Reg.x0,Reg.x1,Reg.x29,Reg.lr,
    ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,RegFile.read,word,StreamReset.word,HeapFree.word]
    at handle count table row rowRead tab cnt ev g0 g1 g2 im im2 a d
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j :=
    by intro eq; subst i; omega
  suffices goal : Located b s (path q) ∧ trace b s (path q) = before b s q ∧
      Ready b s (roll b s (path q)) q ∧ StreamReset.ARM64.Kept s (roll b s (path q)) by
    obtain ⟨loc,tr,res⟩ := goal
    exact ⟨_,tr ▸ loc.run,res⟩
  by_cases h₁ : low32 q.row.handle < BitVec.ofNat 64 q.row.streams.count
  · have inside : inTable q.row := h₁
    obtain ⟨hd,k,f⟩ := row inside
    obtain ⟨hdRead,kRead,fRead⟩ := rowRead inside
    have below : ¬ q.row.streams.count % 18446744073709551616 ≤ (low32 q.row.handle).toNat := by
      simpa [BitVec.lt_def] using h₁
    by_cases h₂ : low32 (header q.row) = high32 q.row.handle
    · by_cases h₃ : high32 (header q.row) = 0#64
      · (simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,
        before,Located,roll,scalar,r64,trace,address,accesses,instructions,PeerRelease.ARM64.accesses,
        handle,count,table,tab,cnt,ev,record_eq,State.setPC,State.setMem,State.writeReg64,State.readReg64,
        State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,State.spAligned,ambient,allowed,paired,staged,
        ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,frame,word,StreamReset.word,HeapFree.word,
        (show s.sp + 18446744073709551584#64 = s.sp - 32#64 by bv_omega),evalAddrMode,MemWidth.bytes,e.start,e.running,e.code,im,im2,g0,g1,g2,a,d,
        compare_z,cmp32_zero,carry,low_high,AppStream.reported,location_eq q.row,h₁,h₂,h₃,below,hd,k,f,hdRead,kRead,fRead] <;> (intro i hi h29 h30 h31; simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepReg i hi 1#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)]))
      · by_cases h₄ : kind q.row = 3#64
        · cases h₅ : (flags q.row)[7]
          · (simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,
        before,Located,roll,scalar,r64,trace,address,accesses,instructions,PeerRelease.ARM64.accesses,
        handle,count,table,tab,cnt,ev,record_eq,State.setPC,State.setMem,State.writeReg64,State.readReg64,
        State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,State.spAligned,ambient,allowed,paired,staged,
        ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,frame,word,StreamReset.word,HeapFree.word,
        (show s.sp + 18446744073709551584#64 = s.sp - 32#64 by bv_omega),evalAddrMode,MemWidth.bytes,e.start,e.running,e.code,im,im2,g0,g1,g2,a,d,
        compare_z,cmp32_zero,carry,low_high,AppStream.reported,location_eq q.row,h₁,h₂,h₃,h₄,h₅,below,hd,k,f,hdRead,kRead,fRead] <;> (intro i hi h29 h30 h31; simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepReg i hi 1#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)]))
          · (simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,
        before,Located,roll,scalar,r64,trace,address,accesses,instructions,PeerRelease.ARM64.accesses,
        handle,count,table,tab,cnt,ev,record_eq,State.setPC,State.setMem,State.writeReg64,State.readReg64,
        State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,State.spAligned,ambient,allowed,paired,staged,
        ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,frame,word,StreamReset.word,HeapFree.word,
        (show s.sp + 18446744073709551584#64 = s.sp - 32#64 by bv_omega),evalAddrMode,MemWidth.bytes,e.start,e.running,e.code,im,im2,g0,g1,g2,a,d,
        compare_z,cmp32_zero,carry,low_high,AppStream.reported,location_eq q.row,h₁,h₂,h₃,h₄,h₅,below,hd,k,f,hdRead,kRead,fRead] <;> (intro i hi h29 h30 h31; simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepReg i hi 1#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)]))
        · (simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,
        before,Located,roll,scalar,r64,trace,address,accesses,instructions,PeerRelease.ARM64.accesses,
        handle,count,table,tab,cnt,ev,record_eq,State.setPC,State.setMem,State.writeReg64,State.readReg64,
        State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,State.spAligned,ambient,allowed,paired,staged,
        ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,frame,word,StreamReset.word,HeapFree.word,
        (show s.sp + 18446744073709551584#64 = s.sp - 32#64 by bv_omega),evalAddrMode,MemWidth.bytes,e.start,e.running,e.code,im,im2,g0,g1,g2,a,d,
        compare_z,cmp32_zero,carry,low_high,AppStream.reported,location_eq q.row,h₁,h₂,h₃,h₄,below,hd,k,f,hdRead,kRead,fRead] <;> (intro i hi h29 h30 h31; simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepReg i hi 1#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)]))
    · (simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,
        before,Located,roll,scalar,r64,trace,address,accesses,instructions,PeerRelease.ARM64.accesses,
        handle,count,table,tab,cnt,ev,record_eq,State.setPC,State.setMem,State.writeReg64,State.readReg64,
        State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,State.spAligned,ambient,allowed,paired,staged,
        ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,frame,word,StreamReset.word,HeapFree.word,
        (show s.sp + 18446744073709551584#64 = s.sp - 32#64 by bv_omega),evalAddrMode,MemWidth.bytes,e.start,e.running,e.code,im,im2,g0,g1,g2,a,d,
        compare_z,cmp32_zero,carry,low_high,AppStream.reported,location_eq q.row,h₁,h₂,below,hd,k,f,hdRead,kRead,fRead] <;> (intro i hi h29 h30 h31; simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepReg i hi 1#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)]))
  · (simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,
        before,Located,roll,scalar,r64,trace,address,accesses,instructions,PeerRelease.ARM64.accesses,
        handle,count,table,tab,cnt,ev,record_eq,State.setPC,State.setMem,State.writeReg64,State.readReg64,
        State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,State.spAligned,ambient,allowed,paired,staged,
        ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,frame,word,StreamReset.word,HeapFree.word,
        (show s.sp + 18446744073709551584#64 = s.sp - 32#64 by bv_omega),evalAddrMode,MemWidth.bytes,e.start,e.running,e.code,im,im2,g0,g1,g2,a,d,
        compare_z,cmp32_zero,carry,low_high,AppStream.reported,location_eq q.row,h₁] <;> (intro i hi h29 h30 h31; simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepReg i hi 1#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)]))


end Libp2p.OnStreamReset.ARM64
