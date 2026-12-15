import Proofs.OnStreamResetX86_64Memory
import Proofs.OnStreamCloseX86_64Call
namespace Libp2p.OnStreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


open OnStreamClose (route hit inTable matchesGeneration live app visible header kind flags location_eq_rev)
open OnStreamClose.X86_64 (load cmp branch shiftRight32 advanced aeFlag neFlag ne32Flag shiftZero shiftFlag
  logic_e unreported low_high twice record_eq)
open Slot (low32 high32)
open ShellAddress.X86_64 (widened)

def path (q : Request) : List (Fin 24) :=
  route q.row [0,1,2,3,4] [5,6,7,8,9,10] [11,12] [13,14] [15,16,17] [18,19,20] []

def Ready (b : Val) (s t : Cpu) (q : Request) :=
  t.ms = none ∧ Kept s t ∧
    if found q then t.rip = b+400 ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = frame s ∧
      t.regs.rsp = link s ∧ t.mem = staged b s q
    else t.rip = b+87 ∧ t.regs.rsp = frame s ∧ t.mem = s.mem

theorem setup (e : Boundary r b s q) :
    ∃ t, Segment r b s (before b s q) t ∧ Ready b s t q := by
  have head := OnStreamClose.header_fits e.valid.table
  have cnt := e.loads 1320 rfl (by omega)
  have tab := e.loads 1312 rfl (by omega)
  have ev := e.event
  have rowRead (a : inTable q.row) :
      r.read (OnStreamClose.record s.regs.rdi q.row) 8 ∧
      r.read (OnStreamClose.record s.regs.rdi q.row+32) 8 ∧
      r.read (OnStreamClose.record s.regs.rdi q.row+24) 8 := by
    obtain ⟨_,al,hi⟩ := OnStreamClose.slot_bound e.valid.table a
    refine ⟨e.loads _ al (by omega),?_,?_⟩
    · simpa [OnStreamClose.record,word,StreamReset.word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc] using
        e.loads (OnStreamClose.slot q.row+32) (by omega) (by omega)
    · simpa [OnStreamClose.record,word,StreamReset.word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc] using
        e.loads (OnStreamClose.slot q.row+24) (by omega) (by omega)
  have g1 : r.write (frame s) 8 := by rw [slotEq];exact (e.stack 40 (by decide)).2
  have g2 : r.write (link s) 8 := by rw [linkEq];exact (e.stack 32 (by decide)).2
  have im := loaded (n:=first s q) e (fun _ h => firstStable s q _ (fun z => h (.inl z)))
  obtain ⟨handle,count,table,row⟩ := e.fields.1
  simp [read,first,write,link,frame,word,StreamReset.word,HeapFree.word] at handle count table row im g1 g2 cnt tab ev rowRead
  have can := e.returnPC
  have dst := e.resetPC
  simp at can dst
  have val (a : Val) : Value.uval .q a = a.toNat := by simp [Value.uval,ShellSize.X86_64.trunc_quad]
  have outside (h : ¬ low32 q.row.handle < BitVec.ofNat 64 q.row.streams.count) :
      q.row.streams.count % 18446744073709551616 ≤ (low32 q.row.handle).toNat := by simpa [BitVec.lt_def] using h
  have lowZero : low32 0#64 = 0#64 := rfl
  suffices goal : Located b s (path q) ∧ trace s (path q) = before b s q ∧
      (∀ o ∈ before b s q, permits r o) ∧ Ready b s (roll s (path q)) q by
    obtain ⟨loc,tr,ok,res⟩ := goal
    exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),res⟩
  by_cases h₁ : low32 q.row.handle < BitVec.ofNat 64 q.row.streams.count
  · have inside : inTable q.row := h₁
    obtain ⟨hd,k,f⟩ := row inside
    obtain ⟨hdRead,kRead,fRead⟩ := rowRead inside
    have below : ¬ q.row.streams.count % 18446744073709551616 ≤ (low32 q.row.handle).toNat := by
      simpa [BitVec.lt_def] using h₁
    by_cases h₂ : low32 (header q.row) = high32 q.row.handle
    · by_cases h₃ : high32 (header q.row) = 0#64
      · simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,Kept,
        before,Located,roll,effect,OnStreamClose.X86_64.stepEffect,OnStreamClose.X86_64.load,instructions,
        handle,count,table,tab,cnt,ev,lowZero,Regs.get,record_eq,trace,offsets,permits,
        observationAt,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        e.entry,e.live,e.codeImage,val,Value.isZero,ShellSize.X86_64.trunc_quad,Cpu.setRipChecked,can,dst,im,resetDelta,callEffect,store,staged,write,word,StreamReset.word,HeapFree.word,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q.row,widened,BitVec.add_assoc,link,frame,g1,g2,h₁,h₂,h₃,below,hd,k,f,hdRead,kRead,fRead]
      · by_cases h₄ : kind q.row = 3#64
        · cases h₅ : AppStream.reported (flags q.row)
          · simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,Kept,
        before,Located,roll,effect,OnStreamClose.X86_64.stepEffect,OnStreamClose.X86_64.load,instructions,
        handle,count,table,tab,cnt,ev,lowZero,Regs.get,record_eq,trace,offsets,permits,
        observationAt,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        e.entry,e.live,e.codeImage,val,Value.isZero,ShellSize.X86_64.trunc_quad,Cpu.setRipChecked,can,dst,im,resetDelta,callEffect,store,staged,write,word,StreamReset.word,HeapFree.word,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q.row,widened,BitVec.add_assoc,link,frame,g1,g2,h₁,h₂,h₃,h₄,h₅,below,hd,k,f,hdRead,kRead,fRead]
          · simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,Kept,
        before,Located,roll,effect,OnStreamClose.X86_64.stepEffect,OnStreamClose.X86_64.load,instructions,
        handle,count,table,tab,cnt,ev,lowZero,Regs.get,record_eq,trace,offsets,permits,
        observationAt,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        e.entry,e.live,e.codeImage,val,Value.isZero,ShellSize.X86_64.trunc_quad,Cpu.setRipChecked,can,dst,im,resetDelta,callEffect,store,staged,write,word,StreamReset.word,HeapFree.word,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q.row,widened,BitVec.add_assoc,link,frame,g1,g2,h₁,h₂,h₃,h₄,h₅,below,hd,k,f,hdRead,kRead,fRead]
        · simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,Kept,
        before,Located,roll,effect,OnStreamClose.X86_64.stepEffect,OnStreamClose.X86_64.load,instructions,
        handle,count,table,tab,cnt,ev,lowZero,Regs.get,record_eq,trace,offsets,permits,
        observationAt,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        e.entry,e.live,e.codeImage,val,Value.isZero,ShellSize.X86_64.trunc_quad,Cpu.setRipChecked,can,dst,im,resetDelta,callEffect,store,staged,write,word,StreamReset.word,HeapFree.word,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q.row,widened,BitVec.add_assoc,link,frame,g1,g2,h₁,h₂,h₃,h₄,below,hd,k,f,hdRead,kRead,fRead]
    · simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,Kept,
        before,Located,roll,effect,OnStreamClose.X86_64.stepEffect,OnStreamClose.X86_64.load,instructions,
        handle,count,table,tab,cnt,ev,lowZero,Regs.get,record_eq,trace,offsets,permits,
        observationAt,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        e.entry,e.live,e.codeImage,val,Value.isZero,ShellSize.X86_64.trunc_quad,Cpu.setRipChecked,can,dst,im,resetDelta,callEffect,store,staged,write,word,StreamReset.word,HeapFree.word,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q.row,widened,BitVec.add_assoc,link,frame,g1,g2,h₁,h₂,below,hd,k,f,hdRead,kRead,fRead]
  · simp [path,route,found,hit,inTable,matchesGeneration,live,app,visible,Ready,Kept,
        before,Located,roll,effect,OnStreamClose.X86_64.stepEffect,OnStreamClose.X86_64.load,instructions,
        handle,count,table,tab,cnt,ev,lowZero,Regs.get,record_eq,trace,offsets,permits,
        observationAt,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        e.entry,e.live,e.codeImage,val,Value.isZero,ShellSize.X86_64.trunc_quad,Cpu.setRipChecked,can,dst,im,resetDelta,callEffect,store,staged,write,word,StreamReset.word,HeapFree.word,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q.row,widened,BitVec.add_assoc,link,frame,g1,g2,h₁,outside h₁]

end Libp2p.OnStreamReset.X86_64
