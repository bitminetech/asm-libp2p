import Proofs.OnStreamCloseX86_64Ready

namespace Libp2p.OnStreamClose.X86_64
open X86
open Libp2p.Slot (low32 high32)
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

def callSites (q : Request) : List Nat :=
  route q
    [0, 1, 2, 3]
    [4, 5, 6, 7, 8, 9]
    [10, 11]
    [12, 13]
    [14, 15, 16]
    [17, 18]
    [19, 20]

open Libp2p.ShellAddress.X86_64 (widened)
theorem unreported (a : Word) : (a &&& 128#64 = 0#64) ↔ AppStream.reported a = false := by
  have report := testedReport a
  cases h : AppStream.reported a <;> simp [h] at report ⊢ <;> exact report

theorem shiftZero (a : Val) (f : Flags) (cf ofl af : Bool) :
    Cc.eval .e (Flags.shiftFlags .shr .q a 0#64 32 cf ofl af f) = true := by
  change (Flags.shiftFlags .shr .q a 0#64 32 cf ofl af f).zf = _
  unfold Flags.shiftFlags
  rfl

theorem call_execution {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    let path := callSites q
    let f := roll s path
    Located rights b s path ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ Ready b s q f.mem ∧ f.mem = expected s q ∧
      eventPath s path = events b s q := by
  have tab := entry.table
  simp at tab
  have lowZero : low32 0#64 = 0#64 := rfl
  obtain ⟨handle,count,table,row⟩ := entry.data
  have initial : Ready b s q s.mem := ⟨entry.codeImage,rfl,fun _ _ => rfl⟩
  by_cases h₁ : low32 q.handle < BitVec.ofNat 64 q.streams.count
  · have inside : inTable q := h₁
    have below : ¬ q.streams.count % 18446744073709551616 ≤ (low32 q.handle).toNat := by
      simpa [BitVec.lt_def] using h₁
    obtain ⟨hd,k,f⟩ := row inside
    obtain ⟨hdRead,kRead,fRead,fw⟩ := entry.row inside
    have final := initial.size entry inside
    unfold pending at final
    by_cases h₂ : low32 (header q) = high32 q.handle
    · by_cases h₃ : high32 (header q) = 0#64
      · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,lowZero,Regs.get,entry.count,entry.handle,initial,record_eq,eventPath,offsets,permits,
        observationAt,plain,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        entry.entry,entry.live,entry.codeImage,entry.branches.finish,entry.canonicalRet,entry.readReturn,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q,zero,widened,BitVec.add_assoc,h₁,h₂,h₃,below,hd,k,f,hdRead,kRead,fRead,fw,final,final.code,final.link]
      · by_cases h₄ : kind q = 3#64
        · cases h₅ : AppStream.reported (flags q)
          · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,lowZero,Regs.get,entry.count,entry.handle,initial,record_eq,eventPath,offsets,permits,
        observationAt,plain,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        entry.entry,entry.live,entry.codeImage,entry.branches.finish,entry.canonicalRet,entry.readReturn,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q,zero,widened,BitVec.add_assoc,h₁,h₂,h₃,h₄,h₅,below,hd,k,f,hdRead,kRead,fRead,fw,final,final.code,final.link]
          · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,lowZero,Regs.get,entry.count,entry.handle,initial,record_eq,eventPath,offsets,permits,
        observationAt,plain,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        entry.entry,entry.live,entry.codeImage,entry.branches.finish,entry.canonicalRet,entry.readReturn,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q,zero,widened,BitVec.add_assoc,h₁,h₂,h₃,h₄,h₅,below,hd,k,f,hdRead,kRead,fRead,fw,final,final.code,final.link]
        · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,lowZero,Regs.get,entry.count,entry.handle,initial,record_eq,eventPath,offsets,permits,
        observationAt,plain,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        entry.entry,entry.live,entry.codeImage,entry.branches.finish,entry.canonicalRet,entry.readReturn,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q,zero,widened,BitVec.add_assoc,h₁,h₂,h₃,h₄,below,hd,k,f,hdRead,kRead,fRead,fw,final,final.code,final.link]
    · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,lowZero,Regs.get,entry.count,entry.handle,initial,record_eq,eventPath,offsets,permits,
        observationAt,plain,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        entry.entry,entry.live,entry.codeImage,entry.branches.finish,entry.canonicalRet,entry.readReturn,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q,zero,widened,BitVec.add_assoc,h₁,h₂,below,hd,k,f,hdRead,kRead,fRead,fw,final,final.code,final.link]
  · have beyond : q.streams.count % 18446744073709551616 ≤ (low32 q.handle).toNat := by
      simpa [BitVec.lt_def] using h₁
    simp [beyond,callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,lowZero,Regs.get,entry.count,entry.handle,initial,record_eq,eventPath,offsets,permits,
        observationAt,plain,sites,cmp,branch,shiftRight32,advanced,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
        Cpu.undefBit,ShellSize.X86_64.multiplied,Regs.set,Value.writeView,BitVec.truncate_eq_setWidth,
        entry.entry,entry.live,entry.codeImage,entry.branches.finish,entry.canonicalRet,entry.readReturn,
        aeFlag,neFlag,ne32Flag,shiftZero,shiftFlag,logic_e,unreported,Slot.X86_64.trunc_double,low_high,twice,
        location_eq_rev q,zero,widened,BitVec.add_assoc,h₁]

theorem call {rights : Rights} {base : Val} {s : Cpu} {q : Request}
    (entry : Boundary rights base s q) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s (events base s q) final ∧
      (events base s q).length ≤ 21 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      Ready base s q final.mem ∧ final.mem = expected s q := by
  obtain ⟨ready, pc, result, live, stack, frame, memory, observed⟩ := call_execution entry
  have run := ready.firstReturn entry.code pc entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, result, live, stack, ready.preserved, frame, memory⟩
  unfold events publicTrace route
  repeat' split
  all_goals simp

end Libp2p.OnStreamClose.X86_64
