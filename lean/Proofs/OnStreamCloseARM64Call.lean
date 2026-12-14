import Proofs.OnStreamCloseARM64Ready

namespace Libp2p.OnStreamClose.ARM64
open Arm64
open Libp2p.Slot (low32 high32)
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

def callSites (q : Request) : List Nat :=
  route q
    [0, 1, 2, 3, 4]
    [5, 6, 7, 8, 9, 10, 11, 12]
    [13, 14]
    [15, 16, 17]
    [18, 19]
    [20, 21]
    [22, 23]

theorem call_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites q
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s q f.mem ∧ observePath s path = events b s q := by
  have tab := entry.table
  simp at tab
  obtain ⟨handle,count,table,row⟩ := entry.data
  have initial : Ready b s q s.mem := ⟨entry.code,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  by_cases h₁ : low32 q.handle < BitVec.ofNat 64 q.streams.count
  · have inside : inTable q := h₁
    obtain ⟨hd,k,f⟩ := row inside
    obtain ⟨hdRead,kRead,fRead,fw⟩ := entry.row inside
    have final := initial.size entry inside
    unfold pending at final
    by_cases h₂ : low32 (header q) = high32 q.handle
    · by_cases h₃ : high32 (header q) = 0#64
      · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,entry.count,entry.handle,initial,record_eq,AppStream.reported,
        observePath,write,permitted,accesses,evalAddrMode,flags_adv,compare_z,cmp32_zero,carry,
        entry.start,entry.running,entry.code,low_high,location_eq q,BitVec.add_assoc,h₁,h₂,h₃,hd,k,f,hdRead,kRead,fRead,fw,final,final.code]
      · by_cases h₄ : kind q = 3#64
        · cases h₅ : (flags q)[7]
          · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,entry.count,entry.handle,initial,record_eq,AppStream.reported,
        observePath,write,permitted,accesses,evalAddrMode,flags_adv,compare_z,cmp32_zero,carry,
        entry.start,entry.running,entry.code,low_high,location_eq q,BitVec.add_assoc,h₁,h₂,h₃,h₄,h₅,hd,k,f,hdRead,kRead,fRead,fw,final,final.code]
          · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,entry.count,entry.handle,initial,record_eq,AppStream.reported,
        observePath,write,permitted,accesses,evalAddrMode,flags_adv,compare_z,cmp32_zero,carry,
        entry.start,entry.running,entry.code,low_high,location_eq q,BitVec.add_assoc,h₁,h₂,h₃,h₄,h₅,hd,k,f,hdRead,kRead,fRead,fw,final,final.code]
        · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,entry.count,entry.handle,initial,record_eq,AppStream.reported,
        observePath,write,permitted,accesses,evalAddrMode,flags_adv,compare_z,cmp32_zero,carry,
        entry.start,entry.running,entry.code,low_high,location_eq q,BitVec.add_assoc,h₁,h₂,h₃,h₄,hd,k,f,hdRead,kRead,fRead,fw,final,final.code]
    · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,entry.count,entry.handle,initial,record_eq,AppStream.reported,
        observePath,write,permitted,accesses,evalAddrMode,flags_adv,compare_z,cmp32_zero,carry,
        entry.start,entry.running,entry.code,low_high,location_eq q,BitVec.add_assoc,h₁,h₂,hd,k,f,hdRead,kRead,fRead,fw,final,final.code]
  · simp [callSites,route,hit,inTable,matchesGeneration,live,app,visible,expected,
        pending,events,publicTrace,Located,roll,stepEffect,load,instructions,
        handle,count,table,tab,entry.count,entry.handle,initial,record_eq,AppStream.reported,
        observePath,write,permitted,accesses,evalAddrMode,flags_adv,compare_z,cmp32_zero,carry,
        entry.start,entry.running,entry.code,low_high,location_eq q,BitVec.add_assoc,h₁]

end Libp2p.OnStreamClose.ARM64
