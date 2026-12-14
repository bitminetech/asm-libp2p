import Proofs.PeerFindX86_64Loop

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open VarintLength.X86_64 (ambient)

theorem runLoop {base : Val} {id : PeerID} {es : List Entry} {s : Cpu} {offset : Nat}
    (ctx : Context base id s) (places : Targets base)
    (pc : s.rip = base + 43)
    (cursor : s.regs.r12 = s.regs.r15 + BitVec.ofNat 64 offset)
    (count : s.regs.r13.toNat = es.length)
    (records : Records s.regs.rsp s.regs.r12 s.mem es) :
    ∃ t events, Run base events s t ∧
      LoopTrace base s.regs.rsp s.regs.rbx id s.regs.r12 es events ∧
      Exit base s t (search id offset es).1 := by
  induction es generalizing s offset with
  | nil =>
    obtain ⟨t,run,result⟩ := exhausted ctx places pc count
    exact ⟨t,_,run,rfl,result⟩
  | cons e es ih =>
    rw [Records] at records
    rw [List.length_cons] at count
    have nonempty : s.regs.r13 ≠ 0 := by
      intro z
      rw [z] at count
      change 0 = es.length + 1 at count
      omega
    obtain ⟨u,a,seen,log,keep,atBranch,live⟩ := attempt ctx places pc nonempty records.1
    unfold branchPC at atBranch
    by_cases hit : qualifies id e = true
    · rw [if_pos hit] at atBranch
      obtain ⟨t,finish,result⟩ := matched ctx places cursor atBranch live keep
      refine ⟨t,_,seen.append finish,?_,?_⟩
      · rw [LoopTrace]
        exact ⟨a,log,by rw [if_pos hit]⟩
      · simpa only [search, if_pos hit] using result
    · rw [if_neg hit] at atBranch
      obtain ⟨w,step,next,pos,cur,num,rows,sp,out,q,row,env,frame⟩ :=
        advanceContext ctx places cursor count records.2 atBranch live keep
      obtain ⟨t,b,rest,trace,result⟩ := ih next pos cur num rows
      rw [sp,q,row] at trace
      refine ⟨t,_,(seen.append step).append rest,?_,result.pc,result.live,
        result.stack.trans sp,result.output.trans out,?_,result.env.trans env,?_⟩
      · rw [LoopTrace]
        exact ⟨a,log,by rw [if_neg hit]; exact ⟨b,trace,rfl⟩⟩
      · simpa only [search, if_neg hit] using result.value
      · have last := result.frame
        rw [sp] at last
        exact frame.trans last

#print axioms runLoop

end Libp2p.PeerFind.X86_64
