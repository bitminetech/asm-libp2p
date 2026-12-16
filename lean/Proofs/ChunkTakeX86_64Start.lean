import Proofs.OnStreamCloseX86_64Ready
import Proofs.ChunkTakeX86_64Held

namespace Libp2p.ChunkTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem beginCopy (e : Boundary r b s q) :
    ∃ u, Segment r b s (initial b s q ++ (if remaining q < q.limit then [] else clamp b) ++ prepareCopy b s) u ∧
      Held s u q (b+50) (source s.regs.rdi q) (dest s.regs.rdx q) (count q) ∧ u.mem = s.mem := by
  have gl := (grantCell e (chunkCell e.valid s.regs.rdi 8 (by decide) (by decide))).1
  have gs := (grantCell e (chunkCell e.valid s.regs.rdi 16 (by decide) (by decide))).1

  have g0 := e.input
  have g1 := e.limitRead
  have g2 := e.shiftRead
  have can : canonical (b+33#64) = true := e.c33
  have addr : q.heap.offset + s.regs.rdi = s.regs.rdi + q.heap.offset := BitVec.add_comm ..
  have f := e.fields

  have h0 := f.heap.1
  have h1 := f.limit
  have h2 := f.shift
  have h3 := f.length
  have h4 := f.sent
  simp [read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc] at gl gs g0 g1 g2 addr h0 h1 h2 h3 h4
  by_cases lt : remaining q < q.limit
  · rw [if_pos lt]
    simp [remaining,BitVec.lt_def] at lt
    let path : List (Fin 44) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14]
    have all : Located b s path ∧ trace s path = initial b s q ++ [] ++ prepareCopy b s ∧
        (∀ o ∈ initial b s q ++ [] ++ prepareCopy b s, permits r o) ∧
        Held s (roll s path) q (b+50) (source s.regs.rdi q) (dest s.regs.rdx q) (count q) ∧ (roll s path).mem = s.mem := by
      simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
        permits,observationAt,instructions,sites,offsets,Kept,
        Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
        Cpu.undefBit,Value.writeView,ret,e.codeImage,e.entry,e.live,below,
        PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
        ShellSize.X86_64.trunc_quad,read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc,
        initial,clamp,prepareCopy,Held,count,remaining,BitVec.lt_def,lt,gl,gs,g0,g1,g2,addr,h0,h1,h2,h3,h4,can]
    obtain ⟨l,tr,ok,rest⟩ := all
    exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩
  · rw [if_neg lt]
    simp [remaining,BitVec.lt_def] at lt
    have ge := Nat.not_lt_of_ge lt
    let path : List (Fin 44) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    have all : Located b s path ∧ trace s path = initial b s q ++ clamp b ++ prepareCopy b s ∧
        (∀ o ∈ initial b s q ++ clamp b ++ prepareCopy b s, permits r o) ∧
        Held s (roll s path) q (b+50) (source s.regs.rdi q) (dest s.regs.rdx q) (count q) ∧ (roll s path).mem = s.mem := by
      simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
        permits,observationAt,instructions,sites,offsets,Kept,
        Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
        Cpu.undefBit,Value.writeView,ret,e.codeImage,e.entry,e.live,below,
        PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
        ShellSize.X86_64.trunc_quad,read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc,
        initial,clamp,prepareCopy,Held,count,remaining,BitVec.lt_def,lt,gl,gs,g0,g1,g2,addr,h0,h1,h2,h3,h4,can,ge]
    obtain ⟨l,tr,ok,rest⟩ := all
    exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.ChunkTake.X86_64
