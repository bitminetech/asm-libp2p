import Proofs.QFinX86_64Segments
import Proofs.QFinReference
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.QFin.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

theorem dead (e : Boundary r b s q) (hi : hasKey q) (hm : mapped q) (hl : ¬live q) :
    ∃ u, Segment r b s (visits b s q) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = s.mem := by
  let path : List (Fin 23) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20]
  obtain ⟨ha,coff,mo,soff,field,fields⟩ := e.fields
  have gh := e.handle
  have gc := e.count
  have testI : (Slot.low32 q.id < word q.geom.count) ↔ True := by
    simpa only [iff_true,iff_false] using hi
  have gm := e.mapField
  have gi := e.mapIndex hi
  have testM : (idx q < word q.geom.count) ↔ True := by
    simpa only [iff_true,iff_false] using hm
  have ix : Slot.low32 (s.mem.readSize .d (entry s.regs.rdi q)) = idx q :=
    congrArg (BitVec.setWidth 64) (field hi)
  obtain ⟨he,hb⟩ := fields hi hm
  have gs := e.startField
  have gr := e.header hi hm
  have testL : (Slot.high32 q.header = 0) ↔ True := by
    simpa [live] using hl
  have flag (f : Flags) (x y z : Bool) :
      Cc.eval .e (Flags.shiftFlags .shr .q q.header 0#64 32 x y z f) = true := by
    have H := OnStreamClose.X86_64.shiftFlag q.header f x y z
    rw [testL.mpr trivial] at H
    exact H
  have j71 := e.c71
  have j74 := e.c74
  have below : (q.geom.count % 18446744073709551616 ≤ (Slot.low32 q.id).toNat) ↔ False := by
    simpa [BitVec.lt_def,word] using (not_congr testI)
  have beyond : (q.geom.count % 18446744073709551616 ≤ (idx q).toNat) ↔ False := by
    simpa [BitVec.lt_def,word] using (not_congr testM)
  have can := e.canonicalRet
  simp [read,write,ret,BitVec.add_assoc,show ∀ x : Val, x <<< 2 = x * 4 by intro x; rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl,word,BitVec.ofNat_add,record,QFin.entry,key,token] at ha coff gh gc testI mo gm gi testM ix soff he gs gr testL j71 j74 can
  have all : Located b s path ∧ trace s path = visits b s q ∧
      (∀ o ∈ visits b s q, permits r o) ∧
      Preserved s (roll s path) ∧ (roll s path).regs.rax = 0 ∧ (roll s path).mem = s.mem := by
    simp [visits,route,path,Ready,word,BitVec.ofNat_add,record,QFin.entry,key,token,Preserved,Kept,trace,Located,roll,effect,load,plus,combine,shiftLeft,OnStreamClose.X86_64.shiftRight32,OnStreamClose.X86_64.advanced,ShellSize.X86_64.multiplied,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      e.c71,e.c74,OnStreamClose.X86_64.shiftFlag,OnStreamClose.X86_64.aeFlag,OnStreamClose.X86_64.neFlag,OnStreamClose.X86_64.logic_ne,Slot.X86_64.trunc_double,OnStreamClose.X86_64.twice,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,(show Value.trunc .d 0#64 = 0#64 by decide),
      (show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 28#64 = 28#64 by decide),
      hi,hm,hl,ha,coff,gh,gc,testI,mo,gm,gi,testM,ix,soff,he,gs,gr,testL,flag,below,j71,j74,beyond,can,QFinNotify.X86_64.Kept,show ∀ x : Val, x <<< 2 = x * 4 by intro x; rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl,BitVec.add_comm (word q.map) s.regs.rdi]
  exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.QFin.X86_64
