import Proofs.OnTopicParamsX86_64Setup
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.OnTopicParams.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



def updateRoll (back : Val) (t : Cpu) : List (Fin 35) → Cpu
  | [] => t
  | i::is => updateRoll back (effectBy back firstBack backDelta i t) is

theorem updateRoll_eq (t : Cpu) (xs : List (Fin 35)) : roll t xs = updateRoll updateBack t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons i is ih => exact ih _

theorem setFlag (e : Boundary r b s q) {i : Nat} (hi : i < q.entries.length)
    (fr : Frame (b+102) s t (word i)) (mem : t.mem = s.mem)
    (dest : t.regs.r8 = record s.regs.rdi q i) :
    ∃ u, Segment r b t (updateTrace b (record s.regs.rdi q i)) u ∧
      Copy (b+75) s q i 38 u ∧ u.mem = write s.mem (record s.regs.rdi q i+8) (q.flags i ||| 2) := by
  obtain ⟨pc,live,kept,srcPtr,outPtr,idx,stack⟩ := fr
  have h1 := (available (s := s) hi).2.1
  have grant0 := e.readFlags i hi
  have grant1 := e.writes _ h1
  have flag := e.flags i hi
  have im := loaded e (initial s q)
  have im1 := loaded e (storeStable (initial s q) h1 (q.flags i ||| 2))
  have off : displacement 38 = 304#64 := rfl
  let xs : List (Fin 35) := [29,30,31,32,33,34]
  have c75 : canonical (b+75#64) = true := e.branch75
  have check : Located b t xs ∧ trace t xs = updateTrace b (record s.regs.rdi q i) := by
    simp [ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack dest mem grant0 grant1 im im1 flag off
    unfold Kept at kept
    simp [Frame,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,dest,mem,grant0,grant1,im,im1,flag,off,updateTrace,c75,(show Value.trunc .d 304#64 = 304#64 by decide)]
  obtain ⟨loc,tr⟩ := check
  have go (back : Val) (eq : 125#64 + back = 75#64) :
      Copy (b+75) s q i 38 (updateRoll back t xs) ∧ (updateRoll back t xs).mem = write s.mem (record s.regs.rdi q i+8) (q.flags i ||| 2) := by
    simp [ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack dest mem grant0 grant1 im im1 flag off
    unfold Kept at kept
    simp [Frame,updateRoll,eq,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,dest,mem,grant0,grant1,im,im1,flag,off,updateTrace,c75,(show Value.trunc .d 304#64 = 304#64 by decide)]
  have ready : Copy (b+75) s q i 38 (roll t xs) ∧ (roll t xs).mem = write s.mem (record s.regs.rdi q i+8) (q.flags i ||| 2) := by
    rw [updateRoll_eq]
    exact go updateBack (by decide +kernel)
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [updateTrace,permits]
    exact ⟨grant0,grant1⟩
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩

end Libp2p.OnTopicParams.X86_64
