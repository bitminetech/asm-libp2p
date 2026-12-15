import Proofs.IdxDelX86_64Frame
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem initHash (e : Boundary r b s q) {x : Entry} (hx : x ∈ q.target :: q.entries)
    {h j : Word} (inv : HashStart s q h j x t b) (st : Stable (owned s q) s.mem t.mem)
    (len : s.mem.readSize .q (row s.regs.rdx q x) = word x.length) :
    ∃ u, Segment r b t (initTrace b s.regs.rsi (row s.regs.rdx q x)) u ∧
      Mixing s q h j x (row s.regs.rdx q x+8) Hash.offsetBasis x.length u b ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,num⟩ := inv
  have im := loaded e st
  have length := (readRow e st hx).trans len
  have baseEq : word x.index * word q.stride + s.regs.rdx = row s.regs.rdx q x := by
    rw [row,word,BitVec.ofNat_mul,BitVec.add_comm]

  have strd : t.mem.readSize .q (s.regs.rsi+16) = word q.stride :=
    (headerKept e st 2 (by decide)).trans e.data.2.2.1
  simp at strd
  let xs : List (Fin 64) := [2, 3, 4, 5, 6]
  have check : Located b t xs ∧ trace t xs = initTrace b s.regs.rsi (row s.regs.rdx q x) ∧
      Mixing s q h j x (row s.regs.rdx q x+8) Hash.offsetBasis x.length (roll t xs) b ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,num,length,baseEq,strd,Mixing,initTrace,Hash.offsetBasis,Hash.prime]
    all_goals rw [← BitVec.add_assoc,baseEq]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [initTrace,permits]
    exact ⟨e.header 2 (by decide),(e.rows x hx).1⟩
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩

end Libp2p.IdxDel.X86_64
