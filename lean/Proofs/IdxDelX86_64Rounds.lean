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



open IdxAdd (incoming incoming_word reduceStep reduce_word reduce reduced_lt)
private theorem carry (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem countdown (a : Val) (f : Flags) :
    Cc.eval .ne (Flags.dec .q a f) = !(a - 1#64 == 0#64) := by
  simp [Cc.eval, Flags.dec, Flags.fromResult, Flags.subResult, Value.isZero]

private theorem combine (x : Val) (r : Nat) :
    (x >>> (63 : Nat)) + BitVec.ofNat 64 r * 2#64 = BitVec.ofNat 64 (incoming x r) := by
  rw [← incoming_word, BitVec.shiftLeft_eq_mul_twoPow]
  rfl


theorem stepRound (e : Boundary r b s q) {x : Entry} {h j acc : Word} {n rem : Nat}
    (inv : Reducing s q h j x acc rem (n+1) t b) (st : Stable (owned s q) s.mem t.mem)
    (bound : rem < q.slots) (left : n < 64) :
    ∃ u, Segment r b t (roundTrace b s.regs.rsi) u ∧ Reducing s q h j x (acc+acc) (reduceStep q.slots acc rem) n u b ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,res,count,accum⟩ := inv
  simp at pc
  have im := loaded e st
  have down : BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have zeroCount : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change n % 2^64 = 0 ↔ _
    omega
  have result := reduce_word acc bound e.valid.upper
  simp only [BitVec.toNat_ofNat] at result
  change (if q.slots % 18446744073709551616 ≤ incoming acc rem % 18446744073709551616 then _ else _) = _ at result
  have slots := slotsAt e st
  have ok : canonical (b+75#64) = true := e.branch 75 (by decide)
  let xs : List (Fin 64) := [18, 19, 20, 21, 22, 23, 24, 25, 26]
  have check : Located b t xs ∧ trace t xs = roundTrace b s.regs.rsi ∧
      Reducing s q h j x (acc+acc) (reduceStep q.slots acc rem) n (roll t xs) b ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,res,count,accum,slots,Reducing,roundTrace,down,Flags.subResult,ok,combine,carry,zeroCount,countdown,result]
    all_goals by_cases hn : n = 0 <;> simp [hn]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [roundTrace,permits]
    simpa [word] using e.header 0 (by decide)
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩

end Libp2p.IdxDel.X86_64
