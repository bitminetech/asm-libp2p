import Proofs.IdxDelRISCV64Init
import Proofs.IdxDelRISCV64Rounds
noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




open IdxAdd (reduce reduceStep reduced_lt)

theorem mixLoop (e : Boundary c p s) {x : Entry} (hx : x ∈ c.q.target :: c.q.entries)
    {h ptr acc : Word} {j : Option Word} {i k : Nat} {vs : List UInt8}
    (inv : Mixing c p s t h j x ptr acc vs.length) (safe : Intact c p s i t)
    (addr : ptr = row c.table c.q x+8+word k) (count : k+vs.length ≤ 32)
    (data : IdxFind.Stored (p.view s).byteAt ptr (vs.map UInt8.toBitVec)) :
    ∃ u, Segment c.base c.caller t (hashBytes c.base ptr vs.length) u ∧
      Reducing c p s u h j x (vs.foldl Hash.mix acc) 0 64 ∧ u.mem = t.mem := by
  induction vs generalizing t acc k ptr with
  | nil => exact startReduce e inv
  | cons v vs ih =>
    simp only [List.length_cons] at count
    have hk : k < 32 := by omega
    subst ptr
    rw [List.map_cons,IdxFind.Stored] at data
    obtain ⟨w,first,step,mw⟩ := mixByte e (n:=vs.length) (by omega)
      ((readByteKept e safe hx k hk).trans data.1) (readID e hx k hk) inv
    have addr' : row c.table c.q x+8+word k+1 = row c.table c.q x+8+word (k+1) := by
      simp [word,BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨u,rest,last,mu⟩ := ih step (safe.transport mw) addr' (by omega) data.2
    exact ⟨u,first.append rest,last,mu.trans mw⟩

theorem reduceLoop (e : Boundary c p s) {x : Entry} {h acc : Word} {j : Option Word} {n rem : Nat}
    (inv : Reducing c p s t h j x acc rem n)
    (bound : rem < c.q.slots) (left : n ≤ 64) :
    ∃ u y, Segment c.base c.caller t (rounds c.base c.key n) u ∧
      Reducing c p s u h j x y (reduce c.q.slots acc rem n) 0 ∧ u.mem = t.mem := by
  induction n generalizing acc rem t with
  | zero => exact ⟨t,acc,.done _,inv,rfl⟩
  | succ n ih =>
    obtain ⟨w,first,step,mw⟩ := stepRound e inv bound left
    obtain ⟨u,y,tail,last,mu⟩ := ih step (reduced_lt acc bound) (by omega)
    exact ⟨u,y,first.append tail,last,mu.trans mw⟩

theorem hashEntry (e : Boundary c p s) {x : Entry} (hx : x ∈ c.q.target :: c.q.entries)
    {h : Word} {j : Option Word} {i : Nat} (inv : HashStart c p s t h j x)
    (safe : Intact c p s i t) (data : EntryAt (loadWord p s) (p.view s).byteAt c.table c.q x) :
    ∃ u y, Segment c.base c.caller t (hashTrace c.base c.key (row c.table c.q x) x) u ∧
      Reducing c p s u h j x y (home c.q x) 0 ∧ u.mem = t.mem := by
  obtain ⟨w,start,iw,mw⟩ := initHash e hx inv ((readRowKept e safe hx).trans data.1)
  have size : (bytes x).length = x.length := by simp [bytes]
  have bound : x.length ≤ 32 := by simpa only [(e.valid.bounds x hx).2] using x.fits
  rw [← size] at iw
  obtain ⟨v,body,iv,mv⟩ := mixLoop e hx (vs:=bytes x) (k:=0) iw (safe.transport mw)
    (by simp [word]) (by omega) data.2
  obtain ⟨u,y,finish,iu,mu⟩ := reduceLoop e iv e.valid.positive (by decide)
  rw [size] at body
  change Reducing c p s u h j x y (reduce c.q.slots (Hash.digest (bytes x)) 0 64) 0 at iu
  rw [reduce_home e.valid] at iu
  exact ⟨u,y,(start.append body).append finish,iu,mu.trans (mv.trans mw)⟩

end Libp2p.IdxDel.RISCV64
