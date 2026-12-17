import Proofs.CtlIdontwantRISCV64Copy
import Proofs.CtlIdontwantRISCV64Stamp
import Proofs.CtlIdontwantRISCV64Choose
import Proofs.CtlIdontwantRISCV64Flow
noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte subrange)
variable {left head : Word} {o : Response}

variable {m : Machine} {q : Request}

theorem copyLoop {cur h0 : Word} {j n : Nat} {x dst : Word}
    (e : Boundary c p s) (hb : h0 < c.q.slots)
    (src : x.toNat + n ≤ c.q.input.length) (dest : dst = entry c.ring h0+16+word j)
    (room : j+n ≤ 32) (nz : 0 < n)
    (h : Copying c p s t m 106 cur x (word n) dst)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (copyTrace c n x dst) u ∧
      Waiting c p s u (bytes c.q (storeByte p) n x dst m) 113 cur ∧
      Ready (storage c p s) c.q (bytes c.q (storeByte p) n x dst m) left head := by
  induction n generalizing t m j x dst with
  | zero => omega
  | succ n ih =>
    have bound : x.toNat < c.q.input.length := by omega
    have inside : ByteTarget (storage c p s) c.q dst := ⟨h0,hb,j,by omega,dest⟩
    have dec : word (n+1)-1 = word n := by simp [word,BitVec.ofNat_add]; bv_omega
    have next := z.push (laws e) inside (byteAt c.q x.toNat)
    rw [copyTrace,bytes]
    by_cases last : n = 0
    · subst n
      obtain ⟨u,step,done⟩ := copyLast bound inside (dec.trans rfl) e h z
      rw [copyTrace,bytes,List.append_nil]
      exact ⟨u,step,done,next⟩
    have more : word (n+1)-1 ≠ 0 := by
      rw [dec]
      intro zero
      have := congrArg BitVec.toNat zero
      simp [word,Nat.mod_eq_of_lt (show n < 2^64 by omega)] at this
      omega
    obtain ⟨u,step,mid⟩ := copyMore bound inside more e h z
    rw [dec] at mid
    have nextSrc : (x+1).toNat + n ≤ c.q.input.length := by
      have := e.valid.count
      simp [BitVec.toNat_add,Nat.mod_eq_of_lt (show x.toNat+1 < 2^64 by omega)]
      omega
    have nextDst : dst+1 = entry c.ring h0+16+word (j+1) := by
      simp [dest,word,BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨v,rest,done,state⟩ := ih nextSrc nextDst (by omega) (by omega) mid next
    exact ⟨v,step.append rest,done,state⟩

theorem executeInsert (e : Boundary c p s) (hb : head < c.q.slots)
    (ok : usable o) (slice : Slice c.q o)
    (h : Pending c p s t m 93 o.next o.value o.length)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (insertTrace c o head) u ∧
      Waiting c p s u (insert c.q (storeWord p) (storeByte p) c.actions c.ring head o m) 113 o.next ∧
      Ready (storage c p s) c.q (insert c.q (storeWord p) (storeByte p) c.actions c.ring head o m) left (bump c.q head) := by
  have choice : ∃ v, Segment c.base c.caller t (phase c choosePath ++
      if head+1 = c.q.slots then phase c wrapPath else []) v ∧ Header c p s v m o head := by
    split
    · exact chooseWrap (by assumption) e h z
    rw [List.append_nil]
    exact chooseNext (by assumption) e h z
  obtain ⟨v,a,vh⟩ := choice
  obtain ⟨w,b1,wh⟩ := moveHead e vh z
  have zm := z.move (laws e)
  obtain ⟨u,c1,uh⟩ := stamp (o:=o) hb e wh zm
  have zt := zm.record (laws e) hb (.inl rfl) c.q.heartbeat
  have zl := zt.record (laws e) hb (.inr rfl) o.length
  have len : o.length = word o.length.toNat := by simp [word]
  conv at uh => arg 9; rw [len]
  obtain ⟨fin,d,done,state⟩ := copyLoop (j:=0) e hb slice (by simp [word]) (by simpa using ok.2) ok.1 uh zl
  exact ⟨fin,((a.append b1).append c1).append d,done,state⟩

end Libp2p.CtlIdontwant.RISCV64
