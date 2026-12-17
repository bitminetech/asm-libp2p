import Proofs.CtlIdontwantARM64Copy
import Proofs.CtlIdontwantARM64Stamp
import Proofs.CtlIdontwantARM64Choose
import Proofs.CtlIdontwantARM64Flow
namespace Libp2p.CtlIdontwant.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


open SeenFind (AtByte)
variable {left head : Word} {o : Response}


theorem copyLoop {cur h0 : Word} {j n : Nat} {x dst : Word}
    (e : CallBoundary b s q) (hb : h0 < q.slots)
    (src : x.toNat + n ≤ q.input.length) (dest : dst = entry (ring s) h0+16+word j)
    (room : j+n ≤ 32) (nz : 0 < n)
    (h : Copying b s t q m 460 cur x (word n) dst)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (copyTrace b s q n x dst) u ∧
      Waiting b s u q (bytes q putByte n x dst m) 488 cur ∧
      Ready (storage s q) q (bytes q putByte n x dst m) left head := by
  induction n generalizing t m j x dst with
  | zero => omega
  | succ n ih =>
    have bound : x.toNat < q.input.length := by omega
    have inside : ByteTarget (storage s q) q dst := ⟨h0,hb,j,by omega,dest⟩
    have dec : word (n+1)-1 = word n := by simp [word,BitVec.ofNat_add]; bv_omega
    have next := z.push (laws e) inside (byteAt q x.toNat)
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
    have nextSrc : (x+1).toNat + n ≤ q.input.length := by
      have := e.valid.count
      simp [BitVec.toNat_add,Nat.mod_eq_of_lt (show x.toNat+1 < 2^64 by omega)]
      omega
    have nextDst : dst+1 = entry (ring s) h0+16+word (j+1) := by
      simp [dest,word,BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨v,rest,done,state⟩ := ih nextSrc nextDst (by omega) (by omega) mid next
    exact ⟨v,step.append rest,done,state⟩

theorem executeInsert (e : CallBoundary b s q) (hb : head < q.slots)
    (ok : usable o) (slice : Slice q o)
    (h : Pending b s t q m 408 o.next o.value o.length)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (insertTrace b s q o head) u ∧
      Waiting b s u q (insert q write putByte (arg s) (ring s) head o m) 488 o.next ∧
      Ready (storage s q) q (insert q write putByte (arg s) (ring s) head o m) left (bump q head) := by
  have choice : ∃ v, Segment b t (phase b s q choosePath ++
      if head+1 = q.slots then phase b s q wrapPath else []) v ∧ Header b s v q m o head := by
    split
    · exact chooseWrap (by assumption) e h z
    rw [List.append_nil]
    exact chooseNext (by assumption) e h z
  obtain ⟨v,a,vh⟩ := choice
  obtain ⟨w,b1,wh⟩ := moveHead e vh z
  have zm := z.move (laws e)
  obtain ⟨u,c1,uh⟩ := stamp (o:=o) hb e wh zm
  have zt := zm.record (laws e) hb (.inl rfl) q.heartbeat
  have zl := zt.record (laws e) hb (.inr rfl) o.length
  have len : o.length = word o.length.toNat := by simp [word]
  conv at uh => arg 9; rw [len]
  obtain ⟨fin,d,done,state⟩ := copyLoop (j:=0) e hb slice (by simp [word]) (by simpa using ok.2) ok.1 uh zl
  exact ⟨fin,((a.append b1).append c1).append d,done,state⟩

end Libp2p.CtlIdontwant.ARM64
