import Proofs.StreamResetX86_64Equal
import Proofs.StreamAbortX86_64Segments
import Proofs.StreamAbortReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.StreamAbort.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩



theorem initial (s : Cpu) (q : Request) : Stable (owned s q) s.mem s.mem :=
  fun _ _ => rfl


theorem actionRange (s : Cpu) {a : Val} {k : Nat} (h : k + 8 ≤ q.failure.extent)
    (ha : Region (actions s + word k) 8 a) : owned s q a :=
  .inr (.inl (asRegion.mp (subrange k h (asRegion.mpr ha))))

theorem cursorRange (e : Boundary r b s q) {a : Val} {k : Nat} (h : ¬room q < word (k+8)) (small : k ≤ 24)
    (ha : Region (actions s + cursor q + word k) 8 a) : owned s q a := by
  have inside : q.failure.offset + q.failure.count ≤ q.failure.extent := e.valid.actions.within
  rw [BitVec.lt_def,roomValue e.valid,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  apply actionRange s (k:=q.failure.offset + q.failure.count + k) (by omega)
  simpa only [cursor,offset,count,word,BitVec.ofNat_add,BitVec.add_assoc] using ha

theorem resetWrites (e : Boundary r b s q) (fit : ¬room q < 24) :
    ImageLoaded b (write s.mem (actions s+16) (count q+24)) ∧
    ImageLoaded b (write (write s.mem (actions s+16) (count q+24)) (actions s+cursor q) (24)) ∧
    ImageLoaded b (write (write (write s.mem (actions s+16) (count q+24)) (actions s+cursor q) (24)) (actions s+cursor q+8) (15)) ∧
    ImageLoaded b (write (write (write (write s.mem (actions s+16) (count q+24)) (actions s+cursor q) (24)) (actions s+cursor q+8) (15)) (actions s+cursor q+16) (q.handle)) ∧
    Stable (owned s q) s.mem (write (write (write (write s.mem (actions s+16) (count q+24)) (actions s+cursor q) (24)) (actions s+cursor q+8) (15)) (actions s+cursor q+16) (q.handle)) := by
  have st0 := initial s q
  have h : ¬room q < 24 := by bv_omega
  have bound : 24 ≤ q.failure.extent := by
    have lo : 24 ≤ q.failure.offset := e.valid.actions.header
    have hi : q.failure.offset + q.failure.count ≤ q.failure.extent := e.valid.actions.within
    omega
  have st1 := st0.word (p:=(actions s+16)) (v:=(count q+24)) (fun _ h0 => actionRange s (k:=16) bound h0)
  have st2 := st1.word (p:=(actions s+cursor q)) (v:=(24)) (fun _ h0 => cursorRange (k:=0) e (by bv_omega) (by decide) (by simpa [word] using h0))
  have st3 := st2.word (p:=(actions s+cursor q+8)) (v:=(15)) (fun _ h0 => cursorRange (k:=8) e (by bv_omega) (by decide) h0)
  have st4 := st3.word (p:=(actions s+cursor q+16)) (v:=(q.handle)) (fun _ h0 => cursorRange (k:=16) e (by bv_omega) (by decide) h0)
  exact ⟨loaded e st1,
    loaded e st2,
    loaded e st3,
    loaded e st4,
    st4⟩

theorem failedWrites (e : Boundary r b s q) (fit : ¬room q < 32) :
    ImageLoaded b (write s.mem (actions s+cursor q+24) (q.failure.reason)) ∧
    ImageLoaded b (write (write s.mem (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) ∧
    ImageLoaded b (write (write (write s.mem (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) (actions s+cursor q) (32)) ∧
    ImageLoaded b (write (write (write (write s.mem (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) (actions s+cursor q) (32)) (actions s+cursor q+8) (12)) ∧
    ImageLoaded b (write (write (write (write (write s.mem (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) (actions s+cursor q) (32)) (actions s+cursor q+8) (12)) (actions s+cursor q+16) (q.failure.tag)) ∧
    Stable (owned s q) s.mem (write (write (write (write (write s.mem (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) (actions s+cursor q) (32)) (actions s+cursor q+8) (12)) (actions s+cursor q+16) (q.failure.tag)) := by
  have st0 := initial s q
  have h : ¬room q < 24 := by bv_omega
  have bound : 24 ≤ q.failure.extent := by
    have lo : 24 ≤ q.failure.offset := e.valid.actions.header
    have hi : q.failure.offset + q.failure.count ≤ q.failure.extent := e.valid.actions.within
    omega
  have h32 : ¬room q < 32 := fit
  have st1 := st0.word (p:=(actions s+cursor q+24)) (v:=(q.failure.reason)) (fun _ h0 => cursorRange (k:=24) e h32 (by decide) h0)
  have st2 := st1.word (p:=(actions s+16)) (v:=(count q+32)) (fun _ h0 => actionRange s (k:=16) bound h0)
  have st3 := st2.word (p:=(actions s+cursor q)) (v:=(32)) (fun _ h0 => cursorRange (k:=0) e (by bv_omega) (by decide) (by simpa [word] using h0))
  have st4 := st3.word (p:=(actions s+cursor q+8)) (v:=(12)) (fun _ h0 => cursorRange (k:=8) e (by bv_omega) (by decide) h0)
  have st5 := st4.word (p:=(actions s+cursor q+16)) (v:=(q.failure.tag)) (fun _ h0 => cursorRange (k:=16) e (by bv_omega) (by decide) h0)
  exact ⟨loaded e st1,
    loaded e st2,
    loaded e st3,
    loaded e st4,
    loaded e st5,
    st5⟩

end Libp2p.StreamAbort.X86_64
