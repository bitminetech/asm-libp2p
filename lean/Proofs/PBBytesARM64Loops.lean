import Proofs.PBBytesARM64More
import Proofs.PBBytesARM64Last
import Proofs.PBBytesARM64Copy
namespace Libp2p.PBBytes.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 44000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


open VarintPut (machineBytes)

theorem encode0 (e : CallBoundary b s q) (fuel : Nat) (v a d : Word)
    (fit : v.toNat < 128^fuel) (pos : 0 < fuel)
    (ht : Held s t q (b+32) a d v) (st : Stable (owned s q) s.mem t.mem)
    (dst : Span (Writable s q) d (machineBytes fuel v).length) :
    ∃ u w, Segment b t (varTrace (more0 b) (last0 b) d ((machineBytes fuel v).length-1)) u ∧
      Held s u q (b+68) a (address d (machineBytes fuel v).length) w ∧
      u.mem = emit Memory.write8 d t.mem (machineBytes fuel v) ∧
      Stable (owned s q) s.mem u.mem := by
  induction fuel generalizing t v d with
  | zero => omega
  | succ n ih =>
    have head := dst.first (digits _ _ fit pos)
    by_cases br : v.toNat < 128
    · obtain ⟨u,path,hu,mem,su⟩ := runlast0 e ht st head br
      rw [machineBytes,if_pos br]
      exact ⟨u,v,path,hu,mem,su⟩
    · obtain ⟨fit',pos'⟩ := smaller fit br
      obtain ⟨u,path,hu,mem,su⟩ := runmore0 e ht st head br
      rw [machineBytes,if_neg br,List.length_cons] at dst ⊢
      obtain ⟨z,w,steps,hz,final,sz⟩ := ih (v >>> 7) (d+1) fit' pos' hu su (dst.rest (Nat.le_refl _))
      have positive := digits n (v >>> 7) fit' pos'
      have next (l : Nat) (p : 0 < l) : l+1-1 = (l-1)+1 := by omega
      rw [next _ positive,varTrace,add_succ,emit]
      rw [mem] at final
      exact ⟨z,w,path.append steps,hz,final,sz⟩

theorem encode1 (e : CallBoundary b s q) (fuel : Nat) (v a d : Word)
    (fit : v.toNat < 128^fuel) (pos : 0 < fuel)
    (ht : Held s t q (b+72) a d v) (st : Stable (owned s q) s.mem t.mem)
    (dst : Span (Writable s q) d (machineBytes fuel v).length) :
    ∃ u w, Segment b t (varTrace (more1 b) (last1 b) d ((machineBytes fuel v).length-1)) u ∧
      Held s u q (b+108) a (address d (machineBytes fuel v).length) w ∧
      u.mem = emit Memory.write8 d t.mem (machineBytes fuel v) ∧
      Stable (owned s q) s.mem u.mem := by
  induction fuel generalizing t v d with
  | zero => omega
  | succ n ih =>
    have head := dst.first (digits _ _ fit pos)
    by_cases br : v.toNat < 128
    · obtain ⟨u,path,hu,mem,su⟩ := runlast1 e ht st head br
      rw [machineBytes,if_pos br]
      exact ⟨u,v,path,hu,mem,su⟩
    · obtain ⟨fit',pos'⟩ := smaller fit br
      obtain ⟨u,path,hu,mem,su⟩ := runmore1 e ht st head br
      rw [machineBytes,if_neg br,List.length_cons] at dst ⊢
      obtain ⟨z,w,steps,hz,final,sz⟩ := ih (v >>> 7) (d+1) fit' pos' hu su (dst.rest (Nat.le_refl _))
      have positive := digits n (v >>> 7) fit' pos'
      have next (l : Nat) (p : 0 < l) : l+1-1 = (l-1)+1 := by omega
      rw [next _ positive,varTrace,add_succ,emit]
      rw [mem] at final
      exact ⟨z,w,path.append steps,hz,final,sz⟩

theorem copyBytes (e : CallBoundary b s q) (xs : List Byte) (a d : Word)
    (fit : xs.length < 2^64)
    (ht : Held s t q (b+112) a d (word xs.length)) (st : Stable (owned s q) s.mem t.mem)
    (src : Span (Readable s q) a xs.length) (bytes : Contents s.mem.read8 a xs)
    (dst : Span (Writable s q) d xs.length) :
    ∃ u, Segment b t (payloadTrace (copyStep b) a d xs.length) u ∧
      Held s u q (b+112) (address a xs.length) (address d xs.length) 0 ∧
      u.mem = emit Memory.write8 d t.mem xs ∧ Stable (owned s q) s.mem u.mem := by
  induction xs generalizing t a d with
  | nil =>
    simp only [List.length_nil,payloadTrace,emit,address,word,BitVec.add_zero] at ht ⊢
    exact ⟨t,.stop _,ht,rfl,st⟩
  | cons x xs ih =>
    rw [List.length_cons] at ht fit src dst ⊢
    obtain ⟨val,rest⟩ := bytes.split
    obtain ⟨u,path,hu,mem,su⟩ := runcopyStep e ht st (dst.first (by omega))
      (countNZ fit) (src.first (by omega)) val
    rw [countDec] at hu
    obtain ⟨z,steps,hz,final,sz⟩ := ih (a+1) (d+1) (by omega) hu su (src.rest (Nat.le_refl _))
      rest (dst.rest (Nat.le_refl _))
    rw [payloadTrace,add_succ,add_succ,emit]
    rw [mem] at final
    exact ⟨z,path.append steps,hz,final,sz⟩

end Libp2p.PBBytes.ARM64
