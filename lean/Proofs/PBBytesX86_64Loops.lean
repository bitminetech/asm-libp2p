import Proofs.PBBytesX86_64More
import Proofs.PBBytesX86_64Last
import Proofs.PBBytesX86_64Copy
namespace Libp2p.PBBytes.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 45000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

open VarintPut (machineBytes)

theorem encode0 (e : Boundary r b s q) (fuel : Nat) (v a d : Word)
    (fit : v.toNat < 128^fuel) (pos : 0 < fuel)
    (ht : Held s t q (b+22) a d v) (st : Stable (owned s q) s.mem t.mem)
    (dst : Span (Writable r s q) d (machineBytes fuel v).length) :
    ∃ u w, Segment r b t (varTrace (more0 b) (last0 b) d ((machineBytes fuel v).length-1)) u ∧
      Held s u q (b+58) a (address d (machineBytes fuel v).length) w ∧
      u.mem = emit Mem.write d t.mem (machineBytes fuel v) ∧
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

theorem encode1 (e : Boundary r b s q) (fuel : Nat) (v a d : Word)
    (fit : v.toNat < 128^fuel) (pos : 0 < fuel)
    (ht : Held s t q (b+62) a d v) (st : Stable (owned s q) s.mem t.mem)
    (dst : Span (Writable r s q) d (machineBytes fuel v).length) :
    ∃ u w, Segment r b t (varTrace (more1 b) (last1 b) d ((machineBytes fuel v).length-1)) u ∧
      Held s u q (b+98) a (address d (machineBytes fuel v).length) w ∧
      u.mem = emit Mem.write d t.mem (machineBytes fuel v) ∧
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

theorem copyBytes (e : Boundary r b s q) (xs : List Byte) (a d : Word)
    (fit : xs.length < 2^64)
    (ht : Held s t q (b+102) a d (word xs.length)) (st : Stable (owned s q) s.mem t.mem)
    (src : Span (Readable r s q) a xs.length) (bytes : Contents s.mem.read a xs)
    (dst : Span (Writable r s q) d xs.length) :
    ∃ u, Segment r b t (payloadTrace (copyStep b) a d xs.length) u ∧
      Held s u q (b+102) (address a xs.length) (address d xs.length) 0 ∧
      u.mem = emit Mem.write d t.mem xs ∧ Stable (owned s q) s.mem u.mem := by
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

end Libp2p.PBBytes.X86_64
