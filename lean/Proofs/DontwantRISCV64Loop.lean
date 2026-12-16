import Proofs.DontwantRISCV64Bytes
import Proofs.DontwantRISCV64Iteration
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.Dontwant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)

theorem traverse {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {rows : List Entry} {i : Nat} (b : Boundary p s base state query out stop q)
    (loc : Live p s base t 12) (inv : Saved s t state query out q i)
    (sub : ∀ e ∈ rows, e ∈ q.entries) (remain : i + rows.length = q.entries.length)
    (data : TableAt (fun a => mappedBytes (p.view s) a 8) (p.view s).byteAt state q i rows) :
    ∃ u, Prefix p base stop state query out q t (loopTrace base state query q i rows) u ∧
      Live p s base u 33 ∧ Found s u out (lookup q rows) := by
  induction rows generalizing t i with
  | nil => exact empty b loc inv (by simpa using remain)
  | cons e es ih =>
    obtain ⟨read,stamp,body,rest⟩ := data
    have member := sub e List.mem_cons_self
    have bound : i < q.entries.length := by simp only [List.length_cons] at remain; omega
    have later {v : Machine} (l : Live p s base v 27) (saved : Saved s v state query out q i) :
        ∃ u, Prefix p base stop state query out q v
          ([event base 27,event base 28,event base 29] ++ loopTrace base state query q (i+1) es) u ∧
          Live p s base u 33 ∧ Found s u out (lookup q es) := by
      obtain ⟨_,next,go,keep⟩ := advance b l saved bound
      obtain ⟨u,run,done,result⟩ := ih go keep (fun f h => sub f (.tail _ h))
        (by simp only [List.length_cons] at remain; omega) rest
      exact ⟨u,next.append run,done,result⟩
    obtain ⟨_,test,here,cur⟩ := readLength b loc inv bound _ read
    have eqLen := eq_word (i:=e.length) (j:=q.count)
      (by have := length_bound b.valid member; omega) (by have := count_bound b.valid; omega)
    simp only [eqLen] at here
    by_cases len : e.length = q.count
    · rw [if_pos len] at here
      obtain ⟨_,check,step,keep⟩ := age b here cur bound e stamp
      by_cases young : live q e
      · rw [if_pos young] at step
        obtain ⟨_,start,l19,vals,pos⟩ := beginBytes b step keep
        have message := b.data.2.2.2.2.2.2.1
        obtain ⟨_,compare,pc,stay⟩ := bytes (xs:=name q) (ys:=e.name) (j:=0)
          b l19 vals pos bound (count_bound b.valid) (by simp) (by simp [len])
          (by simpa [proposal] using message) (by simpa using body)
        simp only [BitVec.add_zero] at compare
        by_cases eq : e.name = name q
        · rw [if_pos eq.symm] at pc
          obtain ⟨u,last,done,result⟩ := success b pc stay
          refine ⟨u,?_,done,by simpa only [lookup,matchesID,young,eq,true_and,if_true] using result⟩
          simpa only [loopTrace,scan,len,young,eq,matchesID,true_and,if_true,byteTrace,proposal,
            List.append_assoc,List.nil_append,List.cons_append] using
            test.append (check.append (start.append (compare.append last)))
        · rw [if_neg (Ne.symm eq)] at pc
          obtain ⟨u,last,done,result⟩ := later pc stay
          refine ⟨u,?_,done,by simpa only [lookup,matchesID,young,eq,true_and,if_false] using result⟩
          simpa only [loopTrace,scan,len,young,eq,matchesID,true_and,if_true,if_false,byteTrace,proposal,
            List.append_assoc,List.nil_append,List.cons_append] using
            test.append (check.append (start.append (compare.append last)))
      · rw [if_neg young] at step
        obtain ⟨u,last,done,result⟩ := later step keep
        refine ⟨u,?_,done,by simpa only [lookup,matchesID,young,false_and,if_false] using result⟩
        simpa only [loopTrace,scan,len,young,matchesID,false_and,if_true,if_false,
          List.append_nil,List.append_assoc,List.nil_append,List.cons_append] using test.append (check.append last)
    · rw [if_neg len] at here
      have diff : e.name ≠ name q := fun h => len (by simpa using congrArg List.length h)
      obtain ⟨u,last,done,result⟩ := later here cur
      refine ⟨u,?_,done,by simpa only [lookup,matchesID,diff,and_false,if_false] using result⟩
      simpa only [loopTrace,scan,len,diff,matchesID,and_false,if_false,
        List.append_nil,List.append_assoc,List.nil_append,List.cons_append] using test.append last

end Libp2p.Dontwant.RISCV64
