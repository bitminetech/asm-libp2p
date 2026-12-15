import Proofs.StreamIsProposalRISCV64Iteration
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.StreamIsProposal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)



theorem bytes {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {j : Nat} {xs ys : Bytes} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 11) (inv : Saved s t state query out q)
    (pos : t.regs.get? .x6 = some (BitVec.ofNat 64 j))
    (small : q.count = q.entry.length)
    (len : j + xs.length = q.count) (same : xs.length = ys.length)
    (left : Stored (p.view s).byteAt (proposal query q + BitVec.ofNat 64 j) xs)
    (right : Stored (p.view s).byteAt (state + 8#64 + BitVec.ofNat 64 j) ys) :
    ∃ u, Prefix p base stop state query out q t
      (byteTrace base (proposal query q + BitVec.ofNat 64 j)
        (state + 8#64 + BitVec.ofNat 64 j) xs ys) u ∧
      Live p s base u (if xs = ys then 20 else 19) ∧ Saved s u state query out q := by
  induction xs generalizing ys t j with
  | nil =>
    cases ys with
    | cons => simp at same
    | nil =>
      have h14 := test11 b live pos inv.count
      have eq : j = q.count := by simpa using len
      rw [if_pos (congrArg (BitVec.ofNat 64) eq)] at h14
      rw [if_pos rfl]
      refine ⟨_,h14,live.jumped,⟨inv.mem,?_,?_,?_,?_,?_⟩⟩
      all_goals simp (disch := decide) only [jumpAdvanced,finishAt,prepared,read_put_other,
        inv.outAt,inv.cursor,inv.count,inv.data,inv.flag]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.length_cons] at same len
      obtain ⟨l,ls⟩ := left
      obtain ⟨r,rs⟩ := right
      obtain ⟨m20,pre,l20,cur,idx⟩ := readPair b live inv pos (by omega) (by omega) l r
      by_cases eq : x = y
      · rw [if_pos eq] at l20
        have h20 := op17 b l20 idx
        let m21 := writeAdvanced base 17 m20 .x6 (BitVec.ofNat 64 j + 1#64)
        have l21 : Live p s base m21 18 := l20.written .x6 _ rfl rfl
        have h21 := back18 b l21
        let m14 := jumpAdvanced base 18 m21 (sitePC base 11)
        have saved : Saved s m14 state query out q := by
          refine ⟨cur.mem,?_,?_,?_,?_,?_⟩
          all_goals simp (disch := decide) only [m14,m21,jumpAdvanced,writeAdvanced,finishAt,prepared,
            read_put_other,cur.outAt,cur.cursor,cur.count,cur.data,cur.flag]
        have step : m14.regs.get? .x6 = some (BitVec.ofNat 64 (j+1)) := by
          simp (disch := decide) only [m14,m21,jumpAdvanced,writeAdvanced,finishAt,prepared,
            read_put,read_put_other,BitVec.ofNat_add]
        have succ (a : Address) : a + BitVec.ofNat 64 (j+1) = a + BitVec.ofNat 64 j + 1 := by
          rw [BitVec.ofNat_add,BitVec.add_assoc]
          rfl
        obtain ⟨u,more,done,save⟩ := ih l21.jumped saved step (by omega) (by omega : xs.length = ys.length)
          (by rw [succ]; exact ls) (by rw [succ]; exact rs)
        rw [succ,succ] at more
        simp only [List.cons.injEq,eq,true_and]
        refine ⟨u,?_,done,save⟩
        simpa only [byteTrace,comparePath,eq,if_true,pairTrace,List.cons_append,List.nil_append] using
          pre.append (h20.append (h21.append more))
      · rw [if_neg eq] at l20
        simp only [List.cons.injEq,eq,false_and,if_false]
        exact ⟨m20,by simpa only [byteTrace,comparePath,eq,if_false,List.append_nil,pairTrace,
          List.cons_append,List.nil_append] using pre,l20,cur⟩

end Libp2p.StreamIsProposal.RISCV64
