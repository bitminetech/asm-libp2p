import Proofs.DontwantRISCV64Pair
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.Dontwant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)

theorem bytes {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i j : Nat} {xs ys : Bytes} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 19) (inv : Saved s t state query out q i)
    (pos : t.regs.get? .x6 = some (BitVec.ofNat 64 j))
    (inside : i < q.entries.length) (small : q.count ≤ 32)
    (len : j + xs.length = q.count) (same : xs.length = ys.length)
    (left : Stored (p.view s).byteAt (proposal query q + BitVec.ofNat 64 j) xs)
    (right : Stored (p.view s).byteAt (record state q i + 16#64 + BitVec.ofNat 64 j) ys) :
    ∃ u, Prefix p base stop state query out q t
      (byteTrace base (proposal query q + BitVec.ofNat 64 j)
        (record state q i + 16#64 + BitVec.ofNat 64 j) xs ys) u ∧
      Live p s base u (if xs = ys then 32 else 27) ∧ Saved s u state query out q i := by
  induction xs generalizing ys t j with
  | nil =>
    cases ys with
    | cons => simp at same
    | nil =>
      have h19 := test19 b live pos inv.count
      have eq : j = q.count := by simpa using len
      rw [if_pos (congrArg (BitVec.ofNat 64) eq)] at h19
      rw [if_pos rfl]
      refine ⟨_,h19,live.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
      all_goals simp (disch := decide) only [jumpAdvanced,finishAt,prepared,read_put_other,
        inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.length_cons] at same len
      obtain ⟨l,ls⟩ := left
      obtain ⟨r,rs⟩ := right
      obtain ⟨m25,pre,l25,cur,idx⟩ := readPair b live inv pos inside (by omega) (by omega) l r
      by_cases eq : x = y
      · rw [if_pos eq] at l25
        have h25 := op25 b l25 idx
        let m26 := writeAdvanced base 25 m25 .x6 (BitVec.ofNat 64 j + 1#64)
        have l26 : Live p s base m26 26 := l25.written .x6 _ rfl rfl
        have h26 := back26 b l26
        let m19 := jumpAdvanced base 26 m26 (sitePC base 19)
        have saved : Saved s m19 state query out q i := by
          refine ⟨cur.mem,?_,?_,?_,?_,?_,?_,?_⟩
          all_goals simp (disch := decide) only [m19,m26,jumpAdvanced,writeAdvanced,finishAt,prepared,
            read_put_other,cur.outAt,cur.slot,cur.ttl,cur.now,cur.count,cur.data,cur.cursor]
        have step : m19.regs.get? .x6 = some (BitVec.ofNat 64 (j+1)) := by
          simp (disch := decide) only [m19,m26,jumpAdvanced,writeAdvanced,finishAt,prepared,
            read_put,read_put_other,BitVec.ofNat_add]
        have succ (a : Address) : a + BitVec.ofNat 64 (j+1) = a + BitVec.ofNat 64 j + 1 := by
          rw [BitVec.ofNat_add,BitVec.add_assoc]
          rfl
        obtain ⟨u,more,done,save⟩ := ih l26.jumped saved step (by omega) (by omega : xs.length = ys.length)
          (by rw [succ]; exact ls) (by rw [succ]; exact rs)
        rw [succ,succ] at more
        simp only [List.cons.injEq,eq,true_and]
        refine ⟨u,?_,done,save⟩
        simpa only [byteTrace,comparePath,eq,if_true,pairTrace,List.cons_append,List.nil_append] using
          pre.append (h25.append (h26.append more))
      · rw [if_neg eq] at l25
        simp only [List.cons.injEq,eq,false_and,if_false]
        exact ⟨m25,by simpa only [byteTrace,comparePath,eq,if_false,List.append_nil,pairTrace,
          List.cons_append,List.nil_append] using pre,l25,cur⟩

end Libp2p.Dontwant.RISCV64
