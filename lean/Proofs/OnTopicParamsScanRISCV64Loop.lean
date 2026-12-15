import Proofs.OnTopicParamsScanRISCV64Iteration
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.OnTopicParamsSearch.RISCV64
open Libp2p.TopicGet.Scan.RISCV64
open Libp2p.TopicFind
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)



theorem bytes {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i j : Nat} {xs ys : Bytes} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 14) (inv : Saved s t state query out q i)
    (pos : t.regs.get? .x6 = some (BitVec.ofNat 64 j))
    (inside : i < q.entries.length) (small : q.count ≤ 264)
    (len : j + xs.length = q.count) (same : xs.length = ys.length)
    (left : Stored (p.view s).byteAt (proposal query q + BitVec.ofNat 64 j) xs)
    (right : Stored (p.view s).byteAt (record state q i + 24#64 + BitVec.ofNat 64 j) ys) :
    ∃ u, Prefix p base stop state query out q t
      (byteTrace base (proposal query q + BitVec.ofNat 64 j)
        (record state q i + 24#64 + BitVec.ofNat 64 j) xs ys) u ∧
      Live p s base u (if xs = ys then 26 else 22) ∧ Saved s u state query out q i := by
  induction xs generalizing ys t j with
  | nil =>
    cases ys with
    | cons => simp at same
    | nil =>
      have h14 := test14 b live pos inv.count
      have eq : j = q.count := by simpa using len
      rw [if_pos (congrArg (BitVec.ofNat 64) eq)] at h14
      rw [if_pos rfl]
      refine ⟨_,h14,live.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_⟩⟩
      all_goals simp (disch := decide) only [jumpAdvanced,finishAt,prepared,read_put_other,
        inv.outAt,inv.cursor,inv.limit,inv.count,inv.data,inv.index]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.length_cons] at same len
      obtain ⟨l,ls⟩ := left
      obtain ⟨r,rs⟩ := right
      obtain ⟨m20,pre,l20,cur,idx⟩ := readPair b live inv pos inside (by omega) (by omega) l r
      by_cases eq : x = y
      · rw [if_pos eq] at l20
        have h20 := op20 b l20 idx
        let m21 := writeAdvanced base 20 m20 .x6 (BitVec.ofNat 64 j + 1#64)
        have l21 : Live p s base m21 21 := l20.written .x6 _ rfl rfl
        have h21 := back21 b l21
        let m14 := jumpAdvanced base 21 m21 (sitePC base 14)
        have saved : Saved s m14 state query out q i := by
          refine ⟨cur.mem,?_,?_,?_,?_,?_,?_⟩
          all_goals simp (disch := decide) only [m14,m21,jumpAdvanced,writeAdvanced,finishAt,prepared,
            read_put_other,cur.outAt,cur.cursor,cur.limit,cur.count,cur.data,cur.index]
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

theorem traverse {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {rows : List Entry} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 7) (inv : Saved s t state query out q i)
    (sub : ∀ e ∈ rows, e ∈ q.entries) (remain : i + rows.length = q.entries.length)
    (data : TableAt (fun a => mappedBytes (p.view s) a 8) (p.view s).byteAt (record state q i) rows) :
    ∃ u, Prefix p base stop state query out q t
      (loopTrace base (proposal query q) (record state q i) (name q) rows) u ∧
      Live p s base u 26 ∧ Found s u state query out q (lookup q i rows) := by
  induction rows generalizing i t with
  | nil =>
    have h7 := test7 b live inv.index inv.limit
    rw [if_pos (congrArg (BitVec.ofNat 64) (show i = q.entries.length by simpa using remain))] at h7
    let m25 := jumpAdvanced base 7 t (sitePC base 25)
    have l25 : Live p s base m25 25 := live.jumped
    have h25 := constant_prefix b l25.stable l25.image 25 l25.pc (.Regidx 17) .x17
      (by decide) rfl (-1) rfl put17
    rw [observe_quiet _ _ _ (by decide)] at h25
    refine ⟨_,h7.append h25,l25.written .x17 _ rfl rfl,inv.mem,?_,?_,?_,?_⟩
    · simp (disch := decide) only [m25,writeAdvanced,jumpAdvanced,finishAt,prepared,read_put_other,inv.outAt]
    · exact read_written_same _ _ _ _ _ (by decide)
    · intro _
      have hi : i = q.entries.length := by simpa using remain
      subst i
      simp (disch := decide) only [m25,writeAdvanced,jumpAdvanced,finishAt,prepared,read_put_other,inv.cursor,inv.limit,inv.data,true_and]
    · simp [lookup]
  | cons e es ih =>
    have member := sub e List.mem_cons_self
    have bound : i < q.entries.length := by simp only [List.length_cons] at remain; omega
    obtain ⟨read,used,body,rest⟩ := data
    obtain ⟨m13,pre,l13,cur⟩ := testEntry b live inv bound member read used
    have later {u : Machine} (loc : Live p s base u 22) (a : Saved s u state query out q i) :
        ∃ z, Prefix p base stop state query out q u
          ([event base 22,event base 23,event base 24] ++ loopTrace base (proposal query q)
           (record state q i + 456) (name q) es) z ∧
          Live p s base z 26 ∧ Found s z state query out q (lookup q (i+1) es) := by
      obtain ⟨v,run,ready,saved⟩ := advance b loc a
      obtain ⟨z,tail,done,found⟩ := ih ready saved (fun f h => sub f (.tail _ h))
        (by simp only [List.length_cons] at remain; omega) (by rw [record_next]; exact rest)
      rw [record_next] at tail
      exact ⟨z,run.append tail,done,found⟩
    by_cases len : e.length = q.count
    · rw [if_pos len] at l13
      have h13 := constant_prefix b l13.stable l13.image 13 l13.pc (.Regidx 6) .x6
        (by decide) rfl 0 rfl put6
      rw [observe_quiet _ _ _ (by decide)] at h13
      let m14 := writeAdvanced base 13 m13 .x6 0#64
      have l14 : Live p s base m14 14 := l13.written .x6 _ rfl rfl
      have zero : m14.regs.get? .x6 = some (BitVec.ofNat 64 0) := read_written_same _ _ _ _ _ (by decide)
      have saved : Saved s m14 state query out q i := by
        refine ⟨cur.mem,?_,?_,?_,?_,?_,?_⟩
        all_goals simp (disch := decide) only [m14,writeAdvanced,finishAt,prepared,read_put_other,
          cur.outAt,cur.cursor,cur.limit,cur.count,cur.data,cur.index]
      obtain ⟨u,check,atEnd,post⟩ := bytes (xs := name q) (ys := e.name) b l14 saved zero bound
        (by have := length_bound b.valid member; omega) (by simp) (by simp [len])
        (by simpa using b.data.2.2.2.1) (by simpa using body)
      simp only [BitVec.add_zero] at check
      by_cases eq : e.name = name q
      · rw [if_pos eq.symm] at atEnd
        rw [lookup,if_pos eq]
        have notMiss : BitVec.ofNat 64 i ≠ sentinel := by
          intro h
          have small := b.valid.limit
          have z := congrArg BitVec.toNat h
          simp [sentinel,Nat.mod_eq_of_lt (show i < 2^64 by omega)] at z
          omega
        refine ⟨u,?_,atEnd,post.mem,post.outAt,post.index,(fun h => False.elim (notMiss h)),?_⟩
        rotate_left
        ·
          intro _
          have small := b.valid.limit
          rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
          exact ⟨bound,post.cursor,post.data⟩
        simpa only [loopTrace,List.map_cons,scan,eq,if_true,byteTrace,testTrace,List.append_nil,
          List.cons_append,List.nil_append] using pre.append (h13.append check)
      · rw [if_neg (Ne.symm eq)] at atEnd
        obtain ⟨z,tail,done,found⟩ := later atEnd post
        rw [lookup,if_neg eq]
        refine ⟨z,?_,done,found⟩
        simpa only [loopTrace,List.map_cons,scan,entry_length,name_length,len,eq,if_true,if_false,
          byteTrace,testTrace,List.append_assoc,List.cons_append,List.nil_append] using
          pre.append (h13.append (check.append tail))
    · rw [if_neg len] at l13
      have neq : e.name ≠ name q := fun h => len (by simpa using congrArg List.length h)
      obtain ⟨z,tail,done,found⟩ := later l13 cur
      rw [lookup,if_neg neq]
      refine ⟨z,?_,done,found⟩
      simpa only [loopTrace,List.map_cons,scan,entry_length,name_length,len,neq,if_false,testTrace,
        List.append_nil,List.cons_append,List.nil_append] using pre.append tail

end Libp2p.OnTopicParamsSearch.RISCV64
