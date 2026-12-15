import Proofs.IdxFindRISCV64Iteration
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.IdxFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)



theorem bytes {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i j : Nat} {xs ys : Bytes} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 19) (inv : Probed s t state query out q i)
    (pos : t.regs.get? .x6 = some (BitVec.ofNat 64 j))
    (inside : i < q.entries.length) (small : q.count ≤ 32)
    (len : j + xs.length = q.count) (same : xs.length = ys.length)
    (left : Stored (p.view s).byteAt (proposal query q + BitVec.ofNat 64 j) xs)
    (right : Stored (p.view s).byteAt (record state q i + 8#64 + BitVec.ofNat 64 j) ys) :
    ∃ u, Prefix p base stop state query out q t
      (byteTrace base (proposal query q + BitVec.ofNat 64 j)
        (record state q i + 8#64 + BitVec.ofNat 64 j) xs ys) u ∧
      Live p s base u (if xs = ys then 32 else 27) ∧ Probed s u state query out q i := by
  induction xs generalizing ys t j with
  | nil =>
    cases ys with
    | cons => simp at same
    | nil =>
      have h19 := test19 b live pos inv.count
      have eq : j = q.count := by simpa using len
      rw [if_pos (congrArg (BitVec.ofNat 64) eq)] at h19
      rw [if_pos rfl]
      refine ⟨_,h19,live.jumped,⟨⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
      all_goals simp (disch := decide) only [jumpAdvanced,finishAt,prepared,read_put_other,
        inv.outAt,inv.idx,inv.slot,inv.stride,inv.table,inv.cursor,inv.limit,inv.count,inv.data,inv.index]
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
        have saved : Probed s m19 state query out q i := by
          refine ⟨⟨cur.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
          all_goals simp (disch := decide) only [m19,m26,jumpAdvanced,writeAdvanced,finishAt,prepared,
            read_put_other,cur.outAt,cur.idx,cur.slot,cur.stride,cur.table,cur.cursor,cur.limit,cur.count,cur.data,cur.index]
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

theorem traverse {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {rows : List Entry} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 9) (inv : Saved s t state query out q i)
    (sub : ∀ e ∈ rows, e ∈ q.entries) (remain : i + rows.length = q.entries.length)
    (drop : q.entries.drop i = rows)
    (data : TableAt (fun a => mappedBytes (p.view s) a 8) (fun a => mappedBytes (p.view s) a 4)
      (p.view s).byteAt state q i rows) :
    ∃ u, Prefix p base stop state query out q t
      (loopTrace base state query q i rows) u ∧ Live p s base u 32 ∧ Found s u out (lookup q rows) := by
  induction rows generalizing i t with
  | nil =>
    have last : i = q.entries.length := by simpa using remain
    subst i
    obtain ⟨m12,pre,l12,a,word⟩ := readSlot b live inv
    change mappedBytes (p.view s) (cell state q q.entries.length) 4 = 0 at data
    rw [data] at word
    have h12 := test12 b l12 word
    rw [if_pos (by rfl)] at h12
    let m31 := jumpAdvanced base 12 m12 (sitePC base 31)
    have l31 : Live p s base m31 31 := l12.jumped
    have h31 := constant_prefix b l31.stable l31.image 31 l31.pc (.Regidx 17) .x17
      (by decide) rfl (-1) rfl put17
    rw [observe_quiet _ _ _ (by decide)] at h31
    refine ⟨_,pre.append (h12.append h31),l31.written .x17 _ rfl rfl,a.mem,?_,?_⟩
    · simp (disch := decide) only [m31,writeAdvanced,jumpAdvanced,finishAt,prepared,read_put_other,a.outAt]
    · exact read_written_same _ _ _ _ _ (by decide)
  | cons e es ih =>
    have member := sub e List.mem_cons_self
    have bound : i < q.entries.length := by simp only [List.length_cons] at remain; omega
    obtain ⟨used,read,body,rest⟩ := data
    have atRow := row_at drop
    have laterRows : q.entries.drop (i+1) = es := by rw [←List.drop_drop,drop]; rfl
    obtain ⟨m18,pre,l18,cur⟩ := testEntry b live inv bound member atRow used read
    have later {u : Machine} (loc : Live p s base u 27) (a : Saved s u state query out q i) :
        ∃ z, Prefix p base stop state query out q u
          ([event base 27,event base 28,event base 29,event base 30] ++
            loopTrace base state query q (i+1) es) z ∧
          Live p s base z 32 ∧ Found s z out (lookup q es) := by
      obtain ⟨v,run,ready,saved⟩ := advance b loc a
      obtain ⟨z,tail,done,found⟩ := ih ready saved (fun f h => sub f (.tail _ h))
        (by simp only [List.length_cons] at remain; omega) laterRows rest
      exact ⟨z,run.append tail,done,found⟩
    by_cases len : e.length = q.count
    · rw [if_pos len] at l18
      have h18 := constant_prefix b l18.stable l18.image 18 l18.pc (.Regidx 6) .x6
        (by decide) rfl 0 rfl put6
      rw [observe_quiet _ _ _ (by decide)] at h18
      let m19 := writeAdvanced base 18 m18 .x6 0#64
      have l19 : Live p s base m19 19 := l18.written .x6 _ rfl rfl
      have zero : m19.regs.get? .x6 = some (BitVec.ofNat 64 0) := read_written_same _ _ _ _ _ (by decide)
      have saved : Probed s m19 state query out q i := by
        refine ⟨⟨cur.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
        all_goals simp (disch := decide) only [m19,writeAdvanced,finishAt,prepared,read_put_other,
          cur.outAt,cur.idx,cur.slot,cur.stride,cur.table,cur.cursor,cur.limit,cur.count,cur.data,cur.index]
      obtain ⟨u,check,atEnd,post⟩ := bytes (xs := name q) (ys := e.name) b l19 saved zero bound
        (by have := length_bound b.valid member; omega) (by simp) (by simp [len])
        (by simpa using b.data.2.2.2.2.2.2.1) (by simpa using body)
      simp only [BitVec.add_zero] at check
      by_cases eq : e.name = name q
      · rw [if_pos eq.symm] at atEnd
        rw [lookup,if_pos eq]
        refine ⟨u,?_,atEnd,post.mem,post.outAt,by rw [←atRow]; exact post.index⟩
        simpa only [loopTrace,List.map_cons,scan,eq,if_true,byteTrace,testTrace,List.append_nil,
          List.cons_append,List.nil_append] using pre.append (h18.append check)
      · rw [if_neg (Ne.symm eq)] at atEnd
        obtain ⟨z,tail,done,found⟩ := later atEnd post.toSaved
        rw [lookup,if_neg eq]
        refine ⟨z,?_,done,found⟩
        simpa only [loopTrace,List.map_cons,scan,entry_length,name_length,len,eq,if_true,if_false,
          byteTrace,testTrace,List.append_assoc,List.cons_append,List.nil_append] using
          pre.append (h18.append (check.append tail))
    · rw [if_neg len] at l18
      have neq : e.name ≠ name q := fun h => len (by simpa using congrArg List.length h)
      obtain ⟨z,tail,done,found⟩ := later l18 cur.toSaved
      rw [lookup,if_neg neq]
      refine ⟨z,?_,done,found⟩
      simpa only [loopTrace,List.map_cons,scan,entry_length,name_length,len,neq,if_false,testTrace,
        List.append_nil,List.cons_append,List.nil_append] using pre.append tail

end Libp2p.IdxFind.RISCV64
