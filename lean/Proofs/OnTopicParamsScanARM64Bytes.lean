import Proofs.OnTopicParamsScanARM64Loop

namespace Libp2p.OnTopicParamsSearch.ARM64
open Libp2p.TopicGet.Scan.ARM64 hiding Word
open Arm64
open Libp2p.TopicFind
open Libp2p.TopicFind.ARM64 (stepEffect load write)
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

theorem byte_sites_at (l r : Word) (xs ys : Bytes) :
    comparePath [16, 17] (fun _ _ => [18, 19, 20, 21, 22, 23]) [24, 25] l r xs ys = byteSites xs ys := by
  unfold byteSites
  suffices ∀ u v, comparePath [16, 17] (fun _ _ => [18, 19, 20, 21, 22, 23]) [24, 25] l r xs ys =
      comparePath [16, 17] (fun _ _ => [18, 19, 20, 21, 22, 23]) [24, 25] u v xs ys from this 0 0
  induction xs generalizing l r ys with
  | nil => intros; rfl
  | cons x xs ih =>
    intro u v
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [comparePath]
      rw [ih (l+1) (r+1) ys (u+1) (v+1)]

theorem bytes {b : Word} {s t : State} {q : Request} {i j : Nat} {xs ys : Bytes}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t i j)
    (inside : i < q.entries.length) (small : q.count ≤ 264)
    (len : j + xs.length = q.count) (same : xs.length = ys.length)
    (left : Stored s.mem.read8 ((proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j) xs)
    (right : Stored s.mem.read8 ((record (s.readReg64 .x0) q i) + 24#64 + BitVec.ofNat 64 j) ys) :
    Located b t (byteSites xs ys) ∧
    (if xs = ys then Found b s q (BitVec.ofNat 64 i) (roll t (byteSites xs ys))
     else Advance b s q (roll t (byteSites xs ys)) i) ∧
    observePath t (byteSites xs ys) = byteTrace b ((proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j)
      ((record (s.readReg64 .x0) q i) + 24#64 + BitVec.ofNat 64 j) xs ys := by
  induction xs generalizing ys j t with
  | nil =>
    cases ys with
    | cons => simp at same
    | nil =>
      simp only [if_true]
      exact allEqual entry inv inside (by simpa using len)
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.length_cons] at same len
      obtain ⟨l,ls⟩ := left
      obtain ⟨r,rs⟩ := right
      by_cases eq : x = y
      · subst eq
        obtain ⟨first,cont,seen⟩ := equalByte entry inv inside (by omega) (by omega) l r rfl
        have succ (p : Word) : p + BitVec.ofNat 64 (j+1) = p + BitVec.ofNat 64 j + 1#64 := by
          rw [BitVec.ofNat_add, BitVec.add_assoc]
        obtain ⟨rest,post,obs⟩ := ih cont (by omega) (by omega : xs.length = ys.length)
          (by rw [succ]; exact ls) (by rw [succ]; exact rs)
        have sites : byteSites (x::xs) (x::ys) = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25] ++ byteSites xs ys := by
          unfold byteSites
          rw [comparePath,if_pos rfl,byte_sites_at]
          rfl
        rw [sites, roll_append, observe_append, seen, obs]
        refine ⟨first.append rest, ?_, ?_⟩
        · simpa only [List.cons.injEq,and_self,true_and] using post
        · simp only [byteTrace, comparePath, if_true, succ, List.cons_append, List.nil_append]
          rfl
      · simpa only [byteSites,byteTrace,comparePath,List.cons.injEq,eq,false_and,if_false,
          List.append_nil,List.cons_append,List.nil_append] using
          differentByte entry inv inside (by omega) (by omega) l r eq

end Libp2p.OnTopicParamsSearch.ARM64
