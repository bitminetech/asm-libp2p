import Proofs.ShellBindX86_64MacOSEffect
import Models.ShellBindX86_64MacOSContract

namespace Libp2p.ShellBind.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 103) → Cpu
  | [] => s
  | i::rest => roll (effect s i.val) rest

def trace (s : Cpu) : List (Fin 103) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect s i.val) rest

def Located (b : Val) (s : Cpu) : List (Fin 103) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 31 → canonical (s.rip+5+18446744073709549151) = true) ∧
      (i.val = 44 → canonical (s.rip+5+266) = true) ∧
      (i.val = 51 → canonical (s.rip+5+222) = true) ∧
      (i.val = 58 → canonical (s.rip+5+178) = true) ∧
      (i.val = 62 → canonical (s.rip+5+18446744073709549103) = true) ∧
      (i.val = 66 → canonical (s.rip+5+141) = true) ∧
      (i.val = 73 → canonical (s.rip+5+109) = true) ∧
      (i.val = 79 → canonical (s.rip+5+18446744073709549130) = true) ∧
      (i.val = 89 → canonical (s.rip+5+50) = true) ∧
      (i.val = 92 → canonical (s.rip+5+44) = true) ∧
      (i.val = 102 → canonical (ret s) = true) ∧ Located b (effect s i.val) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 103)} {r : Rights}
    (h : Located b s xs) (code : CodeRights r b) (ok : ∀ o ∈ trace s xs, permits r o) :
    Segment r b s (trace s xs) (roll s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,c31,c44,c51,c58,c62,c66,c73,c79,c89,c92,ret,tail⟩ := h
    have bound : i.val < offsets.length := i.isLt
    refine .next i pc live (fetch_site _ _ _ bound image (by simpa [getElem!_pos, bound] using pc))
      (ok _ (List.mem_cons_self)) (by rw [pc]; exact code i) ?_
    rw [retire i s live c31 c44 c51 c58 c62 c66 c73 c79 c89 c92 ret]
    exact ih tail (fun _ h => ok _ (List.mem_cons_of_mem _ h))

@[simp] theorem fin0 : (0 : Fin 103).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 103).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 103).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 103).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 103).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 103).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 103).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 103).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 103).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 103).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 103).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 103).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 103).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 103).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 103).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 103).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 103).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 103).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 103).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 103).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 103).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 103).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 103).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 103).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 103).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 103).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 103).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 103).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 103).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 103).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 103).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 103).val = 31 := rfl

theorem segment_unique {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

@[simp] theorem fin32 : (32 : Fin 103).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 103).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 103).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 103).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 103).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 103).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 103).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 103).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 103).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 103).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 103).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 103).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 103).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 103).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 103).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 103).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 103).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 103).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 103).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 103).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 103).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 103).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 103).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 103).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 103).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 103).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 103).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 103).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 103).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 103).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 103).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 103).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 103).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 103).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 103).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 103).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 103).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 103).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 103).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 103).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 103).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 103).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 103).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 103).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 103).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 103).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 103).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 103).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 103).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 103).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 103).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 103).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 103).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 103).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 103).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 103).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 103).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 103).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 103).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 103).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 103).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 103).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 103).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 103).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 103).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 103).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 103).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 103).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 103).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 103).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 103).val = 102 := rfl

end Libp2p.ShellBind.X86_64.MacOS
