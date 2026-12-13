import Models.DecayRISCV64

noncomputable section

set_option maxRecDepth 4096

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

def successorOffsets (site : Site) : List Nat :=
  let fall := site.offset + site.encoding.width
  match site.scalar with
  | .BTYPE (imm, _, _, _) => [(Int.ofNat site.offset + imm.toInt).toNat, fall]
  | .JAL (imm, _) => [(Int.ofNat site.offset + imm.toInt).toNat]
  | .JALR _ => []
  | _ => [fall]

private def ranks : List (Nat × Nat) :=
  [(0, 130), (4, 129), (8, 128), (10, 127), (14, 126), (16, 125), (18, 124), (22, 123),
   (24, 122), (28, 121), (30, 120), (32, 119), (36, 118), (38, 117), (42, 116), (46, 115),
   (48, 114), (52, 113), (56, 112), (58, 111), (62, 110), (64, 109), (66, 108), (68, 108),
   (72, 107), (74, 106), (76, 105), (78, 105), (82, 104), (86, 103), (90, 102), (94, 101),
   (98, 100), (102, 99), (106, 98), (110, 97), (112, 96), (116, 95), (120, 94), (122, 93),
   (124, 92), (128, 91), (132, 90), (134, 89), (138, 88), (142, 87), (146, 86), (148, 85),
   (150, 84), (154, 83), (158, 82), (160, 81), (162, 80), (166, 79), (170, 78), (172, 77),
   (174, 76), (178, 75), (182, 74), (184, 73), (186, 72), (190, 71), (194, 70), (196, 69),
   (198, 68), (200, 67), (204, 66), (208, 65), (212, 64), (214, 63), (218, 62), (222, 61),
   (226, 60), (230, 59), (234, 58), (238, 57), (242, 56), (246, 55), (250, 54), (254, 53),
   (258, 52), (262, 51), (264, 50), (268, 49), (270, 48), (274, 47), (278, 46), (282, 45),
   (286, 44), (288, 48), (292, 47), (296, 46), (300, 45), (302, 44), (304, 51), (308, 50),
   (312, 49), (316, 48), (318, 47), (322, 46), (326, 45), (330, 44), (334, 43), (338, 42),
   (342, 41), (346, 40), (350, 39), (354, 38), (356, 37), (358, 36), (362, 35), (366, 34),
   (370, 33), (372, 32), (376, 31), (380, 30), (382, 31), (384, 30), (386, 29), (390, 28),
   (394, 27), (398, 26), (400, 25), (404, 24), (408, 23), (412, 22), (414, 21), (418, 20),
   (420, 19), (424, 18), (426, 20), (430, 19), (434, 18), (436, 21), (438, 20), (442, 19),
   (444, 18), (446, 18), (448, 17), (452, 16), (454, 25), (458, 23), (462, 22), (466, 21),
   (470, 9), (472, 24), (476, 23), (480, 22), (484, 21), (488, 9), (490, 21), (494, 8),
   (498, 7), (500, 6), (502, 5), (504, 15), (508, 14), (512, 13), (516, 12), (518, 11),
   (522, 10), (526, 9), (530, 8), (534, 7), (538, 6), (540, 5), (542, 5), (546, 4),
   (550, 3), (554, 2), (556, 1)]

def rankAt (offset : Nat) : Nat :=
  ((ranks.find? fun entry => entry.1 == offset).map Prod.snd).getD 0

private def siteCheck (site : Site) : Bool :=
  (0 < rankAt site.offset && rankAt site.offset ≤ rankAt 0) &&
    (successorOffsets site).all fun target =>
      (sites.any fun next => next.offset == target) && rankAt target < rankAt site.offset

private theorem allSitesChecked : sites.all siteCheck = true := by decide +kernel

theorem rank_entry : rankAt 0 = 130 := by decide +kernel

theorem rank_bounds {site : Site} (member : site ∈ sites) :
    0 < rankAt site.offset ∧ rankAt site.offset ≤ rankAt 0 := by
  have check := List.all_eq_true.mp allSitesChecked site member
  simpa only [siteCheck, Bool.and_eq_true, decide_eq_true_eq] using ((Bool.and_eq_true _ _).mp check).1

theorem successor_rank {site : Site} (member : site ∈ sites)
    {target : Nat} (next : target ∈ successorOffsets site) :
    (∃ destination ∈ sites, destination.offset = target) ∧
      rankAt target < rankAt site.offset := by
  have check := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp allSitesChecked site member)).2 target next
  simpa only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] using check

private def returnCheck (site : Site) : Bool :=
  (successorOffsets site).isEmpty == (site.offset == 556)

private theorem allReturnsChecked : sites.all returnCheck = true := by decide +kernel

theorem return_offset {site : Site} (member : site ∈ sites)
    (final : successorOffsets site = []) : site.offset = 556 := by
  have check := List.all_eq_true.mp allReturnsChecked site member
  simpa [returnCheck, final] using check

inductive LinkedTrace : Nat → List Nat → Prop where
  | stop (offset : Nat) : LinkedTrace offset []
  | last {site : Site} (member : site ∈ sites)
      (final : successorOffsets site = []) : LinkedTrace site.offset [site.offset]
  | step {site : Site} {target : Nat} {tail : List Nat} (member : site ∈ sites)
      (next : target ∈ successorOffsets site) (trace : LinkedTrace target tail) :
      LinkedTrace site.offset (site.offset :: tail)

theorem linkedTrace_length {offset : Nat} {path : List Nat}
    (trace : LinkedTrace offset path) : path.length ≤ rankAt offset := by
  induction trace with
  | stop => simp
  | last member final =>
    exact (rank_bounds member).1
  | step member next trace ih =>
    have shorter := (successor_rank member next).2
    simp only [List.length_cons]
    omega

theorem entryTrace_length {path : List Nat} (trace : LinkedTrace 0 path) : path.length ≤ 130 :=
  rank_entry ▸ linkedTrace_length trace

private def branchAddressCheck (site : Site) : Bool :=
  let base := BitVec.ofNat 64 site.offset
  match site.scalar with
  | .BTYPE (imm, _, _, _) =>
      (base + sign_extend (m := 64) imm) ==
        BitVec.ofNat 64 (Int.ofNat site.offset + imm.toInt).toNat
  | .JAL (imm, _) =>
      (base + sign_extend (m := 64) imm) ==
        BitVec.ofNat 64 (Int.ofNat site.offset + imm.toInt).toNat
  | _ => true

private theorem allBranchAddresses : sites.all branchAddressCheck = true := by decide +kernel

theorem branch_address {site : Site} (member : site ∈ sites) (base : BitVec 64)
    (imm : BitVec 13) (rhs lhs : regidx) (op : bop)
    (kind : site.scalar = .BTYPE (imm, rhs, lhs, op)) :
    (base + BitVec.ofNat 64 site.offset) + sign_extend (m := 64) imm =
      base + BitVec.ofNat 64 (Int.ofNat site.offset + imm.toInt).toNat := by
  have checked := List.all_eq_true.mp allBranchAddresses site member
  rw [branchAddressCheck, kind] at checked
  rw [BitVec.add_assoc, beq_iff_eq.mp checked]

theorem jump_address {site : Site} (member : site ∈ sites) (base : BitVec 64)
    (imm : BitVec 21) (dst : regidx)
    (kind : site.scalar = .JAL (imm, dst)) :
    (base + BitVec.ofNat 64 site.offset) + sign_extend (m := 64) imm =
      base + BitVec.ofNat 64 (Int.ofNat site.offset + imm.toInt).toNat := by
  have checked := List.all_eq_true.mp allBranchAddresses site member
  rw [branchAddressCheck, kind] at checked
  rw [BitVec.add_assoc, beq_iff_eq.mp checked]

end Libp2p.Decay.RISCV64
