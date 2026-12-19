import Proofs.CheckEventKinds0
import Proofs.CheckEventKinds1
import Proofs.CheckEventKinds2
import Proofs.CheckEventKinds3
import Proofs.CheckEventKinds4
import Proofs.CheckEventKinds5
import Proofs.CheckEventKinds6
import Proofs.CheckEventNames

namespace Libp2p.CheckEvent
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

private theorem dispatch (q : Input) (size : 24 ≤ (q.event 0).toNat)
    (extent : (q.event 0).toNat ≤ q.extent.toNat) (aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g9 (body q q.kind) 1124 := by
  by_cases tag1 : q.event 8 = 1#64
  · refine (edge9F q (fun hn => hn tag1)).lead ?_
    rw [show q.kind = 1 by unfold Input.kind Input.field; rw [tag1]; rfl]
    exact (body1 q size extent aligned).raise (by decide)
  refine (edge9T q tag1).lead ?_
  rw [← BitVec.toNat_inj] at tag1
  by_cases tag2 : q.event 8 = 2#64
  · refine (edge13F q (fun hn => hn tag2)).lead ?_
    rw [show q.kind = 2 by unfold Input.kind Input.field; rw [tag2]; rfl]
    exact (body2 q size extent aligned).raise (by decide)
  refine (edge13T q tag2).lead ?_
  rw [← BitVec.toNat_inj] at tag2
  by_cases tag3 : q.event 8 = 3#64
  · refine (edge16F q (fun hn => hn tag3)).lead ?_
    rw [show q.kind = 3 by unfold Input.kind Input.field; rw [tag3]; rfl]
    exact (body3 q size extent aligned).raise (by decide)
  refine (edge16T q tag3).lead ?_
  rw [← BitVec.toNat_inj] at tag3
  by_cases tag4 : q.event 8 = 4#64
  · refine (edge20F q (fun hn => hn tag4)).lead ?_
    rw [show q.kind = 4 by unfold Input.kind Input.field; rw [tag4]; rfl]
    exact (body4 q size extent aligned).raise (by decide)
  refine (edge20T q tag4).lead ?_
  rw [← BitVec.toNat_inj] at tag4
  by_cases tag5 : q.event 8 = 5#64
  · refine (edge28F q (fun hn => hn tag5)).lead ?_
    rw [show q.kind = 5 by unfold Input.kind Input.field; rw [tag5]; rfl]
    exact (body5 q size extent aligned).raise (by decide)
  refine (edge28T q tag5).lead ?_
  rw [← BitVec.toNat_inj] at tag5
  by_cases tag6 : q.event 8 = 6#64
  · refine (edge32F q (fun hn => hn tag6)).lead ?_
    rw [show q.kind = 6 by unfold Input.kind Input.field; rw [tag6]; rfl]
    exact (body6 q size extent aligned).raise (by decide)
  refine (edge32T q tag6).lead ?_
  rw [← BitVec.toNat_inj] at tag6
  by_cases tag7 : q.event 8 = 7#64
  · refine (edge36F q (fun hn => hn tag7)).lead ?_
    rw [show q.kind = 7 by unfold Input.kind Input.field; rw [tag7]; rfl]
    exact (body7 q size extent aligned).raise (by decide)
  refine (edge36T q tag7).lead ?_
  rw [← BitVec.toNat_inj] at tag7
  by_cases tag8 : q.event 8 = 8#64
  · refine (edge48F q (fun hn => hn tag8)).lead ?_
    rw [show q.kind = 8 by unfold Input.kind Input.field; rw [tag8]; rfl]
    exact (body8 q size extent aligned).raise (by decide)
  refine (edge48T q tag8).lead ?_
  rw [← BitVec.toNat_inj] at tag8
  by_cases tag9 : q.event 8 = 9#64
  · refine (edge51F q (fun hn => hn tag9)).lead ?_
    rw [show q.kind = 9 by unfold Input.kind Input.field; rw [tag9]; rfl]
    exact (body9 q size extent aligned).raise (by decide)
  refine (edge51T q tag9).lead ?_
  rw [← BitVec.toNat_inj] at tag9
  by_cases tag10 : q.event 8 = 10#64
  · refine (edge76F q (fun hn => hn tag10)).lead ?_
    rw [show q.kind = 10 by unfold Input.kind Input.field; rw [tag10]; rfl]
    exact (body10 q size extent aligned).raise (by decide)
  refine (edge76T q tag10).lead ?_
  rw [← BitVec.toNat_inj] at tag10
  by_cases tag11 : q.event 8 = 11#64
  · refine (edge83F q (fun hn => hn tag11)).lead ?_
    rw [show q.kind = 11 by unfold Input.kind Input.field; rw [tag11]; rfl]
    exact (body11 q size extent aligned).raise (by decide)
  refine (edge83T q tag11).lead ?_
  rw [← BitVec.toNat_inj] at tag11
  by_cases tag12 : q.event 8 = 12#64
  · refine (edge86F q (fun hn => hn tag12)).lead ?_
    rw [show q.kind = 12 by unfold Input.kind Input.field; rw [tag12]; rfl]
    exact (body12 q size extent aligned).raise (by decide)
  refine (edge86T q tag12).lead ?_
  rw [← BitVec.toNat_inj] at tag12
  by_cases tag13 : q.event 8 = 13#64
  · refine (edge89F q (fun hn => hn tag13)).lead ?_
    rw [show q.kind = 13 by unfold Input.kind Input.field; rw [tag13]; rfl]
    exact (body13 q size extent aligned).raise (by decide)
  refine (edge89T q tag13).lead ?_
  rw [← BitVec.toNat_inj] at tag13
  by_cases tag14 : q.event 8 = 14#64
  · refine (edge97F q (fun hn => hn tag14)).lead ?_
    rw [show q.kind = 14 by unfold Input.kind Input.field; rw [tag14]; rfl]
    exact (body14 q size extent aligned).raise (by decide)
  refine (edge97T q tag14).lead ?_
  rw [← BitVec.toNat_inj] at tag14
  by_cases tag15 : q.event 8 = 15#64
  · refine (edge105F q (fun hn => hn tag15)).lead ?_
    rw [show q.kind = 15 by unfold Input.kind Input.field; rw [tag15]; rfl]
    exact (body15 q size extent aligned).raise (by decide)
  refine (edge105T q tag15).lead ?_
  rw [← BitVec.toNat_inj] at tag15
  by_cases tag16 : q.event 8 = 16#64
  · refine (edge123F q (fun hn => hn tag16)).lead ?_
    rw [show q.kind = 16 by unfold Input.kind Input.field; rw [tag16]; rfl]
    exact (body16 q size extent aligned).raise (by decide)
  refine (edge123T q tag16).lead ?_
  rw [← BitVec.toNat_inj] at tag16
  by_cases tag17 : q.event 8 = 17#64
  · refine (edge130F q (fun hn => hn tag17)).lead ?_
    rw [show q.kind = 17 by unfold Input.kind Input.field; rw [tag17]; rfl]
    exact (body17 q size extent aligned).raise (by decide)
  refine (edge130T q tag17).lead ?_
  rw [← BitVec.toNat_inj] at tag17
  by_cases tag18 : q.event 8 = 18#64
  · refine (edge137F q (fun hn => hn tag18)).lead ?_
    rw [show q.kind = 18 by unfold Input.kind Input.field; rw [tag18]; rfl]
    exact (body18 q size extent aligned).raise (by decide)
  refine (edge137T q tag18).lead ?_
  rw [← BitVec.toNat_inj] at tag18
  by_cases tag19 : q.event 8 = 19#64
  · refine (edge141F q (fun hn => hn tag19)).lead ?_
    rw [show q.kind = 19 by unfold Input.kind Input.field; rw [tag19]; rfl]
    exact (body19 q size extent aligned).raise (by decide)
  refine (edge141T q tag19).lead ?_
  rw [← BitVec.toNat_inj] at tag19
  by_cases tag20 : q.event 8 = 20#64
  · refine (edge150F q (fun hn => hn tag20)).lead ?_
    rw [show q.kind = 20 by unfold Input.kind Input.field; rw [tag20]; rfl]
    exact (body20 q size extent aligned).raise (by decide)
  refine (edge150T q tag20).lead ?_
  rw [← BitVec.toNat_inj] at tag20
  by_cases tag21 : q.event 8 = 21#64
  · refine (edge165F q (fun hn => hn tag21)).lead ?_
    rw [show q.kind = 21 by unfold Input.kind Input.field; rw [tag21]; rfl]
    exact (body21 q size extent aligned).raise (by decide)
  refine (edge165T q tag21).lead ?_
  rw [← BitVec.toNat_inj] at tag21
  by_cases tag22 : q.event 8 = 22#64
  · refine (edge173F q (fun hn => hn tag22)).lead ?_
    rw [show q.kind = 22 by unfold Input.kind Input.field; rw [tag22]; rfl]
    exact (body22 q size extent aligned).raise (by decide)
  refine (edge173T q tag22).lead ?_
  rw [← BitVec.toNat_inj] at tag22
  by_cases tag23 : q.event 8 = 23#64
  · refine (edge198F q (fun hn => hn tag23)).lead ?_
    rw [show q.kind = 23 by unfold Input.kind Input.field; rw [tag23]; rfl]
    exact (body23 q size extent aligned).raise (by decide)
  refine (edge198T q tag23).lead ?_
  rw [← BitVec.toNat_inj] at tag23
  by_cases tag24 : q.event 8 = 24#64
  · refine (edge210F q (fun hn => hn tag24)).lead ?_
    rw [show q.kind = 24 by unfold Input.kind Input.field; rw [tag24]; rfl]
    exact (body24 q size extent aligned).raise (by decide)
  refine (edge210T q tag24).lead ?_
  rw [← BitVec.toNat_inj] at tag24
  have outside : q.kind = 0 ∨ 25 ≤ q.kind := by
    simp only [BitVec.toNat_ofNat] at *
    unfold Input.kind Input.field
    omega
  have bad : body q q.kind = .reject := by
    rcases outside with zero | high
    · rw [zero]; rfl
    · rw [show q.kind = (q.kind-25)+25 by omega]; rfl
  rw [bad]
  exact rejected q _

theorem route (q : Input) : Done q .g0 (validate q) 1129 := by
  unfold validate
  split
  next no =>
    exact (edge0T q no).lead (rejected q _)
  next enough =>
    refine (edge0F q enough).lead ?_
    split
    next tooLarge =>
      exact (edge2T q (by omega) tooLarge).lead (rejected q _)
    next within =>
      refine (edge2F q (by omega) within).lead ?_
      split
      next small => exact (edge4T q small).lead (rejected q _)
      next minimum =>
        refine (edge4F q minimum).lead ?_
        have mask : (q.event 0 &&& 7) = 0#64 ↔ q.size % 8 = 0 := by
          rw [← BitVec.toNat_inj, low (q.event 0)]; rfl
        split
        next misaligned =>
          exact (edge5T q (mt mask.mp misaligned)).lead (rejected q _)
        next ok =>
          have aligned := Classical.byContradiction ok
          refine (edge5F q (fun hn => hn (mask.mpr aligned))).lead ?_
          exact (edge7 q (by omega)).lead
            (dispatch q (Nat.le_of_not_lt minimum) (Nat.le_of_not_gt within) aligned)

end Libp2p.CheckEvent
