import Proofs.CheckEventEdges0
import Proofs.CheckEventEdges1
import Proofs.CheckEventEdges2
import Proofs.CheckEventEdges3
import Proofs.CheckEventEdges4

namespace Libp2p.CheckEvent
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8000

theorem body7 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g37 (body q 7) 1100 := by
  by_cases h37 : q.event 0 < 128#64
  · refine (edge37T q h37).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h37
    have verdict : body q 7 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge37F q h37).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h37
  by_cases h38 : q.event 56 ≥ 49#64
  · refine (edge38T q (by omega) h38).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h38
    have verdict : body q 7 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge38F q (by omega) h38).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h38
  by_cases h40 : q.event 112 ≥ 2#64
  · refine (edge40T q (by omega) h40).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h40
    have verdict : body q 7 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge40F q (by omega) h40).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h40
  by_cases h42 : q.event 112 = 0#64
  · refine (edge42T q h42).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h42
    refine (edge46 q).lead ?_
    have verdict : body q 7 = .checkAddress := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact addressed q _ (by omega)
  refine (edge42F q h42).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h42
  by_cases h43 : q.state 1520 = 0#64
  · refine (edge43T q h43).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h43
    have verdict : body q 7 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge43F q h43).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h43
  refine (edge46 q).lead ?_
  have verdict : body q 7 = .checkAddress := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact addressed q _ (by omega)

theorem body8 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g49 (body q 8) 1100 := by
  refine (edge49 q).lead ?_
  have verdict : body q 8 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body10 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g77 (body q 10) 1100 := by
  by_cases h77 : q.event 0 < 32#64
  · refine (edge77T q h77).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h77
    have verdict : body q 10 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge77F q h77).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h77
  have initial : (q.event 0 - 32#64).toNat = (q.event 0).toNat - 32 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega)
  by_cases h78 : (q.event 0 - 32#64) < q.event 24
  · refine (edge78T q (by omega) h78).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h78
    have verdict : body q 10 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge78F q (by omega) h78).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h78
  refine (edge81 q).lead ?_
  have verdict : body q 10 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body11 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g84 (body q 11) 1100 := by
  refine (edge84 q).lead ?_
  have verdict : body q 11 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body12 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g87 (body q 12) 1100 := by
  refine (edge87 q).lead ?_
  have verdict : body q 12 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

end Libp2p.CheckEvent
