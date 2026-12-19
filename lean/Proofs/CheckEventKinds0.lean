import Proofs.CheckEventEdges0
import Proofs.CheckEventEdges1
import Proofs.CheckEventEdges2
import Proofs.CheckEventEdges3
import Proofs.CheckEventEdges4

namespace Libp2p.CheckEvent
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8000

theorem body1 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g10 (body q 1) 1100 := by
  by_cases h10 : q.event 0 < 56#64
  · refine (edge10T q h10).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h10
    have verdict : body q 1 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge10F q h10).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h10
  refine (edge11 q).lead ?_
  have verdict : body q 1 = .checkAddress := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact addressed q _ (by omega)

theorem body2 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g14 (body q 2) 1100 := by
  refine (edge14 q).lead ?_
  have verdict : body q 2 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body3 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g17 (body q 3) 1100 := by
  by_cases h17 : q.event 0 < 32#64
  · refine (edge17T q h17).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h17
    have verdict : body q 3 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge17F q h17).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h17
  refine (edge18 q).lead ?_
  have verdict : body q 3 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body4 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g21 (body q 4) 1100 := by
  by_cases h21 : q.event 0 < 32#64
  · refine (edge21T q h21).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h21
    have verdict : body q 4 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge21F q h21).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h21
  by_cases h22 : q.event 24 ≥ 65537#64
  · refine (edge22T q (by omega) h22).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h22
    have verdict : body q 4 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge22F q (by omega) h22).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h22
  have initial : (q.event 0 - 32#64).toNat = (q.event 0).toNat - 32 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega)
  by_cases h24 : (q.event 0 - 32#64) < q.event 24
  · refine (edge24T q h24).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h24
    have verdict : body q 4 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge24F q h24).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h24
  refine (edge26 q).lead ?_
  have verdict : body q 4 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body5 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g29 (body q 5) 1100 := by
  by_cases h29 : q.event 0 < 32#64
  · refine (edge29T q h29).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h29
    have verdict : body q 5 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge29F q h29).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h29
  refine (edge30 q).lead ?_
  have verdict : body q 5 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body6 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g33 (body q 6) 1100 := by
  by_cases h33 : q.event 0 < 32#64
  · refine (edge33T q h33).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h33
    have verdict : body q 6 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge33F q h33).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h33
  refine (edge34 q).lead ?_
  have verdict : body q 6 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

end Libp2p.CheckEvent
