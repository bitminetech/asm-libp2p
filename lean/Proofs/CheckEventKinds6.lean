import Proofs.CheckEventEdges0
import Proofs.CheckEventEdges1
import Proofs.CheckEventEdges2
import Proofs.CheckEventEdges3
import Proofs.CheckEventEdges4

namespace Libp2p.CheckEvent
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8000

theorem body23 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g199 (body q 23) 1100 := by
  by_cases h199 : q.event 0 < 40#64
  · refine (edge199T q h199).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h199
    have verdict : body q 23 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge199F q h199).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h199
  by_cases h200 : q.event 24 < 1#64
  · refine (edge200T q (by omega) h200).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h200
    have verdict : body q 23 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge200F q (by omega) h200).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h200
  by_cases h202 : q.event 24 ≥ 3#64
  · refine (edge202T q h202).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h202
    have verdict : body q 23 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge202F q h202).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h202
  by_cases h203 : q.event 32 < 1#64
  · refine (edge203T q (by omega) h203).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h203
    have verdict : body q 23 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge203F q (by omega) h203).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h203
  by_cases h205 : q.event 32 ≥ 257#64
  · refine (edge205T q h205).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h205
    have verdict : body q 23 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge205F q h205).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h205
  have initial : (q.event 0 - 40#64).toNat = (q.event 0).toNat - 40 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega)
  by_cases h206 : (q.event 0 - 40#64) < q.event 32
  · refine (edge206T q h206).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h206
    have verdict : body q 23 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge206F q h206).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h206
  refine (edge208 q).lead ?_
  have verdict : body q 23 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body24 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g211 (body q 24) 1100 := by
  by_cases h211 : q.event 0 < 64#64
  · refine (edge211T q h211).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h211
    have verdict : body q 24 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge211F q h211).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h211
  by_cases h212 : q.state 1520 = 0#64
  · refine (edge212T q h212).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h212
    have verdict : body q 24 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge212F q h212).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h212
  by_cases h214 : q.event 0 ≥ 65601#64
  · refine (edge214T q h214).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h214
    have verdict : body q 24 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge214F q h214).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h214
  by_cases h215 : q.event 56 ≥ 65536#64
  · refine (edge215T q (by omega) h215).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h215
    have verdict : body q 24 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge215F q (by omega) h215).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h215
  have initial : (q.event 0 - 64#64).toNat = (q.event 0).toNat - 64 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega)
  by_cases h217 : (q.event 0 - 64#64) < q.event 56
  · refine (edge217T q h217).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h217
    have verdict : body q 24 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge217F q h217).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h217
  refine (edge219 q).lead ?_
  have verdict : body q 24 = .checkAddress := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact addressed q _ (by omega)

end Libp2p.CheckEvent
