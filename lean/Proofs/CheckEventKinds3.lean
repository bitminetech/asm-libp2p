import Proofs.CheckEventEdges0
import Proofs.CheckEventEdges1
import Proofs.CheckEventEdges2
import Proofs.CheckEventEdges3
import Proofs.CheckEventEdges4

namespace Libp2p.CheckEvent
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8000

theorem body15 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g106 (body q 15) 1100 := by
  by_cases h106 : q.event 0 < 72#64
  · refine (edge106T q h106).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h106
    have verdict : body q 15 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge106F q h106).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h106
  by_cases h107 : q.event 16 < 1#64
  · refine (edge107T q (by omega) h107).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h107
    have verdict : body q 15 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge107F q (by omega) h107).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h107
  by_cases h109 : q.event 16 ≥ 33#64
  · refine (edge109T q h109).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h109
    have verdict : body q 15 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge109F q h109).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h109
  by_cases h110 : q.event 56 < 1#64
  · refine (edge110T q (by omega) h110).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h110
    have verdict : body q 15 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge110F q (by omega) h110).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h110
  by_cases h112 : q.event 56 ≥ 257#64
  · refine (edge112T q h112).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h112
    have verdict : body q 15 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge112F q h112).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h112
  have initial : (q.event 0 - 72#64).toNat = (q.event 0).toNat - 72 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega)
  by_cases h113 : (q.event 0 - 72#64) < q.event 56
  · refine (edge113T q h113).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h113
    have verdict : body q 15 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge113F q h113).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h113
  by_cases h115 : q.state 696 < q.event 64
  · refine (edge115T q (by omega) h115).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h115
    have verdict : body q 15 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge115F q (by omega) h115).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h115
  have d120 := deduct ((q.event 0 - 72#64)) (q.event 56) (by omega) (by omega)
  unfold padded at d120
  by_cases h120 : (((q.event 0 - 72#64) - q.event 56) &&& 18446744073709551608#64) < q.event 64
  · refine (edge120T q h120).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h120
    have verdict : body q 15 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge120F q h120).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h120
  refine (edge121 q).lead ?_
  have verdict : body q 15 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

end Libp2p.CheckEvent
