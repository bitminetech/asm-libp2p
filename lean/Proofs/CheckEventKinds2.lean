import Proofs.CheckEventEdges0
import Proofs.CheckEventEdges1
import Proofs.CheckEventEdges2
import Proofs.CheckEventEdges3
import Proofs.CheckEventEdges4

namespace Libp2p.CheckEvent
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8000

theorem body13 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g90 (body q 13) 1100 := by
  by_cases h90 : q.event 16 < 1#64
  · refine (edge90T q (by omega) h90).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h90
    have verdict : body q 13 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge90F q (by omega) h90).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h90
  by_cases h92 : q.event 16 ≥ 257#64
  · refine (edge92T q h92).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h92
    have verdict : body q 13 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge92F q h92).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h92
  have initial : (q.event 0 - 24#64).toNat = (q.event 0).toNat - 24 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega)
  by_cases h93 : (q.event 0 - 24#64) < q.event 16
  · refine (edge93T q h93).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h93
    have verdict : body q 13 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge93F q h93).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h93
  refine (edge95 q).lead ?_
  have verdict : body q 13 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body14 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g98 (body q 14) 1100 := by
  by_cases h98 : q.event 16 < 1#64
  · refine (edge98T q (by omega) h98).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h98
    have verdict : body q 14 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge98F q (by omega) h98).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h98
  by_cases h100 : q.event 16 ≥ 257#64
  · refine (edge100T q h100).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h100
    have verdict : body q 14 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge100F q h100).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h100
  have initial : (q.event 0 - 24#64).toNat = (q.event 0).toNat - 24 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega)
  by_cases h101 : (q.event 0 - 24#64) < q.event 16
  · refine (edge101T q h101).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h101
    have verdict : body q 14 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge101F q h101).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h101
  refine (edge103 q).lead ?_
  have verdict : body q 14 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body16 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g124 (body q 16) 1100 := by
  by_cases h124 : q.event 0 < 64#64
  · refine (edge124T q h124).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h124
    have verdict : body q 16 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge124F q h124).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h124
  by_cases h125 : q.event 24 < 1#64
  · refine (edge125T q (by omega) h125).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h125
    have verdict : body q 16 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge125F q (by omega) h125).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h125
  by_cases h127 : q.event 24 ≥ 33#64
  · refine (edge127T q h127).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h127
    have verdict : body q 16 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge127F q h127).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h127
  refine (edge128 q).lead ?_
  have verdict : body q 16 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body17 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g131 (body q 17) 1100 := by
  by_cases h131 : q.event 0 < 32#64
  · refine (edge131T q h131).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h131
    have verdict : body q 17 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge131F q h131).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h131
  by_cases h132 : q.event 24 < 1#64
  · refine (edge132T q (by omega) h132).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h132
    have verdict : body q 17 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge132F q (by omega) h132).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h132
  by_cases h134 : q.event 24 ≥ 4#64
  · refine (edge134T q h134).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h134
    have verdict : body q 17 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge134F q h134).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h134
  refine (edge135 q).lead ?_
  have verdict : body q 17 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

theorem body18 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (_extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g138 (body q 18) 1100 := by
  by_cases h138 : q.event 0 < 32#64
  · refine (edge138T q h138).lead ?_
    simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h138
    have verdict : body q 18 = .reject := by
      simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
            Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
      <;> omega
    rw [verdict]
    exact rejected q _
  refine (edge138F q h138).lead ?_
  simp only [ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h138
  refine (edge139 q).lead ?_
  have verdict : body q 18 = .accept := by
    simp [body, acceptIf, addressIf, Input.size, Input.field, Input.topic, Input.publish,
          Input.partialSend, Input.quic, padded, ← BitVec.toNat_inj]
    <;> omega
  rw [verdict]
  exact accepted q _

end Libp2p.CheckEvent
