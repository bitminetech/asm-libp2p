import Models.DecayRISCV64

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

private theorem expansion0 {site : Site} (member : site ∈ sites0) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites0, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion1 {site : Site} (member : site ∈ sites1) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites1, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion2 {site : Site} (member : site ∈ sites2) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites2, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion3 {site : Site} (member : site ∈ sites3) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites3, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion4 {site : Site} (member : site ∈ sites4) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites4, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion5 {site : Site} (member : site ∈ sites5) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites5, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion6 {site : Site} (member : site ∈ sites6) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion7 {site : Site} (member : site ∈ sites7) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites7, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion8 {site : Site} (member : site ∈ sites8) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites8, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion9 {site : Site} (member : site ∈ sites9) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites9, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion10 {site : Site} (member : site ∈ sites10) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites10, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion11 {site : Site} (member : site ∈ sites11) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites11, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion12 {site : Site} (member : site ∈ sites12) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites12, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> rfl

/-- The compressed instructions execute the exact scalar expansions in the linked table. -/
theorem execute_linked_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_append] at member
  rcases member with (((((((((((m0 | m1) | m2) | m3) | m4) | m5) | m6) | m7) | m8) | m9) | m10) | m11) | m12
  · exact expansion0 m0
  · exact expansion1 m1
  · exact expansion2 m2
  · exact expansion3 m3
  · exact expansion4 m4
  · exact expansion5 m5
  · exact expansion6 m6
  · exact expansion7 m7
  · exact expansion8 m8
  · exact expansion9 m9
  · exact expansion10 m10
  · exact expansion11 m11
  · exact expansion12 m12

end Libp2p.Decay.RISCV64
