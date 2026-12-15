import Proofs.McFindX86_64Memory

namespace Libp2p.McFind.X86_64
open X86 hiding Region
open IdxFind (Request)
open IdxFind.X86_64 (Rights)
open VarintPut.X86_64 (Region)
open ShellAddress.X86_64 (widened)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s : Cpu} {q : Request}

@[local simp] theorem fin0 : (0 : Fin 15).val = 0 := rfl
@[local simp] theorem fin1 : (1 : Fin 15).val = 1 := rfl
@[local simp] theorem fin2 : (2 : Fin 15).val = 2 := rfl
@[local simp] theorem fin3 : (3 : Fin 15).val = 3 := rfl
@[local simp] theorem fin4 : (4 : Fin 15).val = 4 := rfl
@[local simp] theorem fin5 : (5 : Fin 15).val = 5 := rfl
@[local simp] theorem fin6 : (6 : Fin 15).val = 6 := rfl
@[local simp] theorem fin7 : (7 : Fin 15).val = 7 := rfl
@[local simp] theorem fin8 : (8 : Fin 15).val = 8 := rfl
@[local simp] theorem fin9 : (9 : Fin 15).val = 9 := rfl
@[local simp] theorem fin10 : (10 : Fin 15).val = 10 := rfl
@[local simp] theorem fin11 : (11 : Fin 15).val = 11 := rfl
@[local simp] theorem fin12 : (12 : Fin 15).val = 12 := rfl
@[local simp] theorem fin13 : (13 : Fin 15).val = 13 := rfl
@[local simp] theorem fin14 : (14 : Fin 15).val = 14 := rfl

def staged (b : Val) (s : Cpu) : Cpu :=
  {s with mem := spills b s, rip := b-1824, flags := Flags.sub .q s.regs.rsp 24 s.flags, regs := s.regs.set .rsp (frame s)}

theorem setup (e : Boundary r b s q) : Segment r b s (before b (frame s)) (staged b s) := by
  have first := stack_loaded e (first_stable s)
  have second := stack_loaded e (second_stable s)
  have target := e.target
  simp [firstSave,secondSave,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc] at first second target
  have loc : Located b s pre := by
    simp [pre,Located,offsets,effect,store,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,
      e.entry,e.live,e.codeImage,callDelta,BitVec.sub_eq_add_neg,BitVec.add_assoc,first,second,target,widened]
  have effects : roll s pre = staged b s := by
    simp [roll,pre,effect,store,callEffect,callDelta,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,
      staged,spills,e.entry,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,widened]
  have record : trace s pre = before b (frame s) := by
    simp [trace,pre,before,observationAt,instructions,sites,effect,store,Cpu.setReg,Regs.set,Cpu.setFlags,
      Cpu.setRip,Value.writeView,e.entry,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,widened]
  rw [← effects,← record]
  apply loc.run e.code
  rw [record]
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 1 (by decide)).2
  have g2 := (e.stack 2 (by decide)).2
  simp at g0 g1 g2
  intro o ho
  simp only [before,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;> simp [permits,g0,g1,g2]

theorem stagedLink (b : Val) (s : Cpu) : link (staged b s) = b+18 := readStored _ _ _

theorem nested (e : Boundary r b s q) : IdxFind.X86_64.Boundary r (b-1824) (staged b s) q := by
  have h := saved b s
  have image : IdxFind.X86_64.ImageLoaded (b-1824) (spills b s) := by
    unfold IdxFind.X86_64.ImageLoaded
    rw [← e.leaf]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact h _ (fun a => (e.privateStack _ a).2.1 ⟨i,List.mem_range.mp hi,rfl⟩)
  have data := h.data e.valid.index e.data (by
    rintro a (job|query) overlap
    · exact (e.privateStack a overlap).2.2.1 job
    · exact (e.privateStack a overlap).2.2.2.1 query)
  have ret := stagedLink b s
  have sp : (frame s).toNat + 8 ≤ 2^64 ∧ (frame s).toNat % 16 = 8 := by
    have := e.space
    have := e.alignedStack
    simp [frame,BitVec.toNat_sub]
    omega
  have upper : (b-1824#64).toNat + IdxFind.X86_64.image.length ≤ 2^64 := by
    have len : IdxFind.X86_64.image.length ≤ 112 := by decide +kernel
    have := e.lower
    simp [BitVec.toNat_sub]
    omega
  have read : r.read (frame s) 8 := by simpa using (e.stack 0 (by decide)).1
  refine ⟨e.valid.index,image,rfl,e.live,e.execLeaf,e.branches,upper,e.query,e.job,e.output,
    sp.1,e.alignedQuery,e.alignedJob,e.alignedOutput,sp.2,data,e.header,e.slot,e.input,e.row,
    read,e.write,?_,?_,?_⟩
  · change canonical (link (staged b s)) = true
    rw [ret]; exact e.resumePC
  · intro off mem hit
    have size : ∀ j ∈ IdxFind.X86_64.offsets, j < 112 := by decide +kernel
    have lim := size off mem
    have bad : BitVec.ofNat 64 off = 1842 := by
      have x := hit.trans ret
      bv_omega
    have badNat := congrArg BitVec.toNat bad
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at badNat
    change off = 1842 at badNat
    omega
  · intro a ha
    obtain ⟨_,inner,src,state,_⟩ := e.separate a ha
    refine ⟨inner,src,state,?_⟩
    rintro ⟨i,hi,h⟩
    exact (e.privateStack a ⟨i,by omega,h⟩).2.2.2.2.1 ha

end Libp2p.McFind.X86_64
