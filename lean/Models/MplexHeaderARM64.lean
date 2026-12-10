import Models.VarintPutARM64
import Arm64.Trusted.ISA.Semantics

namespace Libp2p.MplexHeader.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd, 0x910003fd, 0xa90107e0, 0x97ffe68d, 0xa94107e0,
   0x91002000, 0x91006021, 0x97ffe689, 0xa8c27bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)), .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16), .bl (-0x65cc),
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x0 .x0 8 false, .addSubImm .W64 .ADD .x1 .x1 24 false,
   .bl (-0x65dc), .ldp .W64 false .x29 .lr (.PostIndex .sp 32), .ret .lr]

def writer (base : BitVec 64) : BitVec 64 := base - 0x65c0

def atSite (base : BitVec 64) (site : Fin 10) : BitVec 64 :=
  base + BitVec.ofNat 64 (4 * site.val)

def program (base : BitVec 64) : Program := Program.ofWords base words

def loaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ site : Fin 10, let pc := atSite base site
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[site.val]!

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

theorem call_targets (base : BitVec 64) :
    atSite base 3 + (-0x65cc) = writer base ∧ atSite base 7 + (-0x65dc) = writer base := by
  constructor <;> simp only [atSite, writer, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl

def fetchedStep (base : BitVec 64) (site : Fin 10) (s t : State) : Prop :=
  s.pc = atSite base site ∧ s.status = .Running ∧
    (program base).fetchMem s.mem s.pc = some instructions[site.val]! ∧
    t = (program base).evalInst instructions[site.val]! s

theorem fetched (base : BitVec 64) (site : Fin 10) (s : State) (image : loaded base s.mem)
    (pc : s.pc = atSite base site) (running : s.status = .Running) :
    fetchedStep base site s ((program base).evalInst instructions[site.val]! s) := by
  refine ⟨pc, running, ?_, rfl⟩
  obtain ⟨aligned, exec, bytes⟩ := image site
  have decodeAt := congrArg (fun is : List (Option Instr) => is[site.val]?) image_decode
  have wi : site.val < words.length := site.isLt
  have ii : site.val < instructions.length := site.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem wi, List.getElem?_eq_getElem ii,
    Option.map_some] at decodeAt
  have decoded : decode words[site.val]! = some instructions[site.val]! := by
    simpa only [getElem!_pos, wi, ii] using Option.some.inj decodeAt
  have hook : (program base).externAt? s.pc = none := rfl
  rw [Program.fetchMem, hook, pc]
  simp only [aligned, exec, bytes, decoded, Option.isSome_none, Bool.not_true, if_false, ne_eq, not_true_eq_false]
  rfl


end Libp2p.MplexHeader.ARM64
