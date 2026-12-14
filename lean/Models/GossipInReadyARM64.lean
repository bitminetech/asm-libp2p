import Models.StreamIndexARM64
import Models.PeerAtARM64
import Reference.GossipInReady

namespace Libp2p.GossipInReady.ARM64

open Arm64

abbrev Addr := BitVec 64
abbrev x1 : Reg := .x1
abbrev x2 : Reg := .gpr 2
abbrev x9 : Reg := .gpr 9
abbrev x10 : Reg := .gpr 10

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xa90107e0, 0x910083e2, 0x97ffe8c8, 0xa94107e0,
   0xf9400029, 0x8b090009, 0xf9401d29, 0xf90017e9, 0x9100a3e1, 0x9100c3e2,
   0x97fff660, 0xf9400be0, 0xf94013e9, 0xf9401bea, 0x8b0a0000, 0xf9002c09,
   0xf9402409, 0x9279f129, 0xf9002409, 0xd2800000, 0xa8c47bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 x1 (.Offset .sp 16),
   .addSubImm .W64 .ADD x2 .sp 32 false,
   .bl (-23776),
   .ldp .W64 false .x0 x1 (.Offset .sp 16),
   .ldr .W64 .X64 false x9 (.Offset x1 0),
   .addSubShift .W64 .ADD x9 .x0 x9 .LSL 0,
   .ldr .W64 .X64 false x9 (.Offset x9 56),
   .str .X64 x9 (.Offset .sp 40),
   .addSubImm .W64 .ADD x1 .sp 40 false,
   .addSubImm .W64 .ADD x2 .sp 48 false,
   .bl (-9856),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false x9 (.Offset .sp 32),
   .ldr .W64 .X64 false x10 (.Offset .sp 48),
   .addSubShift .W64 .ADD .x0 .x0 x10 .LSL 0,
   .str .X64 x9 (.Offset .x0 88),
   .ldr .W64 .X64 false x9 (.Offset .x0 72),
   .logicalImm .W64 .AND x9 x9 0xffffffffffffff8f,
   .str .X64 x9 (.Offset .x0 72),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 64),
   .ret .lr]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

def streamEntry (base : Addr) : Addr := base - 23760
def peerEntry (base : Addr) : Addr := base - 9808
def streamResume (base : Addr) : Addr := base + 20
def peerResume (base : Addr) : Addr := base + 52

def site (base : Addr) (i : Nat) : Addr := base + BitVec.ofNat 64 (4 * i)

def program (base : Addr) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : Addr) (memory : Memory) : Prop :=
  ∀ i : Fin 24,
    (site base i).toNat % 4 = 0 ∧ memory.canExec (site base i) 4 = true ∧
    memory.read32 (site base i) = words[i.val]!

theorem stream_target (base : Addr) : site base 4 + (-23776#64) = streamEntry base := by
  change base + 16#64 + (-23776#64) = base - 23760#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem peer_target (base : Addr) : site base 12 + (-9856#64) = peerEntry base := by
  change base + 48#64 + (-9856#64) = base - 9808#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem fetch {base : Addr} {memory : Memory} (image : HasImage base memory) (i : Fin 24) :
    (program base).fetchMem memory (site base i) = some instructions[i.val]! := by
  obtain ⟨aligned, exec, bytes⟩ := image i
  have atSite := congrArg (fun is : List (Option Instr) => is[i.val]?) image_decode
  have wi : i.val < words.length := i.isLt
  have ii : i.val < instructions.length := i.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem wi, List.getElem?_eq_getElem ii,
    Option.map_some] at atSite
  have decoded : decode words[i.val]! = some instructions[i.val]! := by
    simpa only [getElem!_pos, wi, ii] using Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, exec, Bool.not_true, bytes, decoded,
    ne_eq, not_true_eq_false]

end Libp2p.GossipInReady.ARM64
