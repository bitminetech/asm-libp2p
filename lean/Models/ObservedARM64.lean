import Arm64.Trusted.ISA.Semantics

namespace Libp2p.Observed.ARM64

open Arm64

structure Access where
  write : Bool
  address : BitVec 64
  width : Nat

def accesses (s : State) : Instr → List Access
  | .ldr .W64 .X64 false _ (.Offset r off) => [⟨false, s.readReg64 r + off, 8⟩]
  | .ldp .W64 false _ _ (.Offset r off) =>
      [⟨false, s.readReg64 r + off, 8⟩, ⟨false, s.readReg64 r + off + 8, 8⟩]
  | .stp .W64 _ _ (.Offset r off) =>
      [⟨true, s.readReg64 r + off, 8⟩, ⟨true, s.readReg64 r + off + 8, 8⟩]
  | .stp .W64 _ _ (.PostIndex r _) => [⟨true, s.readReg64 r, 8⟩, ⟨true, s.readReg64 r + 8, 8⟩]
  | .str .X64 _ (.Offset r off) => [⟨true, s.readReg64 r + off, 8⟩]
  | .str .W32 _ (.PostIndex r _) => [⟨true, s.readReg64 r, 4⟩]
  | .str .B8 _ (.PostIndex r _) => [⟨true, s.readReg64 r, 1⟩]
  | _ => []

def Grant (s : State) (entry : Access) : Prop :=
  if entry.write then s.mem.canWrite entry.address entry.width = true
  else s.mem.canRead entry.address entry.width = true

def Granted (s : State) (inst : Instr) : Prop := ∀ access ∈ accesses s inst, Grant s access

def Access.At (base : BitVec 64) (capacity : Nat) (access : Access) : Prop :=
  ∃ off, off + access.width ≤ capacity ∧ access.address = base + BitVec.ofNat 64 off

def Scope (entry : State) (access : Access) : Prop :=
  if access.write then access.At (entry.readReg64 .x2) 32
  else access.At (entry.readReg64 .x0) 32 ∨ access.At (entry.readReg64 .x1) 8

def image : List (BitVec 32) :=
  [0xf9400026, 0xf9400003, 0xf9400407, 0xa9412408, 0xaa0203e0, 0xa900fc1f,
   0xf9000c1f, 0x91002002, 0xf100187f, 0x540000a0, 0x52800084, 0x38001444,
   0xb8004448, 0x14000004, 0x52800524, 0x38001444, 0xa8812448, 0xb5000086,
   0x528000c4, 0x38001444, 0x14000005, 0x52801224, 0x38001444, 0x52800044,
   0x38001444, 0xd348fce5, 0x38001445, 0x38001447, 0xb40000a6, 0x528019a4,
   0x38001444, 0x52800064, 0x38001444, 0xcb000042, 0xd1002042, 0xf9000002,
   0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x6 (.Offset .x1 0),
   .ldr .W64 .X64 false .x3 (.Offset .x0 0),
   .ldr .W64 .X64 false .x7 (.Offset .x0 8),
   .ldp .W64 false .x8 .x9 (.Offset .x0 16),
   .logicalShift .W64 .ORR .x0 .xzr .x2 .LSL 0,
   .stp .W64 .xzr .xzr (.Offset .x0 8),
   .str .X64 .xzr (.Offset .x0 24),
   .addSubImm .W64 .ADD .x2 .x0 8 false,
   .addSubImm .W64 .SUBS .xzr .x3 6 false,
   .bCond .EQ 20,
   .moveWide .W32 .MOVZ .x4 4 0,
   .str .B8 .x4 (.PostIndex .x2 1),
   .str .W32 .x8 (.PostIndex .x2 4),
   .b 16,
   .moveWide .W32 .MOVZ .x4 41 0,
   .str .B8 .x4 (.PostIndex .x2 1),
   .stp .W64 .x8 .x9 (.PostIndex .x2 16),
   .cbz .W64 true .x6 16,
   .moveWide .W32 .MOVZ .x4 6 0,
   .str .B8 .x4 (.PostIndex .x2 1),
   .b 20,
   .moveWide .W32 .MOVZ .x4 145 0,
   .str .B8 .x4 (.PostIndex .x2 1),
   .moveWide .W32 .MOVZ .x4 2 0,
   .str .B8 .x4 (.PostIndex .x2 1),
   .bitfield .W64 .UBFM .x5 .x7 8 63,
   .str .B8 .x5 (.PostIndex .x2 1),
   .str .B8 .x7 (.PostIndex .x2 1),
   .cbz .W64 false .x6 20,
   .moveWide .W32 .MOVZ .x4 205 0,
   .str .B8 .x4 (.PostIndex .x2 1),
   .moveWide .W32 .MOVZ .x4 3 0,
   .str .B8 .x4 (.PostIndex .x2 1),
   .addSubShift .W64 .SUB .x2 .x2 .x0 .LSL 0,
   .addSubImm .W64 .SUB .x2 .x2 8 false,
   .str .X64 .x2 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem image_decodes : image.map decode = instructions.map some := by decide +kernel

def program (base : BitVec 64) : Program :=
  Program.ofWords base image [] noSyscalls

def offset (i : Fin image.length) : BitVec 64 := BitVec.ofNat 64 (4 * i.val)

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin image.length,
    let address := base + offset i
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = image[i.val]

def path (ipv6 quic : Bool) : List Nat :=
  List.range 10 ++ (if ipv6 then [14, 15, 16] else [10, 11, 12, 13]) ++ [17] ++
  (if quic then [21, 22, 23, 24] else [18, 19, 20]) ++ [25, 26, 27, 28] ++
  (if quic then [29, 30, 31, 32] else []) ++ [33, 34, 35, 36, 37]

end Libp2p.Observed.ARM64
