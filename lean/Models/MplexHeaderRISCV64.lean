import Models.VarintLengthRISCV64

namespace Libp2p.MplexHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (Encoding Site Machine executeScalar)

private abbrev r : BitVec 5 → regidx := .Regidx

def jumpImmediate (delta : BitVec 64) : BitVec 20 := delta.extractLsb' 1 20

def jumpOffset (imm : BitVec 20) : BitVec 21 := imm ++ 0#1

def jumpWord (imm : BitVec 20) : BitVec 32 :=
  imm.extractLsb' 19 1 ++ imm.extractLsb' 0 10 ++ imm.extractLsb' 10 1 ++
    imm.extractLsb' 11 8 ++ 0xef#12

class CallPlacement where
  delta : BitVec 64
  firstFits : (jumpOffset (jumpImmediate (delta - 8#64))).signExtend 64 = delta - 8#64
  secondFits : (jumpOffset (jumpImmediate (delta - 20#64))).signExtend 64 = delta - 20#64

instance fixedPlacement : CallPlacement := ⟨-0x5500, by decide +kernel, by decide +kernel⟩

variable [placement : CallPlacement]

def firstImm : BitVec 20 := jumpImmediate (placement.delta - 8#64)

def secondImm : BitVec 20 := jumpImmediate (placement.delta - 20#64)

def sites : List Site :=
  [⟨0, .compressed 0x1101, .C_ADDI (-32, r 2), .ITYPE (-32, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xec06, .C_SDSP (3, r 1), .STORE (24, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe02a, .C_SDSP (0, r 10), .STORE (0, r 10, r 2, 8)⟩,
   ⟨6, .compressed 0xe42e, .C_SDSP (1, r 11), .STORE (8, r 11, r 2, 8)⟩,
   ⟨8, .base (jumpWord firstImm), .JAL (jumpOffset firstImm, r 1), .JAL (jumpOffset firstImm, r 1)⟩,
   ⟨12, .compressed 0x6502, .C_LDSP (0, r 10), .LOAD (0, r 2, r 10, false, 8)⟩,
   ⟨14, .compressed 0x65a2, .C_LDSP (1, r 11), .LOAD (8, r 2, r 11, false, 8)⟩,
   ⟨16, .compressed 0x0521, .C_ADDI (8, r 10), .ITYPE (8, r 10, r 10, .ADDI)⟩,
   ⟨18, .compressed 0x05e1, .C_ADDI (24, r 11), .ITYPE (24, r 11, r 11, .ADDI)⟩,
   ⟨20, .base (jumpWord secondImm), .JAL (jumpOffset secondImm, r 1), .JAL (jumpOffset secondImm, r 1)⟩,
   ⟨24, .compressed 0x60e2, .C_LDSP (3, r 1), .LOAD (24, r 2, r 1, false, 8)⟩,
   ⟨26, .compressed 0x6105, .C_ADDI16SP (2), .ITYPE (32, r 2, r 2, .ADDI)⟩,
   ⟨28, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) :=
  sites.flatMap (fun site => site.encoding.bytes)

def fixedImage : List (BitVec 8) :=
  [0x01, 0x11, 0x06, 0xec, 0x2a, 0xe0, 0x2e, 0xe4, 0xef, 0xa0, 0x9f, 0xaf,
   0x02, 0x65, 0xa2, 0x65, 0x21, 0x05, 0xe1, 0x05, 0xef, 0xa0, 0xdf, 0xae,
   0xe2, 0x60, 0x05, 0x61, 0x82, 0x80]

omit placement in
theorem fixed_image : @image fixedPlacement = fixedImage := by decide +kernel

def executableExtent : Nat := 32

def writer (base : BitVec 64) : BitVec 64 := base + placement.delta

def siteAt (index : Fin 13) : Site := sites[index.val]'(by exact index.isLt)

def sitePC (base : BitVec 64) (index : Fin 13) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

theorem call_targets (base : BitVec 64) :
    sitePC base 4 + (jumpOffset firstImm).signExtend 64 = writer base ∧
    sitePC base 9 + (jumpOffset secondImm).signExtend 64 = writer base := by
  constructor
  · change base + 8#64 + (jumpOffset firstImm).signExtend 64 = base + placement.delta
    rw [show (jumpOffset firstImm).signExtend 64 = placement.delta - 8#64 from placement.firstFits,
      BitVec.add_assoc, BitVec.add_comm 8#64, BitVec.sub_add_cancel]
  · change base + 20#64 + (jumpOffset secondImm).signExtend 64 = base + placement.delta
    rw [show (jumpOffset secondImm).signExtend 64 = placement.delta - 20#64 from placement.secondFits,
      BitVec.add_assoc, BitVec.add_comm 20#64, BitVec.sub_add_cancel]

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | _ => Libp2p.VarintLength.RISCV64.expand i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def fetchedStep (base : BitVec 64) (index : Fin 13) (s t : Machine) : Prop :=
  let site := siteAt index
  s.regs.get? .PC = some (sitePC base index) ∧
    (LeanRV64D.Functions.fetch ()).run s =
      .ok (Libp2p.VarintLength.RISCV64.Encoding.fetchResult site.encoding) s ∧
    site.encoding.decode.run s = .ok site.instr s ∧
    (retireDecoded site.encoding.width site.instr).run s = .ok true t

end Libp2p.MplexHeader.RISCV64
