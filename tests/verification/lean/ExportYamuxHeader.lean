import Lean.Data.Json
import Requirements.YamuxHeaderARM64Equal
import Requirements.YamuxHeaderRISCV64Equal
import Requirements.YamuxHeaderX86_64Equal

open Lean X86

private def sizeSuffix : Size → String
  | .b => "b"
  | .w => "w"
  | .d => "l"
  | .q => "q"

private def registerName : GPR → Size → Option String
  | .rax, .d => some "%eax"
  | .rcx, .d => some "%ecx"
  | .rdx, .q => some "%rdx"
  | .rcx, .q => some "%rcx"
  | .rdi, .q => some "%rdi"
  | .rsi, .q => some "%rsi"
  | .r8, .q => some "%r8"
  | .r9, .q => some "%r9"
  | .r9, .b => some "%r9b"
  | .r10, .q => some "%r10"
  | .r10, .w => some "%r10w"
  | .r11, .q => some "%r11"
  | .r11, .d => some "%r11d"
  | _, _ => none

private def operandText (size : Size) : Operand → Option String
  | .reg r false => registerName r size
  | .mem ea => do
    if ea.index.isSome || ea.scale != .s1 || ea.ripRel || ea.seg.isSome || ea.lock then none
    else
      let base ← ea.base
      let name ← registerName base .q
      return (if ea.disp == 0 then "" else toString ea.disp.toInt) ++ "(" ++ name ++ ")"
  | .imm n => some ("$" ++ toString n.toInt)
  | _ => none

/-- Print a canonical AT&T form for every supported AST operand. Unsupported
    aliases, extension flags and addressing modes fail the boundary check. -/
private def instructionText (inst : Instr) : Option String :=
  match inst.op with
  | .mov size dst src | .bin .xor size dst src => do
    let mnemonic := match inst.op with | .mov .. => "mov" | _ => "xor"
    let suffix := sizeSuffix size
    let source ← operandText size src
    let dest ← operandText size dst
    return mnemonic ++ suffix ++ " " ++ source ++ "," ++ dest
  | .rot .rol size dst (.imm8 count) => do
    let suffix := sizeSuffix size
    let dest ← operandText size dst
    return "rol" ++ suffix ++ " $" ++ toString count.toNat ++ "," ++ dest
  | .bswap size register => do
    let suffix := sizeSuffix size
    let dest ← registerName register size
    return "bswap" ++ suffix ++ " " ++ dest
  | .ret => some "retq"
  | _ => none

private def row (offset width : Nat) (text : Option String := none) : Json :=
  Json.mkObj [("offset", toJson offset), ("width", toJson width), ("decode", toJson text)]

def main (args : List String) : IO Unit := do
  let (bytes, sites) ← match args with
    | ["arm64"] =>
      let req := Libp2p.YamuxHeader.ARM64.requirements
      pure (req.image, (List.range Libp2p.YamuxHeader.ARM64.words.length).map (fun i => row (i * 4) 4))
    | ["riscv64"] =>
      let req := Libp2p.YamuxHeader.RISCV64.requirements
      pure (req.image, Libp2p.YamuxHeader.RISCV64.sites.map (fun s => row s.offset s.encoding.width))
    | ["x86_64"] =>
      let req := Libp2p.YamuxHeader.X86_64.requirements
      let decoded ← (Libp2p.YamuxHeader.X86_64.offsets.zip Libp2p.YamuxHeader.X86_64.instructions).mapM
        fun (offset, inst) => do
          let some asm := instructionText inst
            | throw (IO.userError s!"unrecognized x86-64 model instruction at {offset}")
          pure (row offset inst.len (some asm))
      pure (req.image, decoded)
    | _ => throw (IO.userError "usage: ExportYamuxHeader ISA")
  IO.println (Json.mkObj [("bytes", toJson (bytes.map UInt8.toNat)), ("sites", toJson sites)]).compress
