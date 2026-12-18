import X86.Semantics
import Reference.ShellUdpRead
import Proofs.Baseline

namespace Libp2p.ShellUdpRead.X86_64.Windows
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x53], ⟨.push .q (.reg .rbx),1⟩),
   ([0x55], ⟨.push .q (.reg .rbp),1⟩),
   ([0x41,0x54], ⟨.push .q (.reg .r12),2⟩),
   ([0x41,0x55], ⟨.push .q (.reg .r13),2⟩),
   ([0x41,0x56], ⟨.push .q (.reg .r14),2⟩),
   ([0x41,0x57], ⟨.push .q (.reg .r15),2⟩),
   ([0x48,0x81,0xec,0xf8,0x00,0x00,0x00], ⟨.bin .sub .q (.reg .rsp) (.imm 248),7⟩),
   ([0x48,0x89,0xfb], ⟨.mov .q (.reg .rbx) (.reg .rdi),3⟩),
   ([0x48,0x89,0xf5], ⟨.mov .q (.reg .rbp) (.reg .rsi),3⟩),
   ([0x4c,0x8b,0x22], ⟨.mov .q (.reg .r12) (.mem {base := some .rdx}),3⟩),
   ([0x4e,0x8b,0x6c,0xe3,0x68], ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, index := some .r12, scale := .s8, disp := 104}),5⟩),
   ([0x48,0x8b,0x45,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}),4⟩),
   ([0x48,0x2b,0x45,0x08], ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rbp, disp := 8}),4⟩),
   ([0x48,0x2b,0x45,0x10], ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rbp, disp := 16}),4⟩),
   ([0x48,0x3d,0x40,0x08,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 2112),6⟩),
   ([0x0f,0x82,0x90,0x00,0x00,0x00], ⟨.jcc .b 144,6⟩),
   ([0x4c,0x8b,0x75,0x08], ⟨.mov .q (.reg .r14) (.mem {base := some .rbp, disp := 8}),4⟩),
   ([0x4c,0x03,0x75,0x10], ⟨.bin .add .q (.reg .r14) (.mem {base := some .rbp, disp := 16}),4⟩),
   ([0x49,0x01,0xee], ⟨.bin .add .q (.reg .r14) (.reg .rbp),3⟩),
   ([0x48,0xc7,0x84,0x24,0xb0,0x00,0x00,0x00,0x80,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 176}) (.imm 128),12⟩),
   ([0x4c,0x89,0xe9], ⟨.mov .q (.reg .rcx) (.reg .r13),3⟩),
   ([0x49,0x8d,0x56,0x40], ⟨.lea .q .rdx {base := some .r14, disp := 64},4⟩),
   ([0x41,0xb8,0x00,0x08,0x00,0x00], ⟨.mov .d (.reg .r8) (.imm 2048),6⟩),
   ([0x45,0x31,0xc9], ⟨.bin .xor .d (.reg .r9) (.reg .r9),3⟩),
   ([0x48,0x8d,0x44,0x24,0x30], ⟨.lea .q .rax {base := some .rsp, disp := 48},5⟩),
   ([0x48,0x89,0x44,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax),5⟩),
   ([0x48,0x8d,0x84,0x24,0xb0,0x00,0x00,0x00], ⟨.lea .q .rax {base := some .rsp, disp := 176},8⟩),
   ([0x48,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax),5⟩),
   ([0xe8,0x56,0x97,0x03,0x00], ⟨.call (.rel 235350),5⟩),
   ([0x48,0x63,0xc0], ⟨.movx .sign .q .d .rax (.reg .rax),3⟩),
   ([0x48,0x3d,0x00,0x08,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 2048),6⟩),
   ([0x77,0x42], ⟨.jcc .a 66,2⟩),
   ([0x49,0x89,0xc7], ⟨.mov .q (.reg .r15) (.reg .rax),3⟩),
   ([0x48,0x8d,0x7c,0x24,0x30], ⟨.lea .q .rdi {base := some .rsp, disp := 48},5⟩),
   ([0x48,0x8d,0xb4,0x24,0xb0,0x00,0x00,0x00], ⟨.lea .q .rsi {base := some .rsp, disp := 176},8⟩),
   ([0x49,0x8d,0x56,0x18], ⟨.lea .q .rdx {base := some .r14, disp := 24},4⟩),
   ([0xe8,0x82,0xf4,0xff,0xff], ⟨.call (.rel (-2942)),5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x75,0x24], ⟨.jcc .ne 36,2⟩),
   ([0x49,0x8d,0x47,0x47], ⟨.lea .q .rax {base := some .r15, disp := 71},4⟩),
   ([0x48,0x83,0xe0,0xf8], ⟨.bin .and .q (.reg .rax) (.imm (-8)),4⟩),
   ([0x49,0x89,0x06], ⟨.mov .q (.mem {base := some .r14}) (.reg .rax),3⟩),
   ([0x49,0xc7,0x46,0x08,0x18,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 24),8⟩),
   ([0x4d,0x89,0x66,0x10], ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r12),4⟩),
   ([0x4d,0x89,0x7e,0x38], ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .r15),4⟩),
   ([0x48,0x01,0x45,0x10], ⟨.bin .add .q (.mem {base := some .rbp, disp := 16}) (.reg .rax),4⟩),
   ([0xe9,0x58,0xff,0xff,0xff], ⟨.jmp (.rel (-168)),5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x81,0xc4,0xf8,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rsp) (.imm 248),7⟩),
   ([0x41,0x5f], ⟨.pop .q (.reg .r15),2⟩),
   ([0x41,0x5e], ⟨.pop .q (.reg .r14),2⟩),
   ([0x41,0x5d], ⟨.pop .q (.reg .r13),2⟩),
   ([0x41,0x5c], ⟨.pop .q (.reg .r12),2⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp),1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx),1⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,1,2,4,6,8,10,17,20,23,26,31,35,39,43,49,55,59,63,66,78,81,85,91,94,99,104,112,117,122,125,131,133,136,141,149,153,158,161,163,167,171,174,182,186,190,194,199,201,208,210,212,214,216,217,218]
def instructions : List Instr := (sites).map Prod.snd

/-- Match only complete encodings in this program's scoped decode table. -/
def decode (bytes : List UInt8) : Option Instr :=
  ((sites).find? fun site => bytes.take site.1.length == site.1).map Prod.snd

theorem image_decode :
    (offsets).map (fun offset => decode ((image).drop offset)) = (instructions).map some := by
  decide +kernel

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range (image).length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem encoded_extents :
    ((offsets).zip (instructions)).map (fun site => site.1 + site.2.len) =
      (offsets).drop 1 ++ [(image).length] := by decide +kernel

theorem fetch_site (base : Val) (s : Cpu) (i : Nat) (endImage : i < (offsets).length)
    (loaded : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 (offsets)[i]) :
    fetch base s = some (instructions)[i]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have member : (offsets)[i] ∈ offsets := List.getElem_mem endImage
  have byteOffset : (s.rip - base).toNat = (offsets)[i] := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i]?) (image_decode)
  have fit : i < (instructions).length := endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

end Libp2p.ShellUdpRead.X86_64.Windows
