import X86.Semantics
import Reference.ShellFlush
import Proofs.Baseline

namespace Libp2p.ShellFlush.X86_64.Windows
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x53], ⟨.push .q (.reg .rbx),1⟩),
   ([0x55], ⟨.push .q (.reg .rbp),1⟩),
   ([0x41,0x54], ⟨.push .q (.reg .r12),2⟩),
   ([0x41,0x55], ⟨.push .q (.reg .r13),2⟩),
   ([0x41,0x56], ⟨.push .q (.reg .r14),2⟩),
   ([0x41,0x57], ⟨.push .q (.reg .r15),2⟩),
   ([0x48,0x83,0xec,0x68], ⟨.bin .sub .q (.reg .rsp) (.imm 104),4⟩),
   ([0x48,0x89,0xfb], ⟨.mov .q (.reg .rbx) (.reg .rdi),3⟩),
   ([0x48,0x89,0xf5], ⟨.mov .q (.reg .rbp) (.reg .rsi),3⟩),
   ([0x4c,0x8b,0x6b,0x18], ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, disp := 24}),4⟩),
   ([0x4d,0x85,0xed], ⟨.bin .test .q (.reg .r13) (.reg .r13),3⟩),
   ([0x0f,0x84,0xf6,0x00,0x00,0x00], ⟨.jcc .e 246,6⟩),
   ([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}),3⟩),
   ([0x48,0x2b,0x4e,0x08], ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}),4⟩),
   ([0x48,0x2b,0x4e,0x10], ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}),4⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1),5⟩),
   ([0x48,0x83,0xf9,0x40], ⟨.bin .cmp .q (.reg .rcx) (.imm 64),4⟩),
   ([0x0f,0x82,0xde,0x00,0x00,0x00], ⟨.jcc .b 222,6⟩),
   ([0x45,0x31,0xe4], ⟨.bin .xor .d (.reg .r12) (.reg .r12),3⟩),
   ([0x45,0x31,0xf6], ⟨.bin .xor .d (.reg .r14) (.reg .r14),3⟩),
   ([0x48,0x8b,0x0b], ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}),3⟩),
   ([0x4a,0x8d,0x54,0x23,0x20], ⟨.lea .q .rdx {base := some .rbx, index := some .r12, disp := 32},5⟩),
   ([0x4d,0x89,0xe8], ⟨.mov .q (.reg .r8) (.reg .r13),3⟩),
   ([0x4d,0x29,0xe0], ⟨.bin .sub .q (.reg .r8) (.reg .r12),3⟩),
   ([0x45,0x31,0xc9], ⟨.bin .xor .d (.reg .r9) (.reg .r9),3⟩),
   ([0xe8,0xb9,0x9e,0x03,0x00], ⟨.call (.rel 237241),5⟩),
   ([0x48,0x63,0xc0], ⟨.movx .sign .q .d .rax (.reg .rax),3⟩),
   ([0x48,0x83,0xf8,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-1)),4⟩),
   ([0x75,0x0a], ⟨.jcc .ne 10,2⟩),
   ([0xe8,0xbb,0x9d,0x03,0x00], ⟨.call (.rel 236987),5⟩),
   ([0x89,0xc0], ⟨.mov .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0xf7,0xd8], ⟨.un .neg .q (.reg .rax),3⟩),
   ([0x48,0x3d,0xcd,0xd8,0xff,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-10035)),6⟩),
   ([0x74,0x0f], ⟨.jcc .e 15,2⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x74,0x0a], ⟨.jcc .e 10,2⟩),
   ([0x78,0x7b], ⟨.jcc .s 123,2⟩),
   ([0x49,0x01,0xc4], ⟨.bin .add .q (.reg .r12) (.reg .rax),3⟩),
   ([0x4d,0x39,0xec], ⟨.bin .cmp .q (.reg .r12) (.reg .r13),3⟩),
   ([0x75,0xc0], ⟨.jcc .ne (-64),2⟩),
   ([0x4d,0x85,0xe4], ⟨.bin .test .q (.reg .r12) (.reg .r12),3⟩),
   ([0x0f,0x84,0x8d,0x00,0x00,0x00], ⟨.jcc .e 141,6⟩),
   ([0x48,0x8d,0x7c,0x24,0x30], ⟨.lea .q .rdi {base := some .rsp, disp := 48},5⟩),
   ([0x48,0xc7,0x07,0x01,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi}) (.imm 1),7⟩),
   ([0x48,0xc7,0x47,0x08,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm 0),8⟩),
   ([0x4c,0x89,0x6f,0x10], ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .r13),4⟩),
   ([0x4c,0x89,0x67,0x18], ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .r12),4⟩),
   ([0x48,0xc7,0x47,0x20,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.imm 0),8⟩),
   ([0x4d,0x29,0xe5], ⟨.bin .sub .q (.reg .r13) (.reg .r12),3⟩),
   ([0x4c,0x89,0x6f,0x28], ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .r13),4⟩),
   ([0x48,0x89,0xfe], ⟨.mov .q (.reg .rsi) (.reg .rdi),3⟩),
   ([0x48,0x8d,0x53,0x20], ⟨.lea .q .rdx {base := some .rbx, disp := 32},4⟩),
   ([0xe8,0x6f,0x00,0x00,0x00], ⟨.call (.rel 111),5⟩),
   ([0x4c,0x89,0x6b,0x18], ⟨.mov .q (.mem {base := some .rbx, disp := 24}) (.reg .r13),4⟩),
   ([0x48,0x89,0xef], ⟨.mov .q (.reg .rdi) (.reg .rbp),3⟩),
   ([0xbe,0x05,0x00,0x00,0x00], ⟨.mov .d (.reg .rsi) (.imm 5),5⟩),
   ([0x48,0x8b,0x53,0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 8}),4⟩),
   ([0x4c,0x89,0xe1], ⟨.mov .q (.reg .rcx) (.reg .r12),3⟩),
   ([0x48,0x89,0x74,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi),5⟩),
   ([0x48,0x89,0x54,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdx),5⟩),
   ([0x48,0x89,0x4c,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx),5⟩),
   ([0x48,0x8d,0x74,0x24,0x30], ⟨.lea .q .rsi {base := some .rsp, disp := 48},5⟩),
   ([0xe8,0x53,0xfe,0xff,0xff], ⟨.call (.rel (-429)),5⟩),
   ([0x4d,0x85,0xf6], ⟨.bin .test .q (.reg .r14) (.reg .r14),3⟩),
   ([0x74,0x25], ⟨.jcc .e 37,2⟩),
   ([0xeb,0x0b], ⟨.jmp (.rel 11),2⟩),
   ([0x48,0xf7,0xd8], ⟨.un .neg .q (.reg .rax),3⟩),
   ([0x49,0x89,0xc6], ⟨.mov .q (.reg .r14) (.reg .rax),3⟩),
   ([0x4d,0x85,0xe4], ⟨.bin .test .q (.reg .r12) (.reg .r12),3⟩),
   ([0x75,0xc6], ⟨.jcc .ne (-58),2⟩),
   ([0x48,0x89,0xdf], ⟨.mov .q (.reg .rdi) (.reg .rbx),3⟩),
   ([0x48,0x89,0xee], ⟨.mov .q (.reg .rsi) (.reg .rbp),3⟩),
   ([0x4c,0x89,0xf2], ⟨.mov .q (.reg .rdx) (.reg .r14),3⟩),
   ([0x48,0x89,0x54,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdx),5⟩),
   ([0x48,0x8d,0x54,0x24,0x30], ⟨.lea .q .rdx {base := some .rsp, disp := 48},5⟩),
   ([0xe8,0x79,0xfe,0xff,0xff], ⟨.call (.rel (-391)),5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x83,0xc4,0x68], ⟨.bin .add .q (.reg .rsp) (.imm 104),4⟩),
   ([0x41,0x5f], ⟨.pop .q (.reg .r15),2⟩),
   ([0x41,0x5e], ⟨.pop .q (.reg .r14),2⟩),
   ([0x41,0x5d], ⟨.pop .q (.reg .r13),2⟩),
   ([0x41,0x5c], ⟨.pop .q (.reg .r12),2⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp),1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx),1⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,1,2,4,6,8,10,14,17,20,24,27,33,36,40,44,49,53,59,62,65,68,73,76,79,82,87,90,94,96,101,103,106,112,114,117,119,121,124,127,129,132,138,143,150,158,162,166,174,177,181,184,188,193,197,200,205,209,212,217,222,227,232,237,240,242,244,247,250,253,255,258,261,264,269,274,279,281,285,287,289,291,293,294,295]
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

end Libp2p.ShellFlush.X86_64.Windows
