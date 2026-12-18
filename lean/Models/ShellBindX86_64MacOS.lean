import X86.Semantics
import Reference.ShellBind
import Proofs.Baseline

namespace Libp2p.ShellBind.X86_64.MacOS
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
   ([0x49,0x89,0xd4], ⟨.mov .q (.reg .r12) (.reg .rdx),3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x49,0x89,0x04,0x24], ⟨.mov .q (.mem {base := some .r12}) (.reg .rax),4⟩),
   ([0x49,0x89,0x44,0x24,0x08], ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax),5⟩),
   ([0x49,0x89,0x44,0x24,0x10], ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax),5⟩),
   ([0x49,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax),5⟩),
   ([0x49,0x89,0x44,0x24,0x20], ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.reg .rax),5⟩),
   ([0x49,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .r12, disp := 40}) (.reg .rax),5⟩),
   ([0x41,0xbf,0x16,0x00,0x00,0x00], ⟨.mov .d (.reg .r15) (.imm 22),6⟩),
   ([0x48,0x83,0x7b,0x60,0x04], ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 96}) (.imm 4),5⟩),
   ([0x0f,0x83,0x7c,0x01,0x00,0x00], ⟨.jcc .ae 380,6⟩),
   ([0xbf,0x02,0x00,0x00,0x00], ⟨.mov .d (.reg .rdi) (.imm 2),5⟩),
   ([0x48,0x83,0x7d,0x00,0x06], ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6),5⟩),
   ([0x75,0x05], ⟨.jcc .ne 5,2⟩),
   ([0xbf,0x1e,0x00,0x00,0x00], ⟨.mov .d (.reg .rdi) (.imm 30),5⟩),
   ([0x49,0x89,0xfd], ⟨.mov .q (.reg .r13) (.reg .rdi),3⟩),
   ([0x48,0x89,0x7c,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi),5⟩),
   ([0x48,0xc7,0x44,0x24,0x38,0x04,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 4),9⟩),
   ([0x48,0xc7,0x44,0x24,0x40,0x04,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 4),9⟩),
   ([0x48,0xc7,0x44,0x24,0x48,0x02,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 2),9⟩),
   ([0x48,0xc7,0x44,0x24,0x50,0x01,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 1),9⟩),
   ([0x48,0x8d,0x7c,0x24,0x30], ⟨.lea .q .rdi {base := some .rsp, disp := 48},5⟩),
   ([0xe8,0x5f,0xf6,0xff,0xff], ⟨.call (.rel (-2465)),5⟩),
   ([0x48,0x8b,0x44,0x24,0x30], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}),5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x0f,0x88,0x0f,0x01,0x00,0x00], ⟨.jcc .s 271,6⟩),
   ([0x49,0x89,0xc6], ⟨.mov .q (.reg .r14) (.reg .rax),3⟩),
   ([0x49,0x83,0xfd,0x1e], ⟨.bin .cmp .q (.reg .r13) (.imm 30),4⟩),
   ([0x75,0x2c], ⟨.jcc .ne 44,2⟩),
   ([0x48,0xc7,0x84,0x24,0xc8,0x00,0x00,0x00,0x01,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 200}) (.imm 1),12⟩),
   ([0x4c,0x89,0xf7], ⟨.mov .q (.reg .rdi) (.reg .r14),3⟩),
   ([0xbe,0x29,0x00,0x00,0x00], ⟨.mov .d (.reg .rsi) (.imm 41),5⟩),
   ([0xba,0x1b,0x00,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 27),5⟩),
   ([0x48,0x8d,0x8c,0x24,0xc8,0x00,0x00,0x00], ⟨.lea .q .rcx {base := some .rsp, disp := 200},8⟩),
   ([0x41,0xb8,0x04,0x00,0x00,0x00], ⟨.mov .d (.reg .r8) (.imm 4),6⟩),
   ([0xe8,0x0a,0x01,0x00,0x00], ⟨.call (.rel 266),5⟩),
   ([0x48,0xc7,0x84,0x24,0xc8,0x00,0x00,0x00,0x00,0x00,0x40,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 200}) (.imm 4194304),12⟩),
   ([0x4c,0x89,0xf7], ⟨.mov .q (.reg .rdi) (.reg .r14),3⟩),
   ([0xbe,0xff,0xff,0x00,0x00], ⟨.mov .d (.reg .rsi) (.imm 65535),5⟩),
   ([0xba,0x02,0x10,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 4098),5⟩),
   ([0x48,0x8d,0x8c,0x24,0xc8,0x00,0x00,0x00], ⟨.lea .q .rcx {base := some .rsp, disp := 200},8⟩),
   ([0x41,0xb8,0x04,0x00,0x00,0x00], ⟨.mov .d (.reg .r8) (.imm 4),6⟩),
   ([0xe8,0xde,0x00,0x00,0x00], ⟨.call (.rel 222),5⟩),
   ([0x48,0xc7,0x84,0x24,0xc8,0x00,0x00,0x00,0x00,0x00,0x40,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 200}) (.imm 4194304),12⟩),
   ([0x4c,0x89,0xf7], ⟨.mov .q (.reg .rdi) (.reg .r14),3⟩),
   ([0xbe,0xff,0xff,0x00,0x00], ⟨.mov .d (.reg .rsi) (.imm 65535),5⟩),
   ([0xba,0x01,0x10,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 4097),5⟩),
   ([0x48,0x8d,0x8c,0x24,0xc8,0x00,0x00,0x00], ⟨.lea .q .rcx {base := some .rsp, disp := 200},8⟩),
   ([0x41,0xb8,0x04,0x00,0x00,0x00], ⟨.mov .d (.reg .r8) (.imm 4),6⟩),
   ([0xe8,0xb2,0x00,0x00,0x00], ⟨.call (.rel 178),5⟩),
   ([0x48,0x89,0xef], ⟨.mov .q (.reg .rdi) (.reg .rbp),3⟩),
   ([0x48,0x8d,0x74,0x24,0x30], ⟨.lea .q .rsi {base := some .rsp, disp := 48},5⟩),
   ([0x48,0x8d,0x94,0x24,0xb0,0x00,0x00,0x00], ⟨.lea .q .rdx {base := some .rsp, disp := 176},8⟩),
   ([0xe8,0x2f,0xf6,0xff,0xff], ⟨.call (.rel (-2513)),5⟩),
   ([0x4c,0x89,0xf7], ⟨.mov .q (.reg .rdi) (.reg .r14),3⟩),
   ([0x48,0x8d,0x74,0x24,0x30], ⟨.lea .q .rsi {base := some .rsp, disp := 48},5⟩),
   ([0x48,0x8b,0x94,0x24,0xb0,0x00,0x00,0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 176}),8⟩),
   ([0xe8,0x8d,0x00,0x00,0x00], ⟨.call (.rel 141),5⟩),
   ([0x85,0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩),
   ([0x75,0x5c], ⟨.jcc .ne 92,2⟩),
   ([0x48,0xc7,0x84,0x24,0xb0,0x00,0x00,0x00,0x80,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 176}) (.imm 128),12⟩),
   ([0x4c,0x89,0xf7], ⟨.mov .q (.reg .rdi) (.reg .r14),3⟩),
   ([0x48,0x8d,0x74,0x24,0x30], ⟨.lea .q .rsi {base := some .rsp, disp := 48},5⟩),
   ([0x48,0x8d,0x94,0x24,0xb0,0x00,0x00,0x00], ⟨.lea .q .rdx {base := some .rsp, disp := 176},8⟩),
   ([0xe8,0x6d,0x00,0x00,0x00], ⟨.call (.rel 109),5⟩),
   ([0x85,0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩),
   ([0x75,0x37], ⟨.jcc .ne 55,2⟩),
   ([0x48,0x8d,0x7c,0x24,0x30], ⟨.lea .q .rdi {base := some .rsp, disp := 48},5⟩),
   ([0x48,0x8d,0xb4,0x24,0xb0,0x00,0x00,0x00], ⟨.lea .q .rsi {base := some .rsp, disp := 176},8⟩),
   ([0x49,0x8d,0x54,0x24,0x10], ⟨.lea .q .rdx {base := some .r12, disp := 16},5⟩),
   ([0xe8,0x4a,0xf6,0xff,0xff], ⟨.call (.rel (-2486)),5⟩),
   ([0x48,0x8b,0x43,0x60], ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 96}),4⟩),
   ([0x49,0x89,0x44,0x24,0x08], ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax),5⟩),
   ([0x4c,0x89,0x74,0xc3,0x68], ⟨.mov .q (.mem {base := some .rbx, index := some .rax, scale := .s8, disp := 104}) (.reg .r14),5⟩),
   ([0x48,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩),
   ([0x48,0x89,0x43,0x60], ⟨.mov .q (.mem {base := some .rbx, disp := 96}) (.reg .rax),4⟩),
   ([0xeb,0x1c], ⟨.jmp (.rel 28),2⟩),
   ([0x48,0xf7,0xd8], ⟨.un .neg .q (.reg .rax),3⟩),
   ([0x49,0x89,0xc7], ⟨.mov .q (.reg .r15) (.reg .rax),3⟩),
   ([0xeb,0x10], ⟨.jmp (.rel 16),2⟩),
   ([0xe8,0x32,0x00,0x00,0x00], ⟨.call (.rel 50),5⟩),
   ([0x44,0x8b,0x38], ⟨.mov .d (.reg .r15) (.mem {base := some .rax}),3⟩),
   ([0x4c,0x89,0xf7], ⟨.mov .q (.reg .rdi) (.reg .r14),3⟩),
   ([0xe8,0x2c,0x00,0x00,0x00], ⟨.call (.rel 44),5⟩),
   ([0x4d,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .r12}) (.reg .r15),4⟩),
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
def offsets : List Nat := [0,1,2,4,6,8,10,17,20,23,26,28,32,37,42,47,52,57,63,68,74,79,84,86,91,94,99,108,117,126,135,140,145,150,153,159,162,166,168,180,183,188,193,201,207,212,224,227,232,237,245,251,256,268,271,276,281,289,295,300,303,308,316,321,324,329,337,342,344,346,358,361,366,374,379,381,383,388,396,401,406,410,415,420,424,428,430,433,436,438,443,446,449,454,458,460,467,469,471,473,475,476,477]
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

end Libp2p.ShellBind.X86_64.MacOS
