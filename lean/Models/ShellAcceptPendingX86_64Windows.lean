import X86.Semantics
import Reference.ShellAcceptPending
import Proofs.Baseline

namespace Libp2p.ShellAcceptPending.X86_64.Windows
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
   ([0x48,0x8b,0x45,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}),4⟩),
   ([0x48,0x2b,0x45,0x08], ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rbp, disp := 8}),4⟩),
   ([0x48,0x2b,0x45,0x10], ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rbp, disp := 16}),4⟩),
   ([0x48,0x83,0xf8,0x38], ⟨.bin .cmp .q (.reg .rax) (.imm 56),4⟩),
   ([0x0f,0x82,0xe3,0x00,0x00,0x00], ⟨.jcc .b 227,6⟩),
   ([0x4c,0x8b,0x75,0x08], ⟨.mov .q (.reg .r14) (.mem {base := some .rbp, disp := 8}),4⟩),
   ([0x4c,0x03,0x75,0x10], ⟨.bin .add .q (.reg .r14) (.mem {base := some .rbp, disp := 16}),4⟩),
   ([0x49,0x01,0xee], ⟨.bin .add .q (.reg .r14) (.reg .rbp),3⟩),
   ([0x4c,0x8d,0xab,0x88,0x00,0x00,0x00], ⟨.lea .q .r13 {base := some .rbx, disp := 136},7⟩),
   ([0x41,0xbf,0x10,0x00,0x00,0x00], ⟨.mov .d (.reg .r15) (.imm 16),6⟩),
   ([0x49,0x8b,0x45,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r13}),4⟩),
   ([0x48,0x83,0xf8,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-1)),4⟩),
   ([0x74,0x0f], ⟨.jcc .e 15,2⟩),
   ([0x49,0x83,0xc5,0x08], ⟨.bin .add .q (.reg .r13) (.imm 8),4⟩),
   ([0x49,0x83,0xef,0x01], ⟨.bin .sub .q (.reg .r15) (.imm 1),4⟩),
   ([0x75,0xec], ⟨.jcc .ne (-20),2⟩),
   ([0xe9,0xb2,0x00,0x00,0x00], ⟨.jmp (.rel 178),5⟩),
   ([0x48,0xc7,0x84,0x24,0xb0,0x00,0x00,0x00,0x80,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 176}) (.imm 128),12⟩),
   ([0x4c,0x89,0xa4,0x24,0xb8,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 184}) (.reg .r12),8⟩),
   ([0x48,0x8d,0xbc,0x24,0xb8,0x00,0x00,0x00], ⟨.lea .q .rdi {base := some .rsp, disp := 184},8⟩),
   ([0x48,0x8d,0x74,0x24,0x30], ⟨.lea .q .rsi {base := some .rsp, disp := 48},5⟩),
   ([0x48,0x8d,0x94,0x24,0xb0,0x00,0x00,0x00], ⟨.lea .q .rdx {base := some .rsp, disp := 176},8⟩),
   ([0xe8,0x31,0xe8,0xff,0xff], ⟨.call (.rel (-6095)),5⟩),
   ([0x48,0x8b,0x84,0x24,0xb8,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 184}),8⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x78,0x77], ⟨.jcc .s 119,2⟩),
   ([0x49,0x89,0xc7], ⟨.mov .q (.reg .r15) (.reg .rax),3⟩),
   ([0x48,0xc7,0x84,0x24,0xc8,0x00,0x00,0x00,0x01,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 200}) (.imm 1),12⟩),
   ([0x4c,0x89,0xf9], ⟨.mov .q (.reg .rcx) (.reg .r15),3⟩),
   ([0xba,0x06,0x00,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 6),5⟩),
   ([0x41,0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .r8) (.imm 1),6⟩),
   ([0x4c,0x8d,0x8c,0x24,0xc8,0x00,0x00,0x00], ⟨.lea .q .r9 {base := some .rsp, disp := 200},8⟩),
   ([0x48,0xc7,0x44,0x24,0x20,0x04,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 4),9⟩),
   ([0xe8,0xd1,0x8c,0x03,0x00], ⟨.call (.rel 232657),5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x49,0x89,0x46,0x18], ⟨.mov .q (.mem {base := some .r14, disp := 24}) (.reg .rax),4⟩),
   ([0x49,0x89,0x46,0x20], ⟨.mov .q (.mem {base := some .r14, disp := 32}) (.reg .rax),4⟩),
   ([0x49,0x89,0x46,0x28], ⟨.mov .q (.mem {base := some .r14, disp := 40}) (.reg .rax),4⟩),
   ([0x49,0x89,0x46,0x30], ⟨.mov .q (.mem {base := some .r14, disp := 48}) (.reg .rax),4⟩),
   ([0x48,0x8d,0x7c,0x24,0x30], ⟨.lea .q .rdi {base := some .rsp, disp := 48},5⟩),
   ([0x48,0x8d,0xb4,0x24,0xb0,0x00,0x00,0x00], ⟨.lea .q .rsi {base := some .rsp, disp := 176},8⟩),
   ([0x49,0x8d,0x56,0x18], ⟨.lea .q .rdx {base := some .r14, disp := 24},4⟩),
   ([0xe8,0xc9,0xe9,0xff,0xff], ⟨.call (.rel (-5687)),5⟩),
   ([0x4d,0x89,0x7d,0x00], ⟨.mov .q (.mem {base := some .r13}) (.reg .r15),4⟩),
   ([0x49,0xc7,0x06,0x38,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r14}) (.imm 56),7⟩),
   ([0x49,0xc7,0x46,0x08,0x01,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 1),8⟩),
   ([0x4d,0x89,0x7e,0x10], ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r15),4⟩),
   ([0x48,0x83,0x45,0x10,0x38], ⟨.bin .add .q (.mem {base := some .rbp, disp := 16}) (.imm 56),5⟩),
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
def offsets : List Nat := [0,1,2,4,6,8,10,17,20,23,26,30,34,38,42,48,52,56,59,66,72,76,80,82,86,90,92,97,109,117,125,130,138,143,151,154,156,159,171,174,179,185,193,202,207,209,213,217,221,225,230,238,242,247,251,258,266,270,275,277,284,286,288,290,292,293,294]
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

end Libp2p.ShellAcceptPending.X86_64.Windows
