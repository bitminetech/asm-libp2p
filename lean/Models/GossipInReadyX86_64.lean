import Models.StreamIndexX86_64
import Models.PeerAtX86_64
import Reference.GossipInReady

namespace Libp2p.GossipInReady.X86_64

open X86

def streamEntry (base : Val) : Val := base - 24208
def peerEntry (base : Val) : Val := base - 9776
def streamResume (base : Val) : Val := base + 23
def peerResume (base : Val) : Val := base + 60

def stack (disp : Int := 0) : Operand := .mem {base := some .rsp, disp}

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x83, 0xec, 0x28], ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩),
   ([0x48, 0x89, 0x3c, 0x24], ⟨.mov .q (stack 0) (.reg .rdi), 4⟩),
   ([0x48, 0x89, 0x74, 0x24, 0x08], ⟨.mov .q (stack 8) (.reg .rsi), 5⟩),
   ([0x48, 0x8d, 0x54, 0x24, 0x10], ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩),
   ([0xe8, 0x59, 0xa1, 0xff, 0xff], ⟨.call (.rel (-24231)), 5⟩),
   ([0x48, 0x8b, 0x3c, 0x24], ⟨.mov .q (.reg .rdi) (stack 0), 4⟩),
   ([0x48, 0x8b, 0x44, 0x24, 0x08], ⟨.mov .q (.reg .rax) (stack 8), 5⟩),
   ([0x48, 0x8b, 0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rax}), 3⟩),
   ([0x48, 0x8b, 0x44, 0x07, 0x38], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rax, disp := 56}), 5⟩),
   ([0x48, 0x89, 0x44, 0x24, 0x18], ⟨.mov .q (stack 24) (.reg .rax), 5⟩),
   ([0x48, 0x8d, 0x74, 0x24, 0x18], ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩),
   ([0x48, 0x8d, 0x54, 0x24, 0x20], ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩),
   ([0xe8, 0x94, 0xd9, 0xff, 0xff], ⟨.call (.rel (-9836)), 5⟩),
   ([0x48, 0x8b, 0x44, 0x24, 0x20], ⟨.mov .q (.reg .rax) (stack 32), 5⟩),
   ([0x48, 0x03, 0x04, 0x24], ⟨.bin .add .q (.reg .rax) (stack 0), 4⟩),
   ([0x48, 0x8b, 0x4c, 0x24, 0x10], ⟨.mov .q (.reg .rcx) (stack 16), 5⟩),
   ([0x48, 0x89, 0x48, 0x58], ⟨.mov .q (.mem {base := some .rax, disp := 88}) (.reg .rcx), 4⟩),
   ([0x48, 0x83, 0x60, 0x48, 0x8f], ⟨.bin .and .q (.mem {base := some .rax, disp := 72}) (.imm (-113)), 5⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x83, 0xc4, 0x28], ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat :=
  [0, 4, 8, 13, 18, 23, 27, 32, 35, 40, 45, 50, 55, 60, 65, 69, 74, 78, 83, 85, 89]

def instructions : List Instr := sites.map Prod.snd

def image : List UInt8 := sites.flatMap Prod.fst

def decode (bytes : List UInt8) : Option Instr :=
  (sites.find? fun row => bytes.take row.1.length == row.1).map Prod.snd

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def HasImage (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 21)
    (loaded : HasImage base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    fetch base s = some instructions[i.val]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have oi : i.val < offsets.length := i.isLt
  have ii : i.val < instructions.length := i.isLt
  have member : offsets[i.val] ∈ offsets := List.getElem_mem oi
  have byteOffset : (s.rip - base).toNat = offsets[i.val] := by
    simp only [getElem!_pos, oi] at pc
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (inside _ member)
  have decoded := congrArg (fun is : List (Option Instr) => is[i.val]?) image_decode
  simp only [List.getElem?_map, List.getElem?_eq_getElem oi, List.getElem?_eq_getElem ii,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa only [getElem!_pos, ii] using Option.some.inj decoded

theorem stream_target (base : Val) : streamResume base + (-24231#64) = streamEntry base := by
  unfold streamResume streamEntry
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem peer_target (base : Val) : peerResume base + (-9836#64) = peerEntry base := by
  unfold peerResume peerEntry
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Libp2p.GossipInReady.X86_64
