import Reference.MplexEmit
import Proofs.OnStreamCloseARM64Steps
import Models.MplexEmitARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.MplexEmit.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp-208) 0 ∧ write (s.sp-208) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 3 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 4 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 5 => s.spAligned = true ∧ write s.sp 64 ∧ write s.sp 72
  | 6 => s.spAligned = true ∧ write s.sp 80 ∧ write s.sp 88
  | 9 => read (r64 s .x1) 8 8
  | 10 => read (r64 s .x1) 16 8 ∧ read (r64 s .x1) 24 8
  | 15 => read (r64 s .x20) 24 8
  | 16 => read (r64 s .x20) 16 8
  | 35 => s.spAligned = true
  | 39 => s.mem.canWrite (r64 s .x14 + r64 s .x26) 1 = true
  | 44 => read (r64 s .x20) 88 8
  | 52 => read (r64 s .x9) 8 8
  | 53 => read (r64 s .x9) 16 8
  | 81 => s.spAligned = true ∧ write s.sp 128 ∧ write s.sp 136
  | 82 => s.spAligned = true ∧ write s.sp 192
  | 83 => s.spAligned = true
  | 84 => s.spAligned = true
  | 86 => s.spAligned = true ∧ read s.sp 192 8
  | 87 => s.spAligned = true ∧ read s.sp 144 8
  | 88 => s.spAligned = true
  | 89 => s.mem.canRead (r64 s .x3) 1 = true
  | 90 => s.mem.canWrite (r64 s .x0) 1 = true
  | 93 => s.spAligned = true ∧ read s.sp 168 8
  | 94 => s.spAligned = true
  | 95 => s.mem.canRead (r64 s .x3) 1 = true
  | 96 => s.mem.canWrite (r64 s .x0) 1 = true
  | 107 => s.spAligned = true
  | 109 => s.mem.canRead (r64 s .x14 + r64 s .x26) 1 = true
  | 110 => s.mem.canWrite (r64 s .x21) 1 = true
  | 117 => read (r64 s .x0) 88 8
  | 120 => s.spAligned = true ∧ write s.sp 128 ∧ write s.sp 136
  | 121 => s.spAligned = true ∧ write s.sp 144 ∧ write s.sp 152
  | 124 => s.spAligned = true
  | 126 => s.spAligned = true ∧ read s.sp 136 8
  | 131 => write (r64 s .x20) 24
  | 133 => write (r64 s .x28) 0
  | 135 => s.spAligned = true ∧ read s.sp 80 8 ∧ read s.sp 88 8
  | 136 => s.spAligned = true ∧ read s.sp 64 8 ∧ read s.sp 72 8
  | 137 => s.spAligned = true ∧ read s.sp 48 8 ∧ read s.sp 56 8
  | 138 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 139 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 140 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let f := s.sp - 208
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => (s.setMem ((s.mem.write64 (address s.sp 16) (r64 s .x19)).write64 (address s.sp 24) (r64 s .x20))).setPC next
  | 3 => (s.setMem ((s.mem.write64 (address s.sp 32) (r64 s .x21)).write64 (address s.sp 40) (r64 s .x22))).setPC next
  | 4 => (s.setMem ((s.mem.write64 (address s.sp 48) (r64 s .x23)).write64 (address s.sp 56) (r64 s .x24))).setPC next
  | 5 => (s.setMem ((s.mem.write64 (address s.sp 64) (r64 s .x25)).write64 (address s.sp 72) (r64 s .x26))).setPC next
  | 6 => (s.setMem ((s.mem.write64 (address s.sp 80) (r64 s .x27)).write64 (address s.sp 88) (r64 s .x28))).setPC next
  | 7 => write .x27 (r64 s .x0)
  | 8 => write .x28 (r64 s .x3)
  | 9 => load .x20 (r64 s .x1) 8
  | 10 => ((s.writeReg64 .x19 (s.mem.read64 (address (r64 s .x1) 16))).writeReg64 .x22 (s.mem.read64 (address (r64 s .x1) 24))).setPC next
  | 11 => write .x20 (r64 s .x27 + r64 s .x20)
  | 12 => write .x19 (r64 s .x2 + r64 s .x19)
  | 13 => write .x21 (r64 s .x19)
  | 14 => write .x22 (r64 s .x19 + r64 s .x22)
  | 15 => load .x23 (r64 s .x20) 24
  | 16 => load .x24 (r64 s .x20) 16
  | 17 => (s.setPState (logic (r64 s .x23 &&& 0x20))).setPC next
  | 18 => if s.pstate.z then s.setPC (base+104) else s.setPC next
  | 19 => write .x9 (r64 s .x22 - r64 s .x21)
  | 20 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (0x10))).setPC next
  | 21 => if !s.pstate.c then s.setPC (base+524) else s.setPC next
  | 22 => write .x25 (r64 s .x23 &&& 0x1)
  | 23 => write .x25 (r64 s .x25 + 0x5)
  | 24 => write .x26 (0x0)
  | 25 => s.setPC (base+308)
  | 26 => (s.setPState (logic (r64 s .x23 &&& 0x2))).setPC next
  | 27 => if s.pstate.z then s.setPC (base+176) else s.setPC next
  | 28 => write .x9 (r64 s .x22 - r64 s .x21)
  | 29 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (0x30))).setPC next
  | 30 => if !s.pstate.c then s.setPC (base+524) else s.setPC next
  | 31 => write .x25 (0x0)
  | 32 => write .x26 (0x0)
  | 33 => write .x9 (r64 s .x24)
  | 34 => write .x12 (0xa)
  | 35 => write .x14 (s.sp + 0x60)
  | 36 => write .x11 (r64 s .x9 / r64 s .x12)
  | 37 => write .x13 (r64 s .x9 - r64 s .x11 * r64 s .x12)
  | 38 => write .x13 (r64 s .x13 + 0x30)
  | 39 => (s.setMem (s.mem.write8 (r64 s .x14 + r64 s .x26) ((r64 s .x13).setWidth 8))).setPC next
  | 40 => write .x26 (r64 s .x26 + 0x1)
  | 41 => write .x9 (r64 s .x11)
  | 42 => if r64 s .x9 ≠ 0 then s.setPC (base+144) else s.setPC next
  | 43 => s.setPC (base+308)
  | 44 => load .x9 (r64 s .x20) 88
  | 45 => (s.setPState ((AddWithCarry64 (r64 s .x9) 0x1 false).2)).setPC next
  | 46 => if s.pstate.z then s.setPC (base+240) else s.setPC next
  | 47 => write .x11 (r64 s .x22 - r64 s .x21)
  | 48 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x11) (0x11))).setPC next
  | 49 => if !s.pstate.c then s.setPC (base+524) else s.setPC next
  | 50 => write .x11 (r64 s .x11 - 0x10)
  | 51 => write .x9 (r64 s .x27 + r64 s .x9)
  | 52 => load .x10 (r64 s .x9) 8
  | 53 => load .x12 (r64 s .x9) 16
  | 54 => write .x26 (r64 s .x10 - r64 s .x12)
  | 55 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x26) (r64 s .x11))).setPC next
  | 56 => write .x26 (if !s.pstate.c then r64 s .x26 else r64 s .x11)
  | 57 => write .x25 (r64 s .x23 &&& 0x1)
  | 58 => write .x25 (r64 s .x25 + 0x1)
  | 59 => s.setPC (base+308)
  | 60 => (s.setPState (logic (r64 s .x23 &&& 0x8))).setPC next
  | 61 => if s.pstate.z then s.setPC (base+284) else s.setPC next
  | 62 => (s.setPState (logic (r64 s .x23 &&& 0x10))).setPC next
  | 63 => if !s.pstate.z then s.setPC (base+284) else s.setPC next
  | 64 => write .x9 (r64 s .x22 - r64 s .x21)
  | 65 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (0x10))).setPC next
  | 66 => if !s.pstate.c then s.setPC (base+524) else s.setPC next
  | 67 => write .x25 (r64 s .x23 &&& 0x1)
  | 68 => write .x25 (r64 s .x25 + 0x3)
  | 69 => write .x26 (0x0)
  | 70 => s.setPC (base+308)
  | 71 => write .x9 (r64 s .x23 &&& 0x40)
  | 72 => if r64 s .x9 = 0 then s.setPC (base+524) else s.setPC next
  | 73 => (s.setPState (logic (r64 s .x23 &&& 0x10))).setPC next
  | 74 => if s.pstate.z then s.setPC (base+524) else s.setPC next
  | 75 => write .x23 (r64 s .x23 ||| 0x100)
  | 76 => s.setPC (base+524)
  | 77 => write .x1 (r64 s .x24 <<< (3 : Nat))
  | 78 => write .x1 (r64 s .x1 ||| r64 s .x25)
  | 79 => write .x2 (r64 s .x26)
  | 80 => write .x0 (r64 s .x21)
  | 81 => (s.setMem ((s.mem.write64 (address s.sp 128) (r64 s .x1)).write64 (address s.sp 136) (r64 s .x2))).setPC next
  | 82 => store s.sp 192 .x0
  | 83 => write .x0 (s.sp + 0x80)
  | 84 => write .x1 (s.sp + 0x90)
  | 85 => (s.writeReg64 .lr next).setPC (base-1056)
  | 86 => load .x0 s.sp 192
  | 87 => load .x1 s.sp 144
  | 88 => write .x3 (s.sp + 0x98)
  | 89 => ((s.writeReg64 .x3 (r64 s .x3+1)).writeReg64 .x2 ((s.mem.read8 (r64 s .x3)).setWidth 64)).setPC next
  | 90 => ((s.setMem (s.mem.write8 (r64 s .x0) ((r64 s .x2).setWidth 8))).writeReg64 .x0 ((r64 s .x0)+1)).setPC next
  | 91 => ((s.setPState (VarintLength.ARM64.compareFlags (r64 s .x1) (0x1))).writeReg64 .x1 (r64 s .x1 - 0x1)).setPC next
  | 92 => if !s.pstate.z then s.setPC (base+356) else s.setPC next
  | 93 => load .x1 s.sp 168
  | 94 => write .x3 (s.sp + 0xb0)
  | 95 => ((s.writeReg64 .x3 (r64 s .x3+1)).writeReg64 .x2 ((s.mem.read8 (r64 s .x3)).setWidth 64)).setPC next
  | 96 => ((s.setMem (s.mem.write8 (r64 s .x0) ((r64 s .x2).setWidth 8))).writeReg64 .x0 ((r64 s .x0)+1)).setPC next
  | 97 => ((s.setPState (VarintLength.ARM64.compareFlags (r64 s .x1) (0x1))).writeReg64 .x1 (r64 s .x1 - 0x1)).setPC next
  | 98 => if !s.pstate.z then s.setPC (base+380) else s.setPC next
  | 99 => write .x21 (r64 s .x0)
  | 100 => if r64 s .x25 = 0 then s.setPC (base+428) else s.setPC next
  | 101 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x25) (0x3))).setPC next
  | 102 => if !s.pstate.c then s.setPC (base+456) else s.setPC next
  | 103 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x25) (0x5))).setPC next
  | 104 => if !s.pstate.c then s.setPC (base+516) else s.setPC next
  | 105 => write .x23 (r64 s .x23 ||| 0x100)
  | 106 => s.setPC (base+524)
  | 107 => write .x14 (s.sp + 0x60)
  | 108 => write .x26 (r64 s .x26 - 0x1)
  | 109 => (s.writeReg64 .x9 ((s.mem.read8 (r64 s .x14 + r64 s .x26)).setWidth 64)).setPC next
  | 110 => ((s.setMem (s.mem.write8 (r64 s .x21) ((r64 s .x9).setWidth 8))).writeReg64 .x21 ((r64 s .x21)+1)).setPC next
  | 111 => if r64 s .x26 ≠ 0 then s.setPC (base+432) else s.setPC next
  | 112 => write .x23 (r64 s .x23 &&& 0xfffffffffffffffd)
  | 113 => s.setPC (base+176)
  | 114 => write .x0 (r64 s .x20)
  | 115 => write .x1 (r64 s .x21)
  | 116 => write .x2 (r64 s .x26)
  | 117 => load .x3 (r64 s .x0) 88
  | 118 => write .x0 (r64 s .x0 - r64 s .x27)
  | 119 => write .x4 (r64 s .x1 &&& 0x7)
  | 120 => (s.setMem ((s.mem.write64 (address s.sp 128) (r64 s .x3)).write64 (address s.sp 136) (r64 s .x2))).setPC next
  | 121 => (s.setMem ((s.mem.write64 (address s.sp 144) (r64 s .x0)).write64 (address s.sp 152) (r64 s .x4))).setPC next
  | 122 => write .x2 (r64 s .x1 &&& 0xfffffffffffffff8)
  | 123 => write .x0 (r64 s .x27)
  | 124 => write .x1 (s.sp + 0x80)
  | 125 => (s.writeReg64 .lr next).setPC (base-1008)
  | 126 => load .x0 s.sp 136
  | 127 => write .x21 (r64 s .x21 + r64 s .x0)
  | 128 => s.setPC (base+176)
  | 129 => write .x23 (r64 s .x23 ||| 0x10)
  | 130 => s.setPC (base+284)
  | 131 => store (r64 s .x20) 24 .x23
  | 132 => write .x9 (r64 s .x21 - r64 s .x19)
  | 133 => store (r64 s .x28) 0 .x9
  | 134 => write .x0 (0x0)
  | 135 => ((s.writeReg64 .x27 (s.mem.read64 (address s.sp 80))).writeReg64 .x28 (s.mem.read64 (address s.sp 88))).setPC next
  | 136 => ((s.writeReg64 .x25 (s.mem.read64 (address s.sp 64))).writeReg64 .x26 (s.mem.read64 (address s.sp 72))).setPC next
  | 137 => ((s.writeReg64 .x23 (s.mem.read64 (address s.sp 48))).writeReg64 .x24 (s.mem.read64 (address s.sp 56))).setPC next
  | 138 => ((s.writeReg64 .x21 (s.mem.read64 (address s.sp 32))).writeReg64 .x22 (s.mem.read64 (address s.sp 40))).setPC next
  | 139 => ((s.writeReg64 .x19 (s.mem.read64 (address s.sp 16))).writeReg64 .x20 (s.mem.read64 (address s.sp 24))).setPC next
  | 140 =>
    let restored := (s.writeReg64 .sp (address s.sp 208)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 141 => s.setPC (r64 s .lr)
  | _ => s


end Libp2p.MplexEmit.ARM64
