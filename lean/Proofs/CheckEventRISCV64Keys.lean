import Proofs.CheckEventRISCV64Progress

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

@[simp] theorem regs0 (c : Call) (t : Machine) :
    registers c t (.g0) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x11 = some (c.a.bound) ∧ t.regs.get? .x12 = some (c.a.state)) := rfl
@[simp] theorem pc0  :
    locate (.g0) = 2 := rfl
@[simp] theorem regs2 (c : Call) (t : Machine) :
    registers c t (.g2) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.extent)) := rfl
@[simp] theorem pc2  :
    locate (.g2) = 5 := rfl
@[simp] theorem regs4 (c : Call) (t : Machine) :
    registers c t (.g4) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc4  :
    locate (.g4) = 7 := rfl
@[simp] theorem regs5 (c : Call) (t : Machine) :
    registers c t (.g5) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc5  :
    locate (.g5) = 9 := rfl
@[simp] theorem regs7 (c : Call) (t : Machine) :
    registers c t (.g7) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc7  :
    locate (.g7) = 11 := rfl
@[simp] theorem regs9 (c : Call) (t : Machine) :
    registers c t (.g9) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc9  :
    locate (.g9) = 12 := rfl
@[simp] theorem regs10 (c : Call) (t : Machine) :
    registers c t (.g10) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc10  :
    locate (.g10) = 14 := rfl
@[simp] theorem regs11 (c : Call) (t : Machine) :
    registers c t (.g11) = (t.regs.get? .x10 = some (c.a.input)) := rfl
@[simp] theorem pc11  :
    locate (.g11) = 16 := rfl
@[simp] theorem regs13 (c : Call) (t : Machine) :
    registers c t (.g13) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc13  :
    locate (.g13) = 17 := rfl
@[simp] theorem regs14 (c : Call) (t : Machine) :
    registers c t (.g14) = (True) := rfl
@[simp] theorem pc14  :
    locate (.g14) = 19 := rfl
@[simp] theorem regs16 (c : Call) (t : Machine) :
    registers c t (.g16) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc16  :
    locate (.g16) = 20 := rfl
@[simp] theorem regs17 (c : Call) (t : Machine) :
    registers c t (.g17) = (t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc17  :
    locate (.g17) = 22 := rfl
@[simp] theorem regs18 (c : Call) (t : Machine) :
    registers c t (.g18) = (True) := rfl
@[simp] theorem pc18  :
    locate (.g18) = 24 := rfl
@[simp] theorem regs20 (c : Call) (t : Machine) :
    registers c t (.g20) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc20  :
    locate (.g20) = 25 := rfl
@[simp] theorem regs21 (c : Call) (t : Machine) :
    registers c t (.g21) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc21  :
    locate (.g21) = 27 := rfl
@[simp] theorem regs22 (c : Call) (t : Machine) :
    registers c t (.g22) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc22  :
    locate (.g22) = 29 := rfl
@[simp] theorem regs24 (c : Call) (t : Machine) :
    registers c t (.g24) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)) := rfl
@[simp] theorem pc24  :
    locate (.g24) = 34 := rfl
@[simp] theorem regs26 (c : Call) (t : Machine) :
    registers c t (.g26) = (True) := rfl
@[simp] theorem pc26  :
    locate (.g26) = 36 := rfl
@[simp] theorem regs28 (c : Call) (t : Machine) :
    registers c t (.g28) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc28  :
    locate (.g28) = 37 := rfl
@[simp] theorem regs29 (c : Call) (t : Machine) :
    registers c t (.g29) = (t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc29  :
    locate (.g29) = 39 := rfl
@[simp] theorem regs30 (c : Call) (t : Machine) :
    registers c t (.g30) = (True) := rfl
@[simp] theorem pc30  :
    locate (.g30) = 41 := rfl
@[simp] theorem regs32 (c : Call) (t : Machine) :
    registers c t (.g32) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc32  :
    locate (.g32) = 42 := rfl
@[simp] theorem regs33 (c : Call) (t : Machine) :
    registers c t (.g33) = (t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc33  :
    locate (.g33) = 44 := rfl
@[simp] theorem regs34 (c : Call) (t : Machine) :
    registers c t (.g34) = (True) := rfl
@[simp] theorem pc34  :
    locate (.g34) = 46 := rfl
@[simp] theorem regs36 (c : Call) (t : Machine) :
    registers c t (.g36) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc36  :
    locate (.g36) = 47 := rfl
@[simp] theorem regs37 (c : Call) (t : Machine) :
    registers c t (.g37) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc37  :
    locate (.g37) = 49 := rfl
@[simp] theorem regs38 (c : Call) (t : Machine) :
    registers c t (.g38) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state)) := rfl
@[simp] theorem pc38  :
    locate (.g38) = 51 := rfl
@[simp] theorem regs40 (c : Call) (t : Machine) :
    registers c t (.g40) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state)) := rfl
@[simp] theorem pc40  :
    locate (.g40) = 54 := rfl
@[simp] theorem regs42 (c : Call) (t : Machine) :
    registers c t (.g42) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.event 112)) := rfl
@[simp] theorem pc42  :
    locate (.g42) = 57 := rfl
@[simp] theorem regs43 (c : Call) (t : Machine) :
    registers c t (.g43) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state)) := rfl
@[simp] theorem pc43  :
    locate (.g43) = 58 := rfl
@[simp] theorem regs46 (c : Call) (t : Machine) :
    registers c t (.g46) = (t.regs.get? .x10 = some (c.a.input)) := rfl
@[simp] theorem pc46  :
    locate (.g46) = 60 := rfl
@[simp] theorem regs48 (c : Call) (t : Machine) :
    registers c t (.g48) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc48  :
    locate (.g48) = 61 := rfl
@[simp] theorem regs49 (c : Call) (t : Machine) :
    registers c t (.g49) = (True) := rfl
@[simp] theorem pc49  :
    locate (.g49) = 63 := rfl
@[simp] theorem regs51 (c : Call) (t : Machine) :
    registers c t (.g51) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc51  :
    locate (.g51) = 64 := rfl
@[simp] theorem regs52 (c : Call) (t : Machine) :
    registers c t (.g52) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc52  :
    locate (.g52) = 66 := rfl
@[simp] theorem regs53 (c : Call) (t : Machine) :
    registers c t (.g53) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc53  :
    locate (.g53) = 68 := rfl
@[simp] theorem regs55 (c : Call) (t : Machine) :
    registers c t (.g55) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32)) := rfl
@[simp] theorem pc55  :
    locate (.g55) = 71 := rfl
@[simp] theorem regs56 (c : Call) (t : Machine) :
    registers c t (.g56) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32)) := rfl
@[simp] theorem pc56  :
    locate (.g56) = 73 := rfl
@[simp] theorem regs59 (c : Call) (t : Machine) (off n : Nat) :
    registers c t (.g59 off n) = (t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))) := rfl
@[simp] theorem pc59  (off n : Nat) :
    locate (.g59 off n) = 75 := rfl
@[simp] theorem regs60 (c : Call) (t : Machine) (off n : Nat) :
    registers c t (.g60 off n) = (t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))) := rfl
@[simp] theorem pc60  (off n : Nat) :
    locate (.g60 off n) = 77 := rfl
@[simp] theorem regs62 (c : Call) (t : Machine) (off n : Nat) :
    registers c t (.g62 off n) = (t.regs.get? .x14 = some (c.a.q.event off) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))) := rfl
@[simp] theorem pc62  (off n : Nat) :
    locate (.g62 off n) = 80 := rfl
@[simp] theorem regs63 (c : Call) (t : Machine) (off n : Nat) :
    registers c t (.g63 off n) = (t.regs.get? .x14 = some (c.a.q.event off) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))) := rfl
@[simp] theorem pc63  (off n : Nat) :
    locate (.g63 off n) = 82 := rfl
@[simp] theorem regs65 (c : Call) (t : Machine) (off n pos len : Nat) :
    registers c t (.g65 off n pos len) = (t.regs.get? .x11 = some ((c.a.input + word pos)) ∧ t.regs.get? .x14 = some (word len) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))) := rfl
@[simp] theorem pc65  (off n pos len : Nat) :
    locate (.g65 off n pos len) = 83 := rfl
@[simp] theorem regs67 (c : Call) (t : Machine) (off n pos len : Nat) :
    registers c t (.g67 off n pos len) = (t.regs.get? .x11 = some ((c.a.input + word pos)) ∧ t.regs.get? .x14 = some (word len) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))) := rfl
@[simp] theorem pc67  (off n pos len : Nat) :
    locate (.g67 off n pos len) = 86 := rfl
@[simp] theorem regs70 (c : Call) (t : Machine) (off n : Nat) :
    registers c t (.g70 off n) = (t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))) := rfl
@[simp] theorem pc70  (off n : Nat) :
    locate (.g70 off n) = 89 := rfl
@[simp] theorem regs74 (c : Call) (t : Machine) :
    registers c t (.g74) = (True) := rfl
@[simp] theorem pc74  :
    locate (.g74) = 93 := rfl
@[simp] theorem regs76 (c : Call) (t : Machine) :
    registers c t (.g76) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc76  :
    locate (.g76) = 94 := rfl
@[simp] theorem regs77 (c : Call) (t : Machine) :
    registers c t (.g77) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc77  :
    locate (.g77) = 96 := rfl
@[simp] theorem regs78 (c : Call) (t : Machine) :
    registers c t (.g78) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc78  :
    locate (.g78) = 98 := rfl
@[simp] theorem regs81 (c : Call) (t : Machine) :
    registers c t (.g81) = (True) := rfl
@[simp] theorem pc81  :
    locate (.g81) = 101 := rfl
@[simp] theorem regs83 (c : Call) (t : Machine) :
    registers c t (.g83) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc83  :
    locate (.g83) = 102 := rfl
@[simp] theorem regs84 (c : Call) (t : Machine) :
    registers c t (.g84) = (True) := rfl
@[simp] theorem pc84  :
    locate (.g84) = 104 := rfl
@[simp] theorem regs86 (c : Call) (t : Machine) :
    registers c t (.g86) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc86  :
    locate (.g86) = 105 := rfl
@[simp] theorem regs87 (c : Call) (t : Machine) :
    registers c t (.g87) = (True) := rfl
@[simp] theorem pc87  :
    locate (.g87) = 107 := rfl
@[simp] theorem regs89 (c : Call) (t : Machine) :
    registers c t (.g89) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc89  :
    locate (.g89) = 108 := rfl
@[simp] theorem regs90 (c : Call) (t : Machine) :
    registers c t (.g90) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc90  :
    locate (.g90) = 110 := rfl
@[simp] theorem regs92 (c : Call) (t : Machine) :
    registers c t (.g92) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)) := rfl
@[simp] theorem pc92  :
    locate (.g92) = 113 := rfl
@[simp] theorem regs93 (c : Call) (t : Machine) :
    registers c t (.g93) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)) := rfl
@[simp] theorem pc93  :
    locate (.g93) = 115 := rfl
@[simp] theorem regs95 (c : Call) (t : Machine) :
    registers c t (.g95) = (True) := rfl
@[simp] theorem pc95  :
    locate (.g95) = 117 := rfl
@[simp] theorem regs97 (c : Call) (t : Machine) :
    registers c t (.g97) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc97  :
    locate (.g97) = 118 := rfl
@[simp] theorem regs98 (c : Call) (t : Machine) :
    registers c t (.g98) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc98  :
    locate (.g98) = 120 := rfl
@[simp] theorem regs100 (c : Call) (t : Machine) :
    registers c t (.g100) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)) := rfl
@[simp] theorem pc100  :
    locate (.g100) = 123 := rfl
@[simp] theorem regs101 (c : Call) (t : Machine) :
    registers c t (.g101) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)) := rfl
@[simp] theorem pc101  :
    locate (.g101) = 125 := rfl
@[simp] theorem regs103 (c : Call) (t : Machine) :
    registers c t (.g103) = (True) := rfl
@[simp] theorem pc103  :
    locate (.g103) = 127 := rfl
@[simp] theorem regs105 (c : Call) (t : Machine) :
    registers c t (.g105) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc105  :
    locate (.g105) = 128 := rfl
@[simp] theorem regs106 (c : Call) (t : Machine) :
    registers c t (.g106) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc106  :
    locate (.g106) = 130 := rfl
@[simp] theorem regs107 (c : Call) (t : Machine) :
    registers c t (.g107) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc107  :
    locate (.g107) = 132 := rfl
@[simp] theorem regs109 (c : Call) (t : Machine) :
    registers c t (.g109) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)) := rfl
@[simp] theorem pc109  :
    locate (.g109) = 135 := rfl
@[simp] theorem regs110 (c : Call) (t : Machine) :
    registers c t (.g110) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc110  :
    locate (.g110) = 137 := rfl
@[simp] theorem regs112 (c : Call) (t : Machine) :
    registers c t (.g112) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 56)) := rfl
@[simp] theorem pc112  :
    locate (.g112) = 140 := rfl
@[simp] theorem regs113 (c : Call) (t : Machine) :
    registers c t (.g113) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 56)) := rfl
@[simp] theorem pc113  :
    locate (.g113) = 142 := rfl
@[simp] theorem regs115 (c : Call) (t : Machine) :
    registers c t (.g115) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.event 56) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - 72#64))) := rfl
@[simp] theorem pc115  :
    locate (.g115) = 144 := rfl
@[simp] theorem regs120 (c : Call) (t : Machine) :
    registers c t (.g120) = (t.regs.get? .x15 = some (c.a.q.event 64) ∧ t.regs.get? .x16 = some ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 0xfffffffffffffff8#64))) := rfl
@[simp] theorem pc120  :
    locate (.g120) = 149 := rfl
@[simp] theorem regs121 (c : Call) (t : Machine) :
    registers c t (.g121) = (True) := rfl
@[simp] theorem pc121  :
    locate (.g121) = 150 := rfl
@[simp] theorem regs123 (c : Call) (t : Machine) :
    registers c t (.g123) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc123  :
    locate (.g123) = 151 := rfl
@[simp] theorem regs124 (c : Call) (t : Machine) :
    registers c t (.g124) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc124  :
    locate (.g124) = 153 := rfl
@[simp] theorem regs125 (c : Call) (t : Machine) :
    registers c t (.g125) = (t.regs.get? .x10 = some (c.a.input)) := rfl
@[simp] theorem pc125  :
    locate (.g125) = 155 := rfl
@[simp] theorem regs127 (c : Call) (t : Machine) :
    registers c t (.g127) = (t.regs.get? .x15 = some (c.a.q.event 24)) := rfl
@[simp] theorem pc127  :
    locate (.g127) = 158 := rfl
@[simp] theorem regs128 (c : Call) (t : Machine) :
    registers c t (.g128) = (True) := rfl
@[simp] theorem pc128  :
    locate (.g128) = 160 := rfl
@[simp] theorem regs130 (c : Call) (t : Machine) :
    registers c t (.g130) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc130  :
    locate (.g130) = 161 := rfl
@[simp] theorem regs131 (c : Call) (t : Machine) :
    registers c t (.g131) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc131  :
    locate (.g131) = 163 := rfl
@[simp] theorem regs132 (c : Call) (t : Machine) :
    registers c t (.g132) = (t.regs.get? .x10 = some (c.a.input)) := rfl
@[simp] theorem pc132  :
    locate (.g132) = 165 := rfl
@[simp] theorem regs134 (c : Call) (t : Machine) :
    registers c t (.g134) = (t.regs.get? .x15 = some (c.a.q.event 24)) := rfl
@[simp] theorem pc134  :
    locate (.g134) = 168 := rfl
@[simp] theorem regs135 (c : Call) (t : Machine) :
    registers c t (.g135) = (True) := rfl
@[simp] theorem pc135  :
    locate (.g135) = 170 := rfl
@[simp] theorem regs137 (c : Call) (t : Machine) :
    registers c t (.g137) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc137  :
    locate (.g137) = 171 := rfl
@[simp] theorem regs138 (c : Call) (t : Machine) :
    registers c t (.g138) = (t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc138  :
    locate (.g138) = 173 := rfl
@[simp] theorem regs139 (c : Call) (t : Machine) :
    registers c t (.g139) = (True) := rfl
@[simp] theorem pc139  :
    locate (.g139) = 175 := rfl
@[simp] theorem regs141 (c : Call) (t : Machine) :
    registers c t (.g141) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc141  :
    locate (.g141) = 176 := rfl
@[simp] theorem regs142 (c : Call) (t : Machine) :
    registers c t (.g142) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc142  :
    locate (.g142) = 178 := rfl
@[simp] theorem regs143 (c : Call) (t : Machine) :
    registers c t (.g143) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc143  :
    locate (.g143) = 180 := rfl
@[simp] theorem regs145 (c : Call) (t : Machine) :
    registers c t (.g145) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)) := rfl
@[simp] theorem pc145  :
    locate (.g145) = 183 := rfl
@[simp] theorem regs146 (c : Call) (t : Machine) :
    registers c t (.g146) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)) := rfl
@[simp] theorem pc146  :
    locate (.g146) = 185 := rfl
@[simp] theorem regs148 (c : Call) (t : Machine) :
    registers c t (.g148) = (True) := rfl
@[simp] theorem pc148  :
    locate (.g148) = 187 := rfl
@[simp] theorem regs150 (c : Call) (t : Machine) :
    registers c t (.g150) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc150  :
    locate (.g150) = 188 := rfl
@[simp] theorem regs151 (c : Call) (t : Machine) :
    registers c t (.g151) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc151  :
    locate (.g151) = 190 := rfl
@[simp] theorem regs152 (c : Call) (t : Machine) :
    registers c t (.g152) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc152  :
    locate (.g152) = 192 := rfl
@[simp] theorem regs154 (c : Call) (t : Machine) :
    registers c t (.g154) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)) := rfl
@[simp] theorem pc154  :
    locate (.g154) = 195 := rfl
@[simp] theorem regs155 (c : Call) (t : Machine) :
    registers c t (.g155) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc155  :
    locate (.g155) = 196 := rfl
@[simp] theorem regs158 (c : Call) (t : Machine) :
    registers c t (.g158) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc158  :
    locate (.g158) = 198 := rfl
@[simp] theorem regs160 (c : Call) (t : Machine) :
    registers c t (.g160) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)) := rfl
@[simp] theorem pc160  :
    locate (.g160) = 201 := rfl
@[simp] theorem regs161 (c : Call) (t : Machine) :
    registers c t (.g161) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)) := rfl
@[simp] theorem pc161  :
    locate (.g161) = 203 := rfl
@[simp] theorem regs163 (c : Call) (t : Machine) :
    registers c t (.g163) = (True) := rfl
@[simp] theorem pc163  :
    locate (.g163) = 205 := rfl
@[simp] theorem regs165 (c : Call) (t : Machine) :
    registers c t (.g165) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc165  :
    locate (.g165) = 206 := rfl
@[simp] theorem regs166 (c : Call) (t : Machine) :
    registers c t (.g166) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc166  :
    locate (.g166) = 208 := rfl
@[simp] theorem regs168 (c : Call) (t : Machine) :
    registers c t (.g168) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)) := rfl
@[simp] theorem pc168  :
    locate (.g168) = 211 := rfl
@[simp] theorem regs169 (c : Call) (t : Machine) :
    registers c t (.g169) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)) := rfl
@[simp] theorem pc169  :
    locate (.g169) = 213 := rfl
@[simp] theorem regs171 (c : Call) (t : Machine) :
    registers c t (.g171) = (True) := rfl
@[simp] theorem pc171  :
    locate (.g171) = 215 := rfl
@[simp] theorem regs173 (c : Call) (t : Machine) :
    registers c t (.g173) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc173  :
    locate (.g173) = 216 := rfl
@[simp] theorem regs174 (c : Call) (t : Machine) :
    registers c t (.g174) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc174  :
    locate (.g174) = 218 := rfl
@[simp] theorem regs175 (c : Call) (t : Machine) :
    registers c t (.g175) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc175  :
    locate (.g175) = 220 := rfl
@[simp] theorem regs177 (c : Call) (t : Machine) :
    registers c t (.g177) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)) := rfl
@[simp] theorem pc177  :
    locate (.g177) = 223 := rfl
@[simp] theorem regs178 (c : Call) (t : Machine) :
    registers c t (.g178) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)) := rfl
@[simp] theorem pc178  :
    locate (.g178) = 225 := rfl
@[simp] theorem regs180 (c : Call) (t : Machine) :
    registers c t (.g180) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.event 24) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - 56#64))) := rfl
@[simp] theorem pc180  :
    locate (.g180) = 227 := rfl
@[simp] theorem regs185 (c : Call) (t : Machine) :
    registers c t (.g185) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 32) ∧ t.regs.get? .x16 = some ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688)) := rfl
@[simp] theorem pc185  :
    locate (.g185) = 232 := rfl
@[simp] theorem regs186 (c : Call) (t : Machine) :
    registers c t (.g186) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 32) ∧ t.regs.get? .x16 = some ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688)) := rfl
@[simp] theorem pc186  :
    locate (.g186) = 233 := rfl
@[simp] theorem regs190 (c : Call) (t : Machine) :
    registers c t (.g190) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 40) ∧ t.regs.get? .x16 = some ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688)) := rfl
@[simp] theorem pc190  :
    locate (.g190) = 237 := rfl
@[simp] theorem regs191 (c : Call) (t : Machine) :
    registers c t (.g191) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 40) ∧ t.regs.get? .x16 = some ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688)) := rfl
@[simp] theorem pc191  :
    locate (.g191) = 238 := rfl
@[simp] theorem regs195 (c : Call) (t : Machine) :
    registers c t (.g195) = (t.regs.get? .x15 = some (c.a.q.event 48) ∧ t.regs.get? .x16 = some ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) - c.a.q.event 40) &&& 0xfffffffffffffff8#64))) := rfl
@[simp] theorem pc195  :
    locate (.g195) = 242 := rfl
@[simp] theorem regs196 (c : Call) (t : Machine) :
    registers c t (.g196) = (True) := rfl
@[simp] theorem pc196  :
    locate (.g196) = 243 := rfl
@[simp] theorem regs198 (c : Call) (t : Machine) :
    registers c t (.g198) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc198  :
    locate (.g198) = 244 := rfl
@[simp] theorem regs199 (c : Call) (t : Machine) :
    registers c t (.g199) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc199  :
    locate (.g199) = 246 := rfl
@[simp] theorem regs200 (c : Call) (t : Machine) :
    registers c t (.g200) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc200  :
    locate (.g200) = 248 := rfl
@[simp] theorem regs202 (c : Call) (t : Machine) :
    registers c t (.g202) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)) := rfl
@[simp] theorem pc202  :
    locate (.g202) = 251 := rfl
@[simp] theorem regs203 (c : Call) (t : Machine) :
    registers c t (.g203) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc203  :
    locate (.g203) = 253 := rfl
@[simp] theorem regs205 (c : Call) (t : Machine) :
    registers c t (.g205) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32)) := rfl
@[simp] theorem pc205  :
    locate (.g205) = 256 := rfl
@[simp] theorem regs206 (c : Call) (t : Machine) :
    registers c t (.g206) = (t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32)) := rfl
@[simp] theorem pc206  :
    locate (.g206) = 258 := rfl
@[simp] theorem regs208 (c : Call) (t : Machine) :
    registers c t (.g208) = (True) := rfl
@[simp] theorem pc208  :
    locate (.g208) = 260 := rfl
@[simp] theorem regs210 (c : Call) (t : Machine) :
    registers c t (.g210) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)) := rfl
@[simp] theorem pc210  :
    locate (.g210) = 261 := rfl
@[simp] theorem regs211 (c : Call) (t : Machine) :
    registers c t (.g211) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc211  :
    locate (.g211) = 263 := rfl
@[simp] theorem regs212 (c : Call) (t : Machine) :
    registers c t (.g212) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc212  :
    locate (.g212) = 265 := rfl
@[simp] theorem regs214 (c : Call) (t : Machine) :
    registers c t (.g214) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc214  :
    locate (.g214) = 267 := rfl
@[simp] theorem regs215 (c : Call) (t : Machine) :
    registers c t (.g215) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)) := rfl
@[simp] theorem pc215  :
    locate (.g215) = 271 := rfl
@[simp] theorem regs217 (c : Call) (t : Machine) :
    registers c t (.g217) = (t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 56)) := rfl
@[simp] theorem pc217  :
    locate (.g217) = 275 := rfl
@[simp] theorem regs219 (c : Call) (t : Machine) :
    registers c t (.g219) = (t.regs.get? .x10 = some (c.a.input)) := rfl
@[simp] theorem pc219  :
    locate (.g219) = 277 := rfl
@[simp] theorem regs221 (c : Call) (t : Machine) :
    registers c t (.bad) = (True) := rfl
@[simp] theorem pc221  :
    locate (.bad) = 278 := rfl
@[simp] theorem regs224 (c : Call) (t : Machine) :
    registers c t (.ok) = (True) := rfl
@[simp] theorem pc224  :
    locate (.ok) = 280 := rfl
@[simp] theorem regs227 (c : Call) (t : Machine) :
    registers c t (.address) = (t.regs.get? .x10 = some (c.a.input)) := rfl
@[simp] theorem pc227  :
    locate (.address) = 282 := rfl

end Libp2p.CheckEvent.RISCV64
