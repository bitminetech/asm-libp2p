import Proofs.CheckEventARM64Facts

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

@[simp] theorem regs0 (c : Call) (t : State) :
    registers c t (.g0) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x1 = c.a.bound ∧ t.readReg64 .x2 = c.a.state) := rfl
@[simp] theorem pc0 (c : Call)  :
    locate c (.g0) = c.base+8 := rfl
@[simp] theorem regs2 (c : Call) (t : State) :
    registers c t (.g2) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x5 = c.a.q.extent) := rfl
@[simp] theorem pc2 (c : Call)  :
    locate c (.g2) = c.base+20 := rfl
@[simp] theorem regs4 (c : Call) (t : State) :
    registers c t (.g4) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc4 (c : Call)  :
    locate c (.g4) = c.base+32 := rfl
@[simp] theorem regs5 (c : Call) (t : State) :
    registers c t (.g5) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc5 (c : Call)  :
    locate c (.g5) = c.base+40 := rfl
@[simp] theorem regs7 (c : Call) (t : State) :
    registers c t (.g7) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc7 (c : Call)  :
    locate c (.g7) = c.base+52 := rfl
@[simp] theorem regs9 (c : Call) (t : State) :
    registers c t (.g9) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc9 (c : Call)  :
    locate c (.g9) = c.base+56 := rfl
@[simp] theorem regs10 (c : Call) (t : State) :
    registers c t (.g10) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc10 (c : Call)  :
    locate c (.g10) = c.base+64 := rfl
@[simp] theorem regs11 (c : Call) (t : State) :
    registers c t (.g11) = (t.readReg64 .x0 = c.a.input) := rfl
@[simp] theorem pc11 (c : Call)  :
    locate c (.g11) = c.base+72 := rfl
@[simp] theorem regs13 (c : Call) (t : State) :
    registers c t (.g13) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc13 (c : Call)  :
    locate c (.g13) = c.base+76 := rfl
@[simp] theorem regs14 (c : Call) (t : State) :
    registers c t (.g14) = (True) := rfl
@[simp] theorem pc14 (c : Call)  :
    locate c (.g14) = c.base+84 := rfl
@[simp] theorem regs16 (c : Call) (t : State) :
    registers c t (.g16) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc16 (c : Call)  :
    locate c (.g16) = c.base+88 := rfl
@[simp] theorem regs17 (c : Call) (t : State) :
    registers c t (.g17) = (t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc17 (c : Call)  :
    locate c (.g17) = c.base+96 := rfl
@[simp] theorem regs18 (c : Call) (t : State) :
    registers c t (.g18) = (True) := rfl
@[simp] theorem pc18 (c : Call)  :
    locate c (.g18) = c.base+104 := rfl
@[simp] theorem regs20 (c : Call) (t : State) :
    registers c t (.g20) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc20 (c : Call)  :
    locate c (.g20) = c.base+108 := rfl
@[simp] theorem regs21 (c : Call) (t : State) :
    registers c t (.g21) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc21 (c : Call)  :
    locate c (.g21) = c.base+116 := rfl
@[simp] theorem regs22 (c : Call) (t : State) :
    registers c t (.g22) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc22 (c : Call)  :
    locate c (.g22) = c.base+124 := rfl
@[simp] theorem regs24 (c : Call) (t : State) :
    registers c t (.g24) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24) := rfl
@[simp] theorem pc24 (c : Call)  :
    locate c (.g24) = c.base+144 := rfl
@[simp] theorem regs26 (c : Call) (t : State) :
    registers c t (.g26) = (True) := rfl
@[simp] theorem pc26 (c : Call)  :
    locate c (.g26) = c.base+156 := rfl
@[simp] theorem regs28 (c : Call) (t : State) :
    registers c t (.g28) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc28 (c : Call)  :
    locate c (.g28) = c.base+160 := rfl
@[simp] theorem regs29 (c : Call) (t : State) :
    registers c t (.g29) = (t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc29 (c : Call)  :
    locate c (.g29) = c.base+168 := rfl
@[simp] theorem regs30 (c : Call) (t : State) :
    registers c t (.g30) = (True) := rfl
@[simp] theorem pc30 (c : Call)  :
    locate c (.g30) = c.base+176 := rfl
@[simp] theorem regs32 (c : Call) (t : State) :
    registers c t (.g32) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc32 (c : Call)  :
    locate c (.g32) = c.base+180 := rfl
@[simp] theorem regs33 (c : Call) (t : State) :
    registers c t (.g33) = (t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc33 (c : Call)  :
    locate c (.g33) = c.base+188 := rfl
@[simp] theorem regs34 (c : Call) (t : State) :
    registers c t (.g34) = (True) := rfl
@[simp] theorem pc34 (c : Call)  :
    locate c (.g34) = c.base+196 := rfl
@[simp] theorem regs36 (c : Call) (t : State) :
    registers c t (.g36) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc36 (c : Call)  :
    locate c (.g36) = c.base+200 := rfl
@[simp] theorem regs37 (c : Call) (t : State) :
    registers c t (.g37) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc37 (c : Call)  :
    locate c (.g37) = c.base+208 := rfl
@[simp] theorem regs38 (c : Call) (t : State) :
    registers c t (.g38) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state) := rfl
@[simp] theorem pc38 (c : Call)  :
    locate c (.g38) = c.base+216 := rfl
@[simp] theorem regs40 (c : Call) (t : State) :
    registers c t (.g40) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state) := rfl
@[simp] theorem pc40 (c : Call)  :
    locate c (.g40) = c.base+228 := rfl
@[simp] theorem regs42 (c : Call) (t : State) :
    registers c t (.g42) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x5 = c.a.q.event 112) := rfl
@[simp] theorem pc42 (c : Call)  :
    locate c (.g42) = c.base+240 := rfl
@[simp] theorem regs43 (c : Call) (t : State) :
    registers c t (.g43) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state) := rfl
@[simp] theorem pc43 (c : Call)  :
    locate c (.g43) = c.base+248 := rfl
@[simp] theorem regs46 (c : Call) (t : State) :
    registers c t (.g46) = (t.readReg64 .x0 = c.a.input) := rfl
@[simp] theorem pc46 (c : Call)  :
    locate c (.g46) = c.base+260 := rfl
@[simp] theorem regs48 (c : Call) (t : State) :
    registers c t (.g48) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc48 (c : Call)  :
    locate c (.g48) = c.base+264 := rfl
@[simp] theorem regs49 (c : Call) (t : State) :
    registers c t (.g49) = (True) := rfl
@[simp] theorem pc49 (c : Call)  :
    locate c (.g49) = c.base+272 := rfl
@[simp] theorem regs51 (c : Call) (t : State) :
    registers c t (.g51) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc51 (c : Call)  :
    locate c (.g51) = c.base+276 := rfl
@[simp] theorem regs52 (c : Call) (t : State) :
    registers c t (.g52) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc52 (c : Call)  :
    locate c (.g52) = c.base+284 := rfl
@[simp] theorem regs53 (c : Call) (t : State) :
    registers c t (.g53) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc53 (c : Call)  :
    locate c (.g53) = c.base+292 := rfl
@[simp] theorem regs55 (c : Call) (t : State) :
    registers c t (.g55) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 32) := rfl
@[simp] theorem pc55 (c : Call)  :
    locate c (.g55) = c.base+304 := rfl
@[simp] theorem regs56 (c : Call) (t : State) :
    registers c t (.g56) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 32) := rfl
@[simp] theorem pc56 (c : Call)  :
    locate c (.g56) = c.base+312 := rfl
@[simp] theorem regs59 (c : Call) (t : State) (off n : Nat) :
    registers c t (.g59 off n) = (t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)) := rfl
@[simp] theorem pc59 (c : Call)  (off n : Nat) :
    locate c (.g59 off n) = c.base+320 := rfl
@[simp] theorem regs60 (c : Call) (t : State) (off n : Nat) :
    registers c t (.g60 off n) = (t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)) := rfl
@[simp] theorem pc60 (c : Call)  (off n : Nat) :
    locate c (.g60 off n) = c.base+328 := rfl
@[simp] theorem regs62 (c : Call) (t : State) (off n : Nat) :
    registers c t (.g62 off n) = (t.readReg64 .x4 = c.a.q.event off ∧ t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)) := rfl
@[simp] theorem pc62 (c : Call)  (off n : Nat) :
    locate c (.g62 off n) = c.base+340 := rfl
@[simp] theorem regs63 (c : Call) (t : State) (off n : Nat) :
    registers c t (.g63 off n) = (t.readReg64 .x4 = c.a.q.event off ∧ t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)) := rfl
@[simp] theorem pc63 (c : Call)  (off n : Nat) :
    locate c (.g63 off n) = c.base+348 := rfl
@[simp] theorem regs65 (c : Call) (t : State) (off n pos len : Nat) :
    registers c t (.g65 off n pos len) = (t.readReg64 .x1 = (c.a.input + word pos) ∧ t.readReg64 .x4 = word len ∧ t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)) := rfl
@[simp] theorem pc65 (c : Call)  (off n pos len : Nat) :
    locate c (.g65 off n pos len) = c.base+352 := rfl
@[simp] theorem regs67 (c : Call) (t : State) (off n pos len : Nat) :
    registers c t (.g67 off n pos len) = (t.readReg64 .x1 = (c.a.input + word pos) ∧ t.readReg64 .x4 = word len ∧ t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)) := rfl
@[simp] theorem pc67 (c : Call)  (off n pos len : Nat) :
    locate c (.g67 off n pos len) = c.base+364 := rfl
@[simp] theorem regs70 (c : Call) (t : State) (off n : Nat) :
    registers c t (.g70 off n) = (t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)) := rfl
@[simp] theorem pc70 (c : Call)  (off n : Nat) :
    locate c (.g70 off n) = c.base+380 := rfl
@[simp] theorem regs74 (c : Call) (t : State) :
    registers c t (.g74) = (True) := rfl
@[simp] theorem pc74 (c : Call)  :
    locate c (.g74) = c.base+400 := rfl
@[simp] theorem regs76 (c : Call) (t : State) :
    registers c t (.g76) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc76 (c : Call)  :
    locate c (.g76) = c.base+404 := rfl
@[simp] theorem regs77 (c : Call) (t : State) :
    registers c t (.g77) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc77 (c : Call)  :
    locate c (.g77) = c.base+412 := rfl
@[simp] theorem regs78 (c : Call) (t : State) :
    registers c t (.g78) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc78 (c : Call)  :
    locate c (.g78) = c.base+420 := rfl
@[simp] theorem regs81 (c : Call) (t : State) :
    registers c t (.g81) = (True) := rfl
@[simp] theorem pc81 (c : Call)  :
    locate c (.g81) = c.base+436 := rfl
@[simp] theorem regs83 (c : Call) (t : State) :
    registers c t (.g83) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc83 (c : Call)  :
    locate c (.g83) = c.base+440 := rfl
@[simp] theorem regs84 (c : Call) (t : State) :
    registers c t (.g84) = (True) := rfl
@[simp] theorem pc84 (c : Call)  :
    locate c (.g84) = c.base+448 := rfl
@[simp] theorem regs86 (c : Call) (t : State) :
    registers c t (.g86) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc86 (c : Call)  :
    locate c (.g86) = c.base+452 := rfl
@[simp] theorem regs87 (c : Call) (t : State) :
    registers c t (.g87) = (True) := rfl
@[simp] theorem pc87 (c : Call)  :
    locate c (.g87) = c.base+460 := rfl
@[simp] theorem regs89 (c : Call) (t : State) :
    registers c t (.g89) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc89 (c : Call)  :
    locate c (.g89) = c.base+464 := rfl
@[simp] theorem regs90 (c : Call) (t : State) :
    registers c t (.g90) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc90 (c : Call)  :
    locate c (.g90) = c.base+472 := rfl
@[simp] theorem regs92 (c : Call) (t : State) :
    registers c t (.g92) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16) := rfl
@[simp] theorem pc92 (c : Call)  :
    locate c (.g92) = c.base+484 := rfl
@[simp] theorem regs93 (c : Call) (t : State) :
    registers c t (.g93) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16) := rfl
@[simp] theorem pc93 (c : Call)  :
    locate c (.g93) = c.base+492 := rfl
@[simp] theorem regs95 (c : Call) (t : State) :
    registers c t (.g95) = (True) := rfl
@[simp] theorem pc95 (c : Call)  :
    locate c (.g95) = c.base+504 := rfl
@[simp] theorem regs97 (c : Call) (t : State) :
    registers c t (.g97) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc97 (c : Call)  :
    locate c (.g97) = c.base+508 := rfl
@[simp] theorem regs98 (c : Call) (t : State) :
    registers c t (.g98) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc98 (c : Call)  :
    locate c (.g98) = c.base+516 := rfl
@[simp] theorem regs100 (c : Call) (t : State) :
    registers c t (.g100) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16) := rfl
@[simp] theorem pc100 (c : Call)  :
    locate c (.g100) = c.base+528 := rfl
@[simp] theorem regs101 (c : Call) (t : State) :
    registers c t (.g101) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16) := rfl
@[simp] theorem pc101 (c : Call)  :
    locate c (.g101) = c.base+536 := rfl
@[simp] theorem regs103 (c : Call) (t : State) :
    registers c t (.g103) = (True) := rfl
@[simp] theorem pc103 (c : Call)  :
    locate c (.g103) = c.base+548 := rfl
@[simp] theorem regs105 (c : Call) (t : State) :
    registers c t (.g105) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc105 (c : Call)  :
    locate c (.g105) = c.base+552 := rfl
@[simp] theorem regs106 (c : Call) (t : State) :
    registers c t (.g106) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc106 (c : Call)  :
    locate c (.g106) = c.base+560 := rfl
@[simp] theorem regs107 (c : Call) (t : State) :
    registers c t (.g107) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc107 (c : Call)  :
    locate c (.g107) = c.base+568 := rfl
@[simp] theorem regs109 (c : Call) (t : State) :
    registers c t (.g109) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16) := rfl
@[simp] theorem pc109 (c : Call)  :
    locate c (.g109) = c.base+580 := rfl
@[simp] theorem regs110 (c : Call) (t : State) :
    registers c t (.g110) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc110 (c : Call)  :
    locate c (.g110) = c.base+588 := rfl
@[simp] theorem regs112 (c : Call) (t : State) :
    registers c t (.g112) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 56) := rfl
@[simp] theorem pc112 (c : Call)  :
    locate c (.g112) = c.base+600 := rfl
@[simp] theorem regs113 (c : Call) (t : State) :
    registers c t (.g113) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 56) := rfl
@[simp] theorem pc113 (c : Call)  :
    locate c (.g113) = c.base+608 := rfl
@[simp] theorem regs115 (c : Call) (t : State) :
    registers c t (.g115) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x5 = c.a.q.event 56 ∧ t.readReg64 .x6 = (c.a.q.event 0 - 72#64)) := rfl
@[simp] theorem pc115 (c : Call)  :
    locate c (.g115) = c.base+620 := rfl
@[simp] theorem regs120 (c : Call) (t : State) :
    registers c t (.g120) = (t.readReg64 .x5 = c.a.q.event 64 ∧ t.readReg64 .x6 = (((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 0xfffffffffffffff8#64)) := rfl
@[simp] theorem pc120 (c : Call)  :
    locate c (.g120) = c.base+644 := rfl
@[simp] theorem regs121 (c : Call) (t : State) :
    registers c t (.g121) = (True) := rfl
@[simp] theorem pc121 (c : Call)  :
    locate c (.g121) = c.base+652 := rfl
@[simp] theorem regs123 (c : Call) (t : State) :
    registers c t (.g123) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc123 (c : Call)  :
    locate c (.g123) = c.base+656 := rfl
@[simp] theorem regs124 (c : Call) (t : State) :
    registers c t (.g124) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc124 (c : Call)  :
    locate c (.g124) = c.base+664 := rfl
@[simp] theorem regs125 (c : Call) (t : State) :
    registers c t (.g125) = (t.readReg64 .x0 = c.a.input) := rfl
@[simp] theorem pc125 (c : Call)  :
    locate c (.g125) = c.base+672 := rfl
@[simp] theorem regs127 (c : Call) (t : State) :
    registers c t (.g127) = (t.readReg64 .x5 = c.a.q.event 24) := rfl
@[simp] theorem pc127 (c : Call)  :
    locate c (.g127) = c.base+684 := rfl
@[simp] theorem regs128 (c : Call) (t : State) :
    registers c t (.g128) = (True) := rfl
@[simp] theorem pc128 (c : Call)  :
    locate c (.g128) = c.base+692 := rfl
@[simp] theorem regs130 (c : Call) (t : State) :
    registers c t (.g130) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc130 (c : Call)  :
    locate c (.g130) = c.base+696 := rfl
@[simp] theorem regs131 (c : Call) (t : State) :
    registers c t (.g131) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc131 (c : Call)  :
    locate c (.g131) = c.base+704 := rfl
@[simp] theorem regs132 (c : Call) (t : State) :
    registers c t (.g132) = (t.readReg64 .x0 = c.a.input) := rfl
@[simp] theorem pc132 (c : Call)  :
    locate c (.g132) = c.base+712 := rfl
@[simp] theorem regs134 (c : Call) (t : State) :
    registers c t (.g134) = (t.readReg64 .x5 = c.a.q.event 24) := rfl
@[simp] theorem pc134 (c : Call)  :
    locate c (.g134) = c.base+724 := rfl
@[simp] theorem regs135 (c : Call) (t : State) :
    registers c t (.g135) = (True) := rfl
@[simp] theorem pc135 (c : Call)  :
    locate c (.g135) = c.base+732 := rfl
@[simp] theorem regs137 (c : Call) (t : State) :
    registers c t (.g137) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc137 (c : Call)  :
    locate c (.g137) = c.base+736 := rfl
@[simp] theorem regs138 (c : Call) (t : State) :
    registers c t (.g138) = (t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc138 (c : Call)  :
    locate c (.g138) = c.base+744 := rfl
@[simp] theorem regs139 (c : Call) (t : State) :
    registers c t (.g139) = (True) := rfl
@[simp] theorem pc139 (c : Call)  :
    locate c (.g139) = c.base+752 := rfl
@[simp] theorem regs141 (c : Call) (t : State) :
    registers c t (.g141) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc141 (c : Call)  :
    locate c (.g141) = c.base+756 := rfl
@[simp] theorem regs142 (c : Call) (t : State) :
    registers c t (.g142) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc142 (c : Call)  :
    locate c (.g142) = c.base+764 := rfl
@[simp] theorem regs143 (c : Call) (t : State) :
    registers c t (.g143) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc143 (c : Call)  :
    locate c (.g143) = c.base+772 := rfl
@[simp] theorem regs145 (c : Call) (t : State) :
    registers c t (.g145) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16) := rfl
@[simp] theorem pc145 (c : Call)  :
    locate c (.g145) = c.base+784 := rfl
@[simp] theorem regs146 (c : Call) (t : State) :
    registers c t (.g146) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16) := rfl
@[simp] theorem pc146 (c : Call)  :
    locate c (.g146) = c.base+792 := rfl
@[simp] theorem regs148 (c : Call) (t : State) :
    registers c t (.g148) = (True) := rfl
@[simp] theorem pc148 (c : Call)  :
    locate c (.g148) = c.base+804 := rfl
@[simp] theorem regs150 (c : Call) (t : State) :
    registers c t (.g150) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc150 (c : Call)  :
    locate c (.g150) = c.base+808 := rfl
@[simp] theorem regs151 (c : Call) (t : State) :
    registers c t (.g151) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc151 (c : Call)  :
    locate c (.g151) = c.base+816 := rfl
@[simp] theorem regs152 (c : Call) (t : State) :
    registers c t (.g152) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc152 (c : Call)  :
    locate c (.g152) = c.base+824 := rfl
@[simp] theorem regs154 (c : Call) (t : State) :
    registers c t (.g154) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16) := rfl
@[simp] theorem pc154 (c : Call)  :
    locate c (.g154) = c.base+836 := rfl
@[simp] theorem regs155 (c : Call) (t : State) :
    registers c t (.g155) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc155 (c : Call)  :
    locate c (.g155) = c.base+844 := rfl
@[simp] theorem regs158 (c : Call) (t : State) :
    registers c t (.g158) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc158 (c : Call)  :
    locate c (.g158) = c.base+856 := rfl
@[simp] theorem regs160 (c : Call) (t : State) :
    registers c t (.g160) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24) := rfl
@[simp] theorem pc160 (c : Call)  :
    locate c (.g160) = c.base+868 := rfl
@[simp] theorem regs161 (c : Call) (t : State) :
    registers c t (.g161) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24) := rfl
@[simp] theorem pc161 (c : Call)  :
    locate c (.g161) = c.base+876 := rfl
@[simp] theorem regs163 (c : Call) (t : State) :
    registers c t (.g163) = (True) := rfl
@[simp] theorem pc163 (c : Call)  :
    locate c (.g163) = c.base+888 := rfl
@[simp] theorem regs165 (c : Call) (t : State) :
    registers c t (.g165) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc165 (c : Call)  :
    locate c (.g165) = c.base+892 := rfl
@[simp] theorem regs166 (c : Call) (t : State) :
    registers c t (.g166) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc166 (c : Call)  :
    locate c (.g166) = c.base+900 := rfl
@[simp] theorem regs168 (c : Call) (t : State) :
    registers c t (.g168) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16) := rfl
@[simp] theorem pc168 (c : Call)  :
    locate c (.g168) = c.base+912 := rfl
@[simp] theorem regs169 (c : Call) (t : State) :
    registers c t (.g169) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16) := rfl
@[simp] theorem pc169 (c : Call)  :
    locate c (.g169) = c.base+920 := rfl
@[simp] theorem regs171 (c : Call) (t : State) :
    registers c t (.g171) = (True) := rfl
@[simp] theorem pc171 (c : Call)  :
    locate c (.g171) = c.base+932 := rfl
@[simp] theorem regs173 (c : Call) (t : State) :
    registers c t (.g173) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc173 (c : Call)  :
    locate c (.g173) = c.base+936 := rfl
@[simp] theorem regs174 (c : Call) (t : State) :
    registers c t (.g174) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc174 (c : Call)  :
    locate c (.g174) = c.base+944 := rfl
@[simp] theorem regs175 (c : Call) (t : State) :
    registers c t (.g175) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc175 (c : Call)  :
    locate c (.g175) = c.base+952 := rfl
@[simp] theorem regs177 (c : Call) (t : State) :
    registers c t (.g177) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24) := rfl
@[simp] theorem pc177 (c : Call)  :
    locate c (.g177) = c.base+964 := rfl
@[simp] theorem regs178 (c : Call) (t : State) :
    registers c t (.g178) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24) := rfl
@[simp] theorem pc178 (c : Call)  :
    locate c (.g178) = c.base+972 := rfl
@[simp] theorem regs180 (c : Call) (t : State) :
    registers c t (.g180) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x5 = c.a.q.event 24 ∧ t.readReg64 .x6 = (c.a.q.event 0 - 56#64)) := rfl
@[simp] theorem pc180 (c : Call)  :
    locate c (.g180) = c.base+984 := rfl
@[simp] theorem regs185 (c : Call) (t : State) :
    registers c t (.g185) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x5 = c.a.q.event 32 ∧ t.readReg64 .x6 = (((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) ∧ t.readReg64 .x7 = c.a.q.state 688) := rfl
@[simp] theorem pc185 (c : Call)  :
    locate c (.g185) = c.base+1008 := rfl
@[simp] theorem regs186 (c : Call) (t : State) :
    registers c t (.g186) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x5 = c.a.q.event 32 ∧ t.readReg64 .x6 = (((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) ∧ t.readReg64 .x7 = c.a.q.state 688) := rfl
@[simp] theorem pc186 (c : Call)  :
    locate c (.g186) = c.base+1016 := rfl
@[simp] theorem regs190 (c : Call) (t : State) :
    registers c t (.g190) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x5 = c.a.q.event 40 ∧ t.readReg64 .x6 = (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) ∧ t.readReg64 .x7 = c.a.q.state 688) := rfl
@[simp] theorem pc190 (c : Call)  :
    locate c (.g190) = c.base+1036 := rfl
@[simp] theorem regs191 (c : Call) (t : State) :
    registers c t (.g191) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x5 = c.a.q.event 40 ∧ t.readReg64 .x6 = (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) ∧ t.readReg64 .x7 = c.a.q.state 688) := rfl
@[simp] theorem pc191 (c : Call)  :
    locate c (.g191) = c.base+1044 := rfl
@[simp] theorem regs195 (c : Call) (t : State) :
    registers c t (.g195) = (t.readReg64 .x5 = c.a.q.event 48 ∧ t.readReg64 .x6 = (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) - c.a.q.event 40) &&& 0xfffffffffffffff8#64)) := rfl
@[simp] theorem pc195 (c : Call)  :
    locate c (.g195) = c.base+1064 := rfl
@[simp] theorem regs196 (c : Call) (t : State) :
    registers c t (.g196) = (True) := rfl
@[simp] theorem pc196 (c : Call)  :
    locate c (.g196) = c.base+1072 := rfl
@[simp] theorem regs198 (c : Call) (t : State) :
    registers c t (.g198) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc198 (c : Call)  :
    locate c (.g198) = c.base+1076 := rfl
@[simp] theorem regs199 (c : Call) (t : State) :
    registers c t (.g199) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc199 (c : Call)  :
    locate c (.g199) = c.base+1084 := rfl
@[simp] theorem regs200 (c : Call) (t : State) :
    registers c t (.g200) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc200 (c : Call)  :
    locate c (.g200) = c.base+1092 := rfl
@[simp] theorem regs202 (c : Call) (t : State) :
    registers c t (.g202) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24) := rfl
@[simp] theorem pc202 (c : Call)  :
    locate c (.g202) = c.base+1104 := rfl
@[simp] theorem regs203 (c : Call) (t : State) :
    registers c t (.g203) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc203 (c : Call)  :
    locate c (.g203) = c.base+1112 := rfl
@[simp] theorem regs205 (c : Call) (t : State) :
    registers c t (.g205) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 32) := rfl
@[simp] theorem pc205 (c : Call)  :
    locate c (.g205) = c.base+1124 := rfl
@[simp] theorem regs206 (c : Call) (t : State) :
    registers c t (.g206) = (t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 32) := rfl
@[simp] theorem pc206 (c : Call)  :
    locate c (.g206) = c.base+1132 := rfl
@[simp] theorem regs208 (c : Call) (t : State) :
    registers c t (.g208) = (True) := rfl
@[simp] theorem pc208 (c : Call)  :
    locate c (.g208) = c.base+1144 := rfl
@[simp] theorem regs210 (c : Call) (t : State) :
    registers c t (.g210) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8) := rfl
@[simp] theorem pc210 (c : Call)  :
    locate c (.g210) = c.base+1148 := rfl
@[simp] theorem regs211 (c : Call) (t : State) :
    registers c t (.g211) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc211 (c : Call)  :
    locate c (.g211) = c.base+1156 := rfl
@[simp] theorem regs212 (c : Call) (t : State) :
    registers c t (.g212) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc212 (c : Call)  :
    locate c (.g212) = c.base+1164 := rfl
@[simp] theorem regs214 (c : Call) (t : State) :
    registers c t (.g214) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc214 (c : Call)  :
    locate c (.g214) = c.base+1176 := rfl
@[simp] theorem regs215 (c : Call) (t : State) :
    registers c t (.g215) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0) := rfl
@[simp] theorem pc215 (c : Call)  :
    locate c (.g215) = c.base+1192 := rfl
@[simp] theorem regs217 (c : Call) (t : State) :
    registers c t (.g217) = (t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 56) := rfl
@[simp] theorem pc217 (c : Call)  :
    locate c (.g217) = c.base+1208 := rfl
@[simp] theorem regs219 (c : Call) (t : State) :
    registers c t (.g219) = (t.readReg64 .x0 = c.a.input) := rfl
@[simp] theorem pc219 (c : Call)  :
    locate c (.g219) = c.base+1220 := rfl
@[simp] theorem regs221 (c : Call) (t : State) :
    registers c t (.bad) = (True) := rfl
@[simp] theorem pc221 (c : Call)  :
    locate c (.bad) = c.base+1224 := rfl
@[simp] theorem regs224 (c : Call) (t : State) :
    registers c t (.ok) = (True) := rfl
@[simp] theorem pc224 (c : Call)  :
    locate c (.ok) = c.base+1232 := rfl
@[simp] theorem regs227 (c : Call) (t : State) :
    registers c t (.address) = (t.readReg64 .x0 = c.a.input) := rfl
@[simp] theorem pc227 (c : Call)  :
    locate c (.address) = c.base+1240 := rfl

end Libp2p.CheckEvent.ARM64
