import Proofs.FanoutListRISCV64Slots
import Proofs.FanoutListRISCV64Recorded
noncomputable section

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


structure Held (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  frame : Same c p s t
  saved : Slots c s (view p t)

structure At (c : Call) (p : Mapping) (s t : Machine) (ip : Word) : Prop extends Held c p s t where
  ipAt : t.regs.get? .PC = some ip
  stack : t.regs.get? .x2 = some c.frame

structure Entered (c : Call) (p : Mapping) (s t : Machine) : Prop extends
    At c p s t (if c.a.q.previous = 0 then c.base+64 else c.base+196) where
  fresh : Started c.a (view p t)
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list

theorem Live.atPC {i : Fin 60} (l : Live c p s t i) :
    t.regs.get? .PC = some (sitePC c.base i) := l.pc

theorem store_view (e : Boundary c p s) (b : Word) (i : Fin 60) (t : Machine) (a v : Word) :
    view p (storeAdvanced p b i t a v) = (view p t).write64 a v := writeView e t a v

theorem store_frame (e : Boundary c p s) {b : Word} {i : Fin 60} {x v : Word}
    (h : Same c p s t) (w : c.writable x) :
    Same c p s (storeAdvanced p b i t x v) := h.store e w v

theorem kept_view (b : Word) (i : Fin 60) (t : Machine) (reg : Register)
    (v : RegisterType reg) : view p (advanceRegister b i t reg v) = view p t := rfl

theorem localUntouched (e : Boundary c p s) (m : Arm64.Memory) (w : c.localWord x) (v : Word) :
    Untouched c.a m (m.write64 x v) :=
  fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ w _ hx) hy)

end Libp2p.FanoutList.RISCV64
