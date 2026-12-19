import Proofs.CtlPruneARM64Slots

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


def retained (s : State) := { ScoreMeshLeave.ARM64.retained s with sp := 0 }

def kept (s t : State) :=
  retained t = retained s ∧
  (∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)) ∧
  (∀ j : BitVec 5, j ≠ 0 → j ≠ 1 → t.readVReg128 j = s.readVReg128 j)

structure Held (c : Call) (s t : State) (pos : Nat) (f : Fields) (dest : Word := c.a.cells) : Prop where
  live : t.status = .Running
  frame : Same c s t.mem
  keep : kept s t
  saved : Slots c s t.mem pos f dest

structure At (c : Call) (s t : State) (ip : Word) (pos : Nat) (f : Fields) (dest : Word := c.a.cells) : Prop extends Held c s t pos f dest where
  ipAt : t.pc = ip
  stack : t.sp = c.frame

def spill0 (c : Call) (s : State) := poke s.mem (c.frame) (s.readReg64 .x29)
def spill1 (c : Call) (s : State) := poke (spill0 c s) (c.frame+8) (c.caller)
def spill2 (c : Call) (s : State) := poke (spill1 c s) (c.frame+16) (c.a.request)
def spill3 (c : Call) (s : State) := poke (spill2 c s) (c.frame+24) (c.a.topics)
def spill4 (c : Call) (s : State) := poke (spill3 c s) (c.frame+32) (c.a.cells)
def spill5 (c : Call) (s : State) := poke (spill4 c s) (c.frame+40) (c.a.source)
def spill6 (c : Call) (s : State) := poke (spill5 c s) (c.frame+48) (word c.a.q.input.length)
def spill7 (c : Call) (s : State) := poke (spill6 c s) (c.frame+56) (0)
def spill8 (c : Call) (s : State) := poke (spill7 c s) (c.frame+64) (-1)
def spill9 (c : Call) (s : State) := poke (spill8 c s) (c.frame+72) (c.a.q.defaultMs)

theorem safe0 (e : Boundary c s) : Same c s (spill0 c s) :=
  Same.writeAt (x := c.frame) e (Same.refl c s) (.inl (.inl rfl)) _

theorem intact0 (e : Boundary c s) : Untouched c.a s.mem (view (spill0 c s)) :=
  (localUntouched (x := c.frame) e s.mem (.inl rfl) _)

theorem safe1 (e : Boundary c s) : Same c s (spill1 c s) :=
  Same.writeAt (x := c.frame+8) e (safe0 e) (.inl (.inr (.inl rfl))) _

theorem intact1 (e : Boundary c s) : Untouched c.a s.mem (view (spill1 c s)) :=
  (intact0 e).trans (localUntouched (x := c.frame+8) e (spill0 c s) (.inr (.inl rfl)) _)

theorem safe2 (e : Boundary c s) : Same c s (spill2 c s) :=
  Same.writeAt (x := c.frame+16) e (safe1 e) (.inl (.inr (.inr (.inl rfl)))) _

theorem intact2 (e : Boundary c s) : Untouched c.a s.mem (view (spill2 c s)) :=
  (intact1 e).trans (localUntouched (x := c.frame+16) e (spill1 c s) (.inr (.inr (.inl rfl))) _)

theorem safe3 (e : Boundary c s) : Same c s (spill3 c s) :=
  Same.writeAt (x := c.frame+24) e (safe2 e) (.inl (.inr (.inr (.inr (.inl rfl))))) _

theorem intact3 (e : Boundary c s) : Untouched c.a s.mem (view (spill3 c s)) :=
  (intact2 e).trans (localUntouched (x := c.frame+24) e (spill2 c s) (.inr (.inr (.inr (.inl rfl)))) _)

theorem safe4 (e : Boundary c s) : Same c s (spill4 c s) :=
  Same.writeAt (x := c.frame+32) e (safe3 e) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) _

theorem intact4 (e : Boundary c s) : Untouched c.a s.mem (view (spill4 c s)) :=
  (intact3 e).trans (localUntouched (x := c.frame+32) e (spill3 c s) (.inr (.inr (.inr (.inr (.inl rfl))))) _)

theorem safe5 (e : Boundary c s) : Same c s (spill5 c s) :=
  Same.writeAt (x := c.frame+40) e (safe4 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) _

theorem intact5 (e : Boundary c s) : Untouched c.a s.mem (view (spill5 c s)) :=
  (intact4 e).trans (localUntouched (x := c.frame+40) e (spill4 c s) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) _)

theorem safe6 (e : Boundary c s) : Same c s (spill6 c s) :=
  Same.writeAt (x := c.frame+48) e (safe5 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) _

theorem intact6 (e : Boundary c s) : Untouched c.a s.mem (view (spill6 c s)) :=
  (intact5 e).trans (localUntouched (x := c.frame+48) e (spill5 c s) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) _)

theorem safe7 (e : Boundary c s) : Same c s (spill7 c s) :=
  Same.writeAt (x := c.frame+56) e (safe6 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) _

theorem intact7 (e : Boundary c s) : Untouched c.a s.mem (view (spill7 c s)) :=
  (intact6 e).trans (localUntouched (x := c.frame+56) e (spill6 c s) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) _)

theorem safe8 (e : Boundary c s) : Same c s (spill8 c s) :=
  Same.writeAt (x := c.frame+64) e (safe7 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) _

theorem intact8 (e : Boundary c s) : Untouched c.a s.mem (view (spill8 c s)) :=
  (intact7 e).trans (localUntouched (x := c.frame+64) e (spill7 c s) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) _)

theorem safe9 (e : Boundary c s) : Same c s (spill9 c s) :=
  Same.writeAt (x := c.frame+72) e (safe8 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) _

theorem intact9 (e : Boundary c s) : Untouched c.a s.mem (view (spill9 c s)) :=
  (intact8 e).trans (localUntouched (x := c.frame+72) e (spill8 c s) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) _)

end Libp2p.CtlPrune.ARM64
