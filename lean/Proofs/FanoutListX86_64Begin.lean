import Proofs.FanoutListX86_64Slots

namespace Libp2p.FanoutList.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def kept (s : Cpu) := (s.regs.rbx,s.regs.rbp,s.regs.r12,s.regs.r13,s.regs.r14,s.regs.r15,
  s.fsBase,s.gsBase,s.xmm,s.mxcsr,s.mmx)

structure Held (c : Call) (s t : Cpu) : Prop where
  live : t.ms = none
  frame : Same c s t.mem
  keep : kept t = kept s
  saved : Slots c s (view t.mem)

structure At (c : Call) (s t : Cpu) (ip : Word) : Prop extends Held c s t where
  ipAt : t.rip = ip
  stack : t.regs.rsp = c.frame

structure Entered (c : Call) (s t : Cpu) : Prop extends
    At c s t (if c.a.q.previous = 0 then c.base+77 else c.base+219) where
  fresh : Started c.a (view t.mem)
  peers : t.regs.rdi = c.a.peers
  column : t.regs.rsi = c.a.column
  transfer : t.regs.rdx = c.a.transfer
  list : t.regs.rcx = c.a.list

def spill0 (c : Call) (s : Cpu) := poke s.mem (c.frame) (c.a.peers)
def spill1 (c : Call) (s : Cpu) := poke (spill0 c s) (c.frame+8) (c.a.column)
def spill2 (c : Call) (s : Cpu) := poke (spill1 c s) (c.frame+16) (c.a.transfer)
def spill3 (c : Call) (s : Cpu) := poke (spill2 c s) (c.frame+24) (c.a.list)
def spill4 (c : Call) (s : Cpu) := poke (spill3 c s) (c.frame+32) (c.a.topic)
def spill5 (c : Call) (s : Cpu) := poke (spill4 c s) (c.frame+40) (c.a.drbg)
def spill6 (c : Call) (s : Cpu) := poke (spill5 c s) (c.frame+48) (word c.a.q.count)
def spill7 (c : Call) (s : Cpu) := poke (spill6 c s) (c.frame+56) (word c.a.q.degree)

theorem safe0 (e : Boundary rights c s) : Same c s (spill0 c s) :=
  Same.writeAt (x := c.frame) e (Same.refl c s) (.inl (.inl rfl)) _

theorem intact0 (e : Boundary rights c s) : Untouched c.a (view s.mem) (view (spill0 c s)) :=
  (localUntouched (x := c.frame) e s.mem (.inl rfl) _)

theorem safe1 (e : Boundary rights c s) : Same c s (spill1 c s) :=
  Same.writeAt (x := c.frame+8) e (safe0 e) (.inl (.inr (.inl rfl))) _

theorem intact1 (e : Boundary rights c s) : Untouched c.a (view s.mem) (view (spill1 c s)) :=
  (intact0 e).trans (localUntouched (x := c.frame+8) e (spill0 c s) (.inr (.inl rfl)) _)

theorem safe2 (e : Boundary rights c s) : Same c s (spill2 c s) :=
  Same.writeAt (x := c.frame+16) e (safe1 e) (.inl (.inr (.inr (.inl rfl)))) _

theorem intact2 (e : Boundary rights c s) : Untouched c.a (view s.mem) (view (spill2 c s)) :=
  (intact1 e).trans (localUntouched (x := c.frame+16) e (spill1 c s) (.inr (.inr (.inl rfl))) _)

theorem safe3 (e : Boundary rights c s) : Same c s (spill3 c s) :=
  Same.writeAt (x := c.frame+24) e (safe2 e) (.inl (.inr (.inr (.inr (.inl rfl))))) _

theorem intact3 (e : Boundary rights c s) : Untouched c.a (view s.mem) (view (spill3 c s)) :=
  (intact2 e).trans (localUntouched (x := c.frame+24) e (spill2 c s) (.inr (.inr (.inr (.inl rfl)))) _)

theorem safe4 (e : Boundary rights c s) : Same c s (spill4 c s) :=
  Same.writeAt (x := c.frame+32) e (safe3 e) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) _

theorem intact4 (e : Boundary rights c s) : Untouched c.a (view s.mem) (view (spill4 c s)) :=
  (intact3 e).trans (localUntouched (x := c.frame+32) e (spill3 c s) (.inr (.inr (.inr (.inr (.inl rfl))))) _)

theorem safe5 (e : Boundary rights c s) : Same c s (spill5 c s) :=
  Same.writeAt (x := c.frame+40) e (safe4 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) _

theorem intact5 (e : Boundary rights c s) : Untouched c.a (view s.mem) (view (spill5 c s)) :=
  (intact4 e).trans (localUntouched (x := c.frame+40) e (spill4 c s) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) _)

theorem safe6 (e : Boundary rights c s) : Same c s (spill6 c s) :=
  Same.writeAt (x := c.frame+48) e (safe5 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) _

theorem intact6 (e : Boundary rights c s) : Untouched c.a (view s.mem) (view (spill6 c s)) :=
  (intact5 e).trans (localUntouched (x := c.frame+48) e (spill5 c s) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) _)

theorem safe7 (e : Boundary rights c s) : Same c s (spill7 c s) :=
  Same.writeAt (x := c.frame+56) e (safe6 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) _

theorem intact7 (e : Boundary rights c s) : Untouched c.a (view s.mem) (view (spill7 c s)) :=
  (intact6 e).trans (localUntouched (x := c.frame+56) e (spill6 c s) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) _)

def stamped (c : Call) (s : Cpu) := poke (spill7 c s) (c.a.topic+304) c.a.q.now

theorem stampedSafe (e : Boundary rights c s) : Same c s (stamped c s) :=
  Same.writeAt e (safe7 e) (.inr (.inl rfl)) _

theorem stampedInput (e : Boundary rights c s) : Started c.a (view (stamped c s)) := by
  rw [stamped,writeView]
  exact (intact7 e).start e.geometry e.inputs

theorem stampedSlots (e : Boundary rights c s) : Slots c s (view (stamped c s)) := by
  simp only [stamped,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,writeView]
  exact (savedWords e _).edit e (.inl rfl) _

end Libp2p.FanoutList.X86_64
