import Proofs.OnStreamCloseX86_64Ready
import Proofs.GSPushX86_64Restore

namespace Libp2p.GSPush.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



def Probe (s t : Cpu) (pc : Val) :=
  t.rip = pc ∧ t.ms = none ∧ t.mem = s.mem ∧ Kept s t ∧ t.regs.rsp = slot s ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi

def Selected (s t : Cpu) (q : Request) :=
  t.regs.rax = stream s.regs.rdi q ∧ t.regs.rcx = q.queued

theorem over (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y < x) := by
  change (Cc.eval .ae (Flags.sub .q x y f) && !Cc.eval .e (Flags.sub .q x y f)) = _
  rw [OnStreamClose.X86_64.aeFlag,PeerEvict.X86_64.zeroCompare]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.lt_def,←BitVec.toNat_inj]
  omega

theorem streamAddr (q : Request) (s : Cpu) :
    word q.table + (q.outbound * 368#64 + s.regs.rdi) = stream s.regs.rdi q := by
  rw [←BitVec.add_assoc,show word q.table + q.outbound * 368#64 = word (GSPush.slot q) from slotAddr q,
    BitVec.add_comm]
  rfl

end Libp2p.GSPush.X86_64
