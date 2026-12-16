import Proofs.GSRpcX86_64Call
namespace Libp2p.GSRpc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem keptTrans (a : Kept s t) (z : GSAlloc.X86_64.Kept t u) : Kept s u := by
  unfold Kept at a ⊢
  unfold GSAlloc.X86_64.Kept at z
  simp_all



def Returned (b : Word) (s t : Cpu) (q : Request) :=
  t.rip = b+66 ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧ t.mem = allocated b s q

def Ready (s t : Cpu) (pc x : Word) (m : Mem) :=
  t.rip = pc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = x ∧ t.mem = m

def Writing (s t : Cpu) (pc x w : Word) (m : Mem) :=
  Ready s t pc x m ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rcx = w

theorem recordEq (a : Args b s t q) :
    GSAlloc.X86_64.events (b-2368) t q.heap = middle b s q := by
  unfold middle GSAlloc.X86_64.events
  have same : GSAlloc.X86_64.record (b-2368) t q.heap =
      GSAlloc.X86_64.record (b-2368) (nested s) q.heap := by
    funext x
    cases x <;> simp [GSAlloc.X86_64.record,GSAlloc.X86_64.arg,GSAlloc.X86_64.out,GSAlloc.X86_64.ptr,a.state,a.request,a.stack,nested,Cpu.setReg,Regs.set,Value.writeView,Regs.get]
  rw [same]

theorem invest (e : Boundary r b s q) (a : Args b s t q) :
    ∃ u, GSAlloc.X86_64.Segment r (b-2368) t (middle b s q) u ∧ Returned b s u q := by
  obtain ⟨u,sg,abi,_,mem,_⟩ := GSAlloc.X86_64.verified (boundary e a)
  unfold GSAlloc.X86_64.Run at sg
  rw [recordEq a] at sg
  have resultEq : u.mem = allocated b s q := by
    unfold allocated
    rw [←a.memory,←a.state,←a.request]
    exact mem

  exact ⟨u,sg,abi.2.1.trans (target a),abi.2.2.2,keptTrans a.regs abi.1,
    by rw [abi.2.2.1,a.stack,slotEq],resultEq⟩

end Libp2p.GSRpc.X86_64
