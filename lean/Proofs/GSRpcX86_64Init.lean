import Proofs.HeapFreeX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
import Proofs.GSRpcX86_64Read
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



structure Args (b : Val) (s t : Cpu) (q : Request) : Prop where
  pc : t.rip = b-2368
  live : t.ms = none
  memory : t.mem = saved b s q
  regs : Kept s t
  stack : t.regs.rsp = frame s
  state : t.regs.rdi = s.regs.rdi
  request : t.regs.rsi = s.regs.rsi


theorem below (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q x y f) = decide (x < y) := by
  have h := OnStreamClose.X86_64.aeFlag f x y
  simp [Cc.eval,BitVec.lt_def] at h ⊢
  exact h


def Counting (s t : Cpu) (pc x y : Word) (m : Mem) :=
  t.rip = pc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
    t.regs.rdx = x ∧ t.regs.rcx = y ∧ t.mem = m

theorem beginHeader (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s) t ∧ Counting s t (b+24) q.length (q.length+1) (spills s) := by
  have first := (prior e (x:=s.regs.rsi+16) (fun _ z => requestRange (j:=16) (by decide) z)).trans e.fields.length
  have h := (e.request 16 (by decide) (by decide)).1
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))

  have one := changed (unchanged s.mem (localBytes s)) (slot s) s.regs.rdi
    (fun _ z => stackRange (j:=8) (by decide) (by rw [slotEq] at z;exact z))
  have im0 := loaded e (widen one (fun _ z => .inl z))
  have g0 := (e.stack _ (.inr (.inl rfl))).2
  have g1 := (e.stack _ (.inr (.inr rfl))).2
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot] at im im0 first g0 g1 h
  let path : List (Fin 57) := [0, 1, 2, 3, 4, 5]
  have all : Located b s path ∧ trace s path = initial b s ∧
      (∀ o ∈ initial b s, permits r o) ∧
      Counting s (roll s path) (b+24) q.length (q.length+1) (spills s) := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      e.codeImage,e.entry,e.live,Kept,initial,Counting,im,im0,first,g0,g1,h]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSRpc.X86_64
