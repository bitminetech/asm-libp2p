import Proofs.HeapFreeX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
import Proofs.GSSendExtX86_64Memory
namespace Libp2p.GSSendExt.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem below (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q x y f) = decide (x < y) := by
  have h := OnStreamClose.X86_64.aeFlag f x y
  simp [Cc.eval,BitVec.lt_def] at h ⊢
  exact h



def AtPC (s t : Cpu) (loc : Word) (m : Mem) :=
  t.rip = loc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧ t.mem = m

def Start (s t : Cpu) (loc : Word) :=
  AtPC s t loc (spills s) ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi

structure Args (s t : Cpu) (dest resume : Word) (m : Mem) : Prop where
  pc : t.rip = dest
  live : t.ms = none
  regs : Kept s t
  stack : t.regs.rsp = frame s
  memory : t.mem = m
  state : t.regs.rdi = s.regs.rdi
  request : t.regs.rsi = s.regs.rsi
  link : ret t = resume

theorem beginSend (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s) t ∧ Start s t (if q.enabled = 0 then b+97 else b+25) := by
  have first := flag e
  have h := (e.grants _ (flagSlot e.valid)).1
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))

  have one := changed (unchanged s.mem (localBytes s)) (slot s) s.regs.rdi
    (fun _ z => stackRange (j:=8) (by decide) (by rw [slotEq] at z;exact z))
  have im0 := loaded e (widen one (fun _ z => .inl z))
  have g0 := (e.stack _ (.inr (.inl rfl))).2
  have g1 := (e.stack _ (.inr (.inr rfl))).2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot] at im im0 first g0 g1 h
  have can := e.exitPC
  simp [BitVec.add_assoc] at can
  let path : List (Fin 27) := [0, 1, 2, 3, 4, 5]
  have all : Located b s path ∧ trace s path = initial b s ∧
      (∀ o ∈ initial b s, permits r o) ∧
      Start s (roll s path) (if q.enabled = 0 then b+97 else b+25) := by
    by_cases cfg : q.enabled = 0#64 <;> simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      e.codeImage,e.entry,e.live,Kept,initial,im,im0,first,g0,g1,h,can,AtPC,Start,cfg]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSSendExt.X86_64
