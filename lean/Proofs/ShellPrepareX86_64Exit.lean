import Proofs.ShellPrepareX86_64Option
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPrepare.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}


structure Closing (b : Word) (s : Cpu) (rc : Code) (v : Cpu) : Prop where
  pc : v.rip = b+114
  live : v.ms = none
  stack : v.regs.rsp = frame s
  kept : Retained s v
  saved : Saved s v.mem
  value : v.mem.readSize .q (output s) = rc.setWidth 64

theorem chain {xs ys : List Observation} (m : Single r b u xs v) (n : Single r b v ys t) :
    Single r b u (xs ++ ys) t := by
  have join : Segment r b u (xs ++ ys) t := by
    have h := m.1
    clear m
    induction h with
    | stop => exact n.1
    | next i pc live fetch grant exec tail ih =>
      exact .next i pc live fetch grant exec (ih n)
  exact ⟨join,fun z g => segment_unique g join rfl⟩

def epilogue : List (Fin 32) := [29,30,31]

theorem close (e : Boundary r b s) (h : Closing b s rc v) :
    ∃ t, Single r b v (exitTrace b s) t ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = v.mem := by
  have im := loaded e h.saved.1
  have ra := h.saved.1.read (p:=s.regs.rsp) (fun _ hp ho => (e.separate _ ho).2.1 hp)
  have validRet := e.canonicalRet
  have stack := h.stack
  have pc := h.pc
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ := h.kept
  simp [frame,ret,BitVec.sub_eq_add_neg] at validRet stack pc
  apply execute e (xs:=epilogue)
  simp [epilogue,exitTrace,Preserved,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,requestPtr,output,resume,child,ret,word,api,BitVec.sub_eq_add_neg,
    pc,stack,im,h.live,ra,validRet,e.retR,a0,a1,a2,a3,a4,a5,a6,a7,a8]

theorem done {xs : List Observation} {ans : Result} (e : Boundary r b s)
    (seg : Single r b u xs v) (h : Closing b s rc v) (ha : ans.value = rc.setWidth 64) :
    ∃ t, Single r b u (xs ++ exitTrace b s) t ∧ Preserved s t ∧ Output s t ans ∧ Footprint s t := by
  obtain ⟨t,g,abi,status,mem⟩ := close e h
  refine ⟨t,chain seg g,abi,⟨status,?_⟩,?_⟩
  · rw [mem,h.value,ha]
  · unfold Footprint
    rw [mem]
    exact h.saved.1

end Libp2p.ShellPrepare.X86_64
