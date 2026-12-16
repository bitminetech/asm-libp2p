import Proofs.YamuxStreamRISCV64Return
import Proofs.YamuxStreamRISCV64Calls
import Proofs.YamuxStreamRISCV64Ack
import Proofs.YamuxStreamRISCV64Select
import Proofs.YamuxStreamRISCV64Admit
import Proofs.YamuxStreamRISCV64Reset
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)


def Complete (c : Call) (p : Mapping) (s t : Machine) (xs : List Block) :=
  ∃ v, Chain c p t v xs ∧ Stable p s v ∧ v.regs.get? .PC = some c.caller ∧
    v.regs.get? .x2 = some c.stack ∧ v.regs.get? .x1 = some c.caller ∧
    v.regs.get? .x10 = some 0#64 ∧ Delta p c.owned s v ∧ Delta p c.scratch (result c p s) v

theorem extendCode {xs : List Block} {path : List Observation}
    (part : Segment c.base c.caller t path u) (next : Complete c p s u xs) :
    Complete c p s t (.code path :: xs) := by
  obtain ⟨v,run,h⟩ := next
  exact ⟨v,⟨u,part,run⟩,h⟩

theorem extendCall {xs : List Block} {k : Block}
    (part : Piece c p t u k) (next : Complete c p s u xs) :
    Complete c p s t (k :: xs) := by
  obtain ⟨v,run,h⟩ := next
  exact ⟨v,⟨u,part,run⟩,h⟩

theorem done (e : Boundary c p s) {w : Machine} (l : Live c p s t 62)
    (sp : t.regs.get? .x2 = some c.frame) (mem : t.mem = w.mem)
    (d : Delta p c.rest (spills c p s) w) (ok : Delta p c.scratch (result c p s) w) :
    Complete c p s t (finish c) := by
  obtain ⟨u,ret,h,pc,rsp,ra,status,last⟩ := restore e l sp (d.same mem)
  exact ⟨u,⟨u,ret,rfl⟩,h,pc,rsp,ra,status,(ownedChange e d).same (last.trans mem),ok.same (last.trans mem)⟩

theorem protocol (e : Boundary c p s) (l : Live c p s t 60)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (o : t.regs.get? .x12 = some c.actions) (dec : decideFrame c.q = .protocolError) :
    Complete c p s t (rejected c) := by
  obtain ⟨v,part,live,memory,stk⟩ := stepReject e l mem sp o
  refine extendCode part (done e live stk memory (outputChange e (foundRest e) _) ?_)
  rw [result,reference,dec]
  exact publish e (foundTemp e) _

theorem resetDone (e : Boundary c p s) {w : Machine} (l : Live c p s t 55)
    (mem : t.mem = w.mem) (sp : t.regs.get? .x2 = some c.frame)
    (syn : c.q.side = 0) (miss : lookup c.q c.q.side = 0) (valid : peerID c.q = true)
    (dec : decideFrame c.q = .reset) (input : ResetInput c p s w)
    (st : Delta p c.rest (spills c p s) w)
    (co : loadWord p w (c.frame+64) = c.state+conn c.q)
    (ok : Delta p c.scratch (storeWord p s c.actions 0) w) :
    Complete c p s t (queued c) := by
  obtain ⟨u,part,h,⟨pc,ra,rsp,x,y⟩,mu⟩ := stepReset e l mem sp co
  have inp : ResetInput c p s u := by unfold ResetInput; rw [mu]; exact input
  have entry := e.resetEntry syn miss valid u h pc ra rsp x y inp
  obtain ⟨v,run,lv,sv,g,eq⟩ := runReset e h entry (st.same mu) (ok.same mu) dec rsp
  obtain ⟨w',jmp,lw,last,sw⟩ := stepResumeReset (w:=v) e lv rfl sv
  exact extendCode part (extendCall run (extendCode jmp (done e lw sw last g eq)))

theorem outbound (e : Boundary c p s) (l : Live c p s t 20)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (o : t.regs.get? .x12 = some c.actions)
    (val : t.regs.get? .x13 = some (lookup c.q c.q.side)) (ord : c.q.side ≠ 0) :
    Complete c p s t (ordinary c) := by
  obtain ⟨x,part,lx,mx,sx,ox⟩ := stepCheck e l mem sp o val
  unfold ordinary
  apply extendCode part
  by_cases miss : lookup c.q c.q.side = 0
  · rw [if_neg (show ¬ (lookup c.q c.q.side ≠ 0#64) from fun g => g miss)] at lx
    rw [if_pos miss]
    obtain ⟨u,p',h,k,z⟩ := stepOther e lx mx sx ox
    obtain ⟨v,run,lv,mv,sv⟩ := otherFind e h k z (e.otherEntry ord miss u h k z)
    obtain ⟨w,jmp,lw,mw,sw⟩ := stepResumeOther e lv mv sv
    refine extendCode p' (extendCall run (extendCode jmp (done e lw sw mw (secondRest e) ?_)))
    rw [result,reference,secondTry e.valid ord miss]
    exact publish e (switchTemp e) _
  · rw [if_pos (show lookup c.q c.q.side ≠ 0#64 from miss)] at lx
    rw [if_neg miss]
    refine done e lx sx mx (foundRest e) ?_
    rw [result,reference,firstHit e.valid ord miss]
    exact publish e (queryTemp e) _

end Libp2p.YamuxStream.RISCV64
