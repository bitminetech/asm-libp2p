import Models.ShellDropX86_64WindowsTrace
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellDropX86_64WindowsMemory
namespace Libp2p.ShellDrop.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {l : Lease} {q : Request}
open ShellConnEvent

theorem execute {xs : List (Fin 31)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s l q) (h : Located b v xs ∧ trace v xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll v xs)) :
    ∃ u, Single r b v es u ∧ post u := by
  obtain ⟨l,tr,ok,o⟩ := h
  subst es
  have g := l.run e.code ok
  exact ⟨_,⟨g,fun _ other => segment_unique other g rfl⟩,o⟩


def Checked (b : Word) (s : Cpu) (q : Request) (v : Cpu) : Prop :=
  v.rip = (if Fits q then b+31 else b+100) ∧ v.ms = none ∧ Kept s v ∧ v.regs.rsp = frame s ∧
  v.mem = s.mem ∧ v.regs.rdi = entry s ∧ v.regs.rsi = events s ∧
  v.regs.rdx = errorPtr s ∧ v.regs.r8 = word q.cursor ∧
  v.regs.r9 = word q.count ∧ v.regs.rcx = 32

theorem check (e : Boundary r b s l q) :
    ∃ v, Single r b s (checkTrace b s) v ∧ Checked b s q v := by
  have r0 := e.read _ _ .extent
  have v0 := e.fields _ _ .extent
  have r1 := e.read _ _ .offset
  have v1 := e.fields _ _ .offset
  have r2 := e.read _ _ .count
  have v2 := e.fields _ _ .count
  have branch : canonical (b+100#64) = true := e.targets 100 (by decide)
  have below (f : Flags) : Cc.eval .b (Flags.sub .q (BitVec.ofNat 64 q.room) 32 f) =
        decide (¬Fits q) := by
    rw [ShellSize.X86_64.condition_below]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq,← room_test e.valid, Nat.not_le];rfl)
  have lt : q.room % 18446744073709551616 < 32 ↔ ¬Fits q := by
    rw [← room_test e.valid, Nat.not_le]
    rfl
  simp [entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,ret,link] at r0 r1 r2 v0 v1 v2
  apply execute e (xs:=checkPath)
  by_cases ok : Fits q <;> simp [Checked,checkPath,checkTrace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,ret,link,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 3#64 = 3#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),
    e.start,e.running,r0,r1,r2,v0,v1,v2,below,lt,ok,branch,e.codeImage,cursor_eq,room_eq e.valid]
  all_goals try simp [branch,ok,lt]

end Libp2p.ShellDrop.X86_64.Windows
