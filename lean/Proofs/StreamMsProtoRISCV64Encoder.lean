import Proofs.StreamMsProtoRISCV64Start
noncomputable section
namespace Libp2p.StreamMsProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open StreamQueue (Bytes Clear)


theorem endsAt {base stop : Address} {xs} (run : MsProtoPut.RISCV64.FirstReturn base stop s xs t) :
    t.regs.get? .PC = some stop := by
  induction run with
  | done _ h => exact h
  | next _ _ _ _ _ _ _ _ ih => exact ih

private theorem fetch_injective {x y : MsProtoPut.RISCV64.Encoding} (same : MsProtoPut.RISCV64.Encoding.fetchResult x = MsProtoPut.RISCV64.Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [MsProtoPut.RISCV64.Encoding.fetchResult]

private theorem encoderDet {base stop : Address} {s t : Machine} {trace : List MsProtoPut.RISCV64.Observation}
    (a : MsProtoPut.RISCV64.FirstReturn base stop s trace t) {u : Machine} {other : List MsProtoPut.RISCV64.Observation}
    (b : MsProtoPut.RISCV64.FirstReturn base stop s other u) : t = u := by
  induction a generalizing u other with
  | done _ returned =>
    cases b with
    | done => exact rfl
    | next _ notReturned => exact False.elim (notReturned returned)
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases b with
    | done _ returned => exact False.elim (beforeReturn returned)
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail'

theorem encoderUnique (h : Encoder c s t) (g : Encoder c s u) : t = u := by
  exact encoderDet h g

def Encoded (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some (c.base+56) ∧ t.regs.get? .x2 = some c.frame ∧
  t.mem = (encoded c p s).mem ∧ Frame p c.localBytes s t ∧
  loadWord p (encoded c p s) (c.frame+8) = c.caller ∧
  loadWord p t (c.frame+16) = c.state ∧ loadWord p t (c.frame+24) = word c.q.stream ∧
  loadWord p t c.buf = word c.q.frame.length

theorem encoder (e : Boundary c p s) (f : Stable p s t) (h : EncodeArgs c p s t) :
    ∃ u, Encoder c t u ∧ Encoded c p s u := by
  have en := e.encode t h
  obtain ⟨u,run,st,_,mem⟩ := MsProtoPut.RISCV64.call en
  obtain ⟨v,rv,safe,_⟩ := (show MsProtoPut.RISCV64.MemoryClaim from
    MsProtoPut.RISCV64.equal.memorySafety) _ _ _ _ _ _ _ _ en
  cases encoderUnique (c:=c) run.serial rv
  obtain ⟨_,_,sp,_,_,_,eq,_⟩ := h
  have out := mem.trans (encoderEq e eq)
  have stable : Stable p t u := by
    refine ⟨?_,st.tags,st.effects,st.cycles,st.choices,st.memory⟩
    intro r keep
    exact st.registers r (by cases r <;> first | exact keep | contradiction)
  have frame : Frame p (Bytes c.buf 144) t u :=
    fun a ha => safe a (fun i hi => ha _ ⟨i,hi,rfl⟩)
  have fp : Frame p c.localBytes s u :=
    ((spillFrame e).change eq).trans (frame.weaken (fun _ j => .inr j))
  obtain ⟨lr,ptr,stream,_⟩ := spillWords e eq
  refine ⟨u,run.serial,f.trans stable,endsAt run.serial,(st.registers .x2 rfl).trans sp,out,fp,?_,?_,?_,
    (output e out).1⟩
  · rw [←show loadWord p u = loadWord p (encoded c p s) from GSAlloc.RISCV64.sameRead p out]
    exact (frame.wordEq (e.bufferApart _ (.inl rfl) (by unfold Call.buf; bv_omega))).trans lr
  · exact (frame.wordEq (e.bufferApart _ (.inr (.inl rfl)) (by unfold Call.buf; bv_omega))).trans ptr
  · exact (frame.wordEq (e.bufferApart _ (.inr (.inr (.inl rfl))) (by unfold Call.buf; bv_omega))).trans stream
end Libp2p.StreamMsProto.RISCV64
