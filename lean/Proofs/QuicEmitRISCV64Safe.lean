import Requirements.QuicEmitRISCV64Equal
import Proofs.QuicEmitReady
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

theorem covered (b base stack input output : Word) (q : Request) (e : Edge)
    (valid : Ready q e.cursor) (ok : e.ok q) :
    ∀ o ∈ traceAt b base stack input output q e, SiteSafe base stack input output q o := by
  obtain ⟨op,c⟩ := e
  change Ready q c at valid
  have grant0 : Within base stack input output q (input) :=
    Or.inr (Or.inr (by simp))
  have grant1 : Within base stack input output q (input+8#64) :=
    Or.inr (Or.inr (by simp))
  have grant2 : Within base stack input output q (base+1288#64) :=
    .inl ⟨1288,(stateField q 1288 (by decide) (by decide)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
  have grant3 : Within base stack input output q (base+1504#64) :=
    .inl ⟨1504,(stateField q 1504 (by decide) (by decide)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
  have grant6 : Within base stack input output q (output) :=
    Or.inr (Or.inr (by simp))
  have grant9 : Within base stack input output q (stack) :=
    .inr (.inl ⟨0,by decide,by decide,by simp [word]⟩)
  have grant10 : Within base stack input output q (stack+112#64) :=
    .inr (.inl ⟨112,by decide,by decide,by simp [word]⟩)
  have grant11 : Within base stack input output q (stack+120#64) :=
    .inr (.inl ⟨120,by decide,by decide,by simp [word]⟩)
  have grant12 : Within base stack input output q (stack+128#64) :=
    .inr (.inl ⟨128,by decide,by decide,by simp [word]⟩)
  have grant13 : Within base stack input output q (stack+136#64) :=
    .inr (.inl ⟨136,by decide,by decide,by simp [word]⟩)
  have grant14 : Within base stack input output q (stack+16#64) :=
    .inr (.inl ⟨16,by decide,by decide,by simp [word]⟩)
  have grant15 : Within base stack input output q (stack+24#64) :=
    .inr (.inl ⟨24,by decide,by decide,by simp [word]⟩)
  have grant16 : Within base stack input output q (stack+32#64) :=
    .inr (.inl ⟨32,by decide,by decide,by simp [word]⟩)
  have grant17 : Within base stack input output q (stack+40#64) :=
    .inr (.inl ⟨40,by decide,by decide,by simp [word]⟩)
  have grant18 : Within base stack input output q (stack+48#64) :=
    .inr (.inl ⟨48,by decide,by decide,by simp [word]⟩)
  have grant19 : Within base stack input output q (stack+56#64) :=
    .inr (.inl ⟨56,by decide,by decide,by simp [word]⟩)
  have grant20 : Within base stack input output q (stack+64#64) :=
    .inr (.inl ⟨64,by decide,by decide,by simp [word]⟩)
  have grant21 : Within base stack input output q (stack+72#64) :=
    .inr (.inl ⟨72,by decide,by decide,by simp [word]⟩)
  have grant22 : Within base stack input output q (stack+8#64) :=
    .inr (.inl ⟨8,by decide,by decide,by simp [word]⟩)
  have grant23 : Within base stack input output q (stack+80#64) :=
    .inr (.inl ⟨80,by decide,by decide,by simp [word]⟩)
  have grant24 : Within base stack input output q (stack+88#64) :=
    .inr (.inl ⟨88,by decide,by decide,by simp [word]⟩)
  have grant25 : Within base stack input output q (stack+96#64) :=
    .inr (.inl ⟨96,by decide,by decide,by simp [word]⟩)
  have grant26 : Within base stack input output q (base+(word q.slot+16#64)) :=
    .inl ⟨(q.slot+16),(streamField q 16 (by decide) (by decide)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
  have grant27 : Within base stack input output q (base+(word q.slot+24#64)) :=
    .inl ⟨(q.slot+24),(streamField q 24 (by decide) (by decide)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
  have grant28 : Within base stack input output q (base+(word q.slot+360#64)) :=
    .inl ⟨(q.slot+360),(streamField q 360 (by decide) (by decide)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
  have grant29 : Within base stack input output q (base+(word q.slot+88#64)) :=
    .inl ⟨(q.slot+88),(streamField q 88 (by decide) (by decide)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
  cases op with
  | start =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | resetting =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | normal =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | unbound =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | resetCall =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | resetFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | resetDone =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | kill =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | openedAlready =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | openCall =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | openFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | handleCall =>
    have room : 32 ≤ c.room.toNat := reserveSize valid (r:=opening c) rfl ok
    have grant7 : Within base stack input output q (base+(word q.events+(word c.pos+16#64))) :=
      .inl ⟨(q.events+(c.pos+16)),(recordField valid 16 (by decide) (by omega)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant7]
  | tag =>
    have room : 32 ≤ c.room.toNat := reserveSize valid (r:=opening c) rfl ok
    have grant8 : Within base stack input output q (base+(word q.events+(word c.pos+24#64))) :=
      .inl ⟨(q.events+(c.pos+24)),(recordField valid 24 (by decide) (by omega)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant8]
  | waitWire =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | ready =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | empty =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | stalled h rest =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | roomCall h rest =>
    obtain ⟨eq,_,head8,head16⟩ := headFacts valid (h:=h) (xs:=rest) ok.1
    have grant4 : Within base stack input output q (base+(c.head+16#64)) :=
      .inl ⟨(h.heap.offset.toNat+16),head16,by rw [eq]; simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,← BitVec.add_assoc]⟩
    have grant5 : Within base stack input output q (base+(c.head+8#64)) :=
      .inl ⟨(h.heap.offset.toNat+8),head8,by rw [eq]; simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,← BitVec.add_assoc]⟩
    simp only [traceAt,code]
    repeat' split
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant4,grant5]
  | roomFull h rest =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | writeCall h rest =>
    simp only [traceAt,code]
    repeat' split
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | takeCall h rest =>
    have room : 40 < c.room.toNat := Nat.lt_of_not_ge ok.2.1
    have grant7 : Within base stack input output q (base+(word q.events+(word c.pos+16#64))) :=
      .inl ⟨(q.events+(c.pos+16)),(recordField valid 16 (by decide) (by omega)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
    have grant8 : Within base stack input output q (base+(word q.events+(word c.pos+24#64))) :=
      .inl ⟨(q.events+(c.pos+24)),(recordField valid 24 (by decide) (by omega)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant7,grant8]
  | advance h rest =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | noFin =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | finSent =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | closeCall =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | closeFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | closeDone =>
    have room : 24 ≤ c.room.toNat := reserveSize valid (r:=closing c) rfl ok
    have grant7 : Within base stack input output q (base+(word q.events+(word c.pos+16#64))) :=
      .inl ⟨(q.events+(c.pos+16)),(recordField valid 16 (by decide) (by omega)),by simp [word,BitVec.ofNat_add,← BitVec.add_assoc]⟩
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant7]
  | both =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | one =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | success =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | blocked =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | returnOk =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]
  | returnFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc, grant0,grant1,grant2,grant3,grant6,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25,grant26,grant27,grant28,grant29]

end Libp2p.QuicEmit.RISCV64
