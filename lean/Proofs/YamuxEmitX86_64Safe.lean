import Requirements.YamuxEmitX86_64Equal
import Proofs.YamuxEmitReady
namespace Libp2p.YamuxEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
theorem covered (b base stack input output result : Word) (q : Request) (e : Edge)
    (valid : Ready q e.cursor) (ok : e.ok q) :
    ∀ o ∈ traceAt b base stack input output result q e, SiteSafe base stack input output result q o := by
  obtain ⟨op,c⟩ := e
  change Ready q c at valid
  have grant0 : Within base stack input output result q (input) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant1 : Within base stack input output result q (input+16#64) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant2 : Within base stack input output result q (input+24#64) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant3 : Within base stack input output result q (input+8#64) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant4 : Within base stack input output result q (base+(word q.conn+1536#64)) 8 :=
    .inl ⟨rfl,q.conn+1536,backlogField valid,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant7 : Within base stack input output result q (result) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant8 : Within base stack input output result q (stack) 8 :=
    .inr (.inl ⟨0,by decide,by simp [word]⟩)
  have grant9 : Within base stack input output result q (stack+104#64) 8 :=
    .inr (.inl ⟨104,by decide,by simp [word]⟩)
  have grant10 : Within base stack input output result q (stack+112#64) 8 :=
    .inr (.inl ⟨112,by decide,by simp [word]⟩)
  have grant11 : Within base stack input output result q (stack+120#64) 8 :=
    .inr (.inl ⟨120,by decide,by simp [word]⟩)
  have grant12 : Within base stack input output result q (stack+128#64) 8 :=
    .inr (.inl ⟨128,by decide,by simp [word]⟩)
  have grant13 : Within base stack input output result q (stack+136#64) 8 :=
    .inr (.inl ⟨136,by decide,by simp [word]⟩)
  have grant14 : Within base stack input output result q (stack+144#64) 8 :=
    .inr (.inl ⟨144,by decide,by simp [word]⟩)
  have grant15 : Within base stack input output result q (stack+152#64) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant16 : Within base stack input output result q (stack+16#64) 8 :=
    .inr (.inl ⟨16,by decide,by simp [word]⟩)
  have grant17 : Within base stack input output result q (stack+24#64) 8 :=
    .inr (.inl ⟨24,by decide,by simp [word]⟩)
  have grant18 : Within base stack input output result q (stack+32#64) 8 :=
    .inr (.inl ⟨32,by decide,by simp [word]⟩)
  have grant19 : Within base stack input output result q (stack+40#64) 8 :=
    .inr (.inl ⟨40,by decide,by simp [word]⟩)
  have grant20 : Within base stack input output result q (stack+48#64) 8 :=
    .inr (.inl ⟨48,by decide,by simp [word]⟩)
  have grant21 : Within base stack input output result q (stack+56#64) 8 :=
    .inr (.inl ⟨56,by decide,by simp [word]⟩)
  have grant22 : Within base stack input output result q (stack+64#64) 8 :=
    .inr (.inl ⟨64,by decide,by simp [word]⟩)
  have grant23 : Within base stack input output result q (stack+72#64) 4 :=
    .inr (.inl ⟨72,by decide,by simp [word]⟩)
  have grant24 : Within base stack input output result q (stack+8#64) 8 :=
    .inr (.inl ⟨8,by decide,by simp [word]⟩)
  have grant25 : Within base stack input output result q (stack+80#64) 8 :=
    .inr (.inl ⟨80,by decide,by simp [word]⟩)
  have grant26 : Within base stack input output result q (stack+18446744073709551608#64) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant27 : Within base stack input output result q (base+(word q.slot+16#64)) 8 :=
    .inl ⟨rfl,q.slot+16,streamField valid 16 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant28 : Within base stack input output result q (base+(word q.slot+24#64)) 8 :=
    .inl ⟨rfl,q.slot+24,streamField valid 24 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant29 : Within base stack input output result q (base+(word q.slot+64#64)) 8 :=
    .inl ⟨rfl,q.slot+64,streamField valid 64 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant30 : Within base stack input output result q (base+(word q.slot+72#64)) 8 :=
    .inl ⟨rfl,q.slot+72,streamField valid 72 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant31 : Within base stack input output result q (base+(word q.slot+80#64)) 8 :=
    .inl ⟨rfl,q.slot+80,streamField valid 80 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant32 : Within base stack input output result q (base+(word q.slot+88#64)) 8 :=
    .inl ⟨rfl,q.slot+88,streamField valid 88 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  cases op with
  | start =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant0,grant1,grant2,grant3,grant8,grant9,grant10,grant11,grant12,grant13,grant14,grant17,grant24,grant27,grant28]
  | normal =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8]
  | resetFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8]
  | resetCall =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8,grant18,grant19,grant20,grant21,grant24,grant25,grant26]
  | resetDone =>
    have room : ¬ c.room q < 12 := ok
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 8 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+8#64)) 4 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant8,grant22,grant23,grant25]
  | ready =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8]
  | openFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8]
  | openCall =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8,grant18,grant19,grant20,grant21,grant24,grant25,grant26]
  | ack =>
    have room : ¬ c.room q < 12 := ok.2
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 8 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+8#64)) 4 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant4,grant5,grant6,grant8,grant22,grant23,grant25]
  | synOnly =>
    have room : ¬ c.room q < 12 := ok.2
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 8 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+8#64)) 4 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant8,grant22,grant23,grant25]
  | small =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant31]
  | updateFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant31]
  | updateCall =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant18,grant19,grant20,grant21,grant24,grant25,grant26,grant31]
  | updateDone =>
    have room : ¬ c.room q < 12 := ok
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 8 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+8#64)) 4 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant22,grant23,grant25,grant30,grant31]
  | empty =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant32]
  | stalled h xs =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant29,grant32]
  | dataFull h xs =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant29,grant32]
  | takeCall h xs =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant18,grant19,grant20,grant21,grant26,grant29,grant32]
  | writeCall h xs =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant16,grant18,grant19,grant20,grant21,grant24,grant25,grant26]
  | advance h xs =>
    have room : ¬ c.room q < 12 := by have h13 : ¬c.room q < 13 := ok.2.2; bv_omega
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 8 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+8#64)) 4 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant16,grant22,grant23,grant25,grant29]
  | noFin =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8]
  | finSent =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8]
  | closeFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8]
  | closeCall =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8,grant18,grant19,grant20,grant21,grant24,grant25,grant26]
  | closeDone =>
    have room : ¬ c.room q < 12 := ok
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 8 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+8#64)) 4 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant8,grant22,grant23,grant25]
  | both =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8]
  | one =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8]
  | leave =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant7,grant8,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant17,grant28]

end Libp2p.YamuxEmit.X86_64
