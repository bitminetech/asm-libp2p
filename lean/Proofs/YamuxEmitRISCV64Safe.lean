import Requirements.YamuxEmitRISCV64Equal
import Proofs.YamuxEmitReady
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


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
  have grant17 : Within base stack input output result q (result) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant18 : Within base stack input output result q (stack) 8 :=
    .inr (.inl ⟨0,by decide,by simp [word]⟩)
  have grant19 : Within base stack input output result q (stack+112#64) 8 :=
    .inr (.inl ⟨112,by decide,by simp [word]⟩)
  have grant20 : Within base stack input output result q (stack+120#64) 8 :=
    .inr (.inl ⟨120,by decide,by simp [word]⟩)
  have grant21 : Within base stack input output result q (stack+128#64) 8 :=
    .inr (.inl ⟨128,by decide,by simp [word]⟩)
  have grant22 : Within base stack input output result q (stack+136#64) 8 :=
    .inr (.inl ⟨136,by decide,by simp [word]⟩)
  have grant23 : Within base stack input output result q (stack+144#64) 1 :=
    .inr (.inl ⟨144,by decide,by simp [word]⟩)
  have grant24 : Within base stack input output result q (stack+145#64) 1 :=
    .inr (.inl ⟨145,by decide,by simp [word]⟩)
  have grant25 : Within base stack input output result q (stack+146#64) 1 :=
    .inr (.inl ⟨146,by decide,by simp [word]⟩)
  have grant26 : Within base stack input output result q (stack+147#64) 1 :=
    .inr (.inl ⟨147,by decide,by simp [word]⟩)
  have grant27 : Within base stack input output result q (stack+148#64) 1 :=
    .inr (.inl ⟨148,by decide,by simp [word]⟩)
  have grant28 : Within base stack input output result q (stack+149#64) 1 :=
    .inr (.inl ⟨149,by decide,by simp [word]⟩)
  have grant29 : Within base stack input output result q (stack+150#64) 1 :=
    .inr (.inl ⟨150,by decide,by simp [word]⟩)
  have grant30 : Within base stack input output result q (stack+151#64) 1 :=
    .inr (.inl ⟨151,by decide,by simp [word]⟩)
  have grant31 : Within base stack input output result q (stack+152#64) 1 :=
    .inr (.inl ⟨152,by decide,by simp [word]⟩)
  have grant32 : Within base stack input output result q (stack+153#64) 1 :=
    .inr (.inl ⟨153,by decide,by simp [word]⟩)
  have grant33 : Within base stack input output result q (stack+154#64) 1 :=
    .inr (.inl ⟨154,by decide,by simp [word]⟩)
  have grant34 : Within base stack input output result q (stack+155#64) 1 :=
    .inr (.inl ⟨155,by decide,by simp [word]⟩)
  have grant35 : Within base stack input output result q (stack+16#64) 8 :=
    .inr (.inl ⟨16,by decide,by simp [word]⟩)
  have grant36 : Within base stack input output result q (stack+160#64) 8 :=
    .inr (.inl ⟨160,by decide,by simp [word]⟩)
  have grant37 : Within base stack input output result q (stack+24#64) 8 :=
    .inr (.inl ⟨24,by decide,by simp [word]⟩)
  have grant38 : Within base stack input output result q (stack+32#64) 8 :=
    .inr (.inl ⟨32,by decide,by simp [word]⟩)
  have grant39 : Within base stack input output result q (stack+40#64) 8 :=
    .inr (.inl ⟨40,by decide,by simp [word]⟩)
  have grant40 : Within base stack input output result q (stack+48#64) 8 :=
    .inr (.inl ⟨48,by decide,by simp [word]⟩)
  have grant41 : Within base stack input output result q (stack+56#64) 8 :=
    .inr (.inl ⟨56,by decide,by simp [word]⟩)
  have grant42 : Within base stack input output result q (stack+64#64) 8 :=
    .inr (.inl ⟨64,by decide,by simp [word]⟩)
  have grant43 : Within base stack input output result q (stack+72#64) 8 :=
    .inr (.inl ⟨72,by decide,by simp [word]⟩)
  have grant44 : Within base stack input output result q (stack+8#64) 8 :=
    .inr (.inl ⟨8,by decide,by simp [word]⟩)
  have grant45 : Within base stack input output result q (stack+80#64) 8 :=
    .inr (.inl ⟨80,by decide,by simp [word]⟩)
  have grant46 : Within base stack input output result q (stack+88#64) 8 :=
    .inr (.inl ⟨88,by decide,by simp [word]⟩)
  have grant47 : Within base stack input output result q (stack+96#64) 8 :=
    .inr (.inl ⟨96,by decide,by simp [word]⟩)
  have grant48 : Within base stack input output result q (base+(word q.slot+16#64)) 8 :=
    .inl ⟨rfl,q.slot+16,streamField valid 16 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant49 : Within base stack input output result q (base+(word q.slot+24#64)) 8 :=
    .inl ⟨rfl,q.slot+24,streamField valid 24 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant50 : Within base stack input output result q (base+(word q.slot+64#64)) 8 :=
    .inl ⟨rfl,q.slot+64,streamField valid 64 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant51 : Within base stack input output result q (base+(word q.slot+72#64)) 8 :=
    .inl ⟨rfl,q.slot+72,streamField valid 72 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant52 : Within base stack input output result q (base+(word q.slot+80#64)) 8 :=
    .inl ⟨rfl,q.slot+80,streamField valid 80 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant53 : Within base stack input output result q (base+(word q.slot+88#64)) 8 :=
    .inl ⟨rfl,q.slot+88,streamField valid 88 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  cases op with
  | start =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant0,grant1,grant2,grant3,grant18,grant35,grant37,grant38,grant39,grant40,grant41,grant42,grant43,grant44,grant45,grant46,grant47,grant48,grant49]
  | normal =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | resetFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | resetCall =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant19,grant20,grant21,grant22,grant36]
  | resetDone =>
    have room : ¬ c.room q < 12 := ok
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+1#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+1,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant7 : Within base stack input output result q (output+(c.pos q+10#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+10,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant8 : Within base stack input output result q (output+(c.pos q+11#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+11,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant9 : Within base stack input output result q (output+(c.pos q+2#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+2,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant10 : Within base stack input output result q (output+(c.pos q+3#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+3,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant11 : Within base stack input output result q (output+(c.pos q+4#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+4,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant12 : Within base stack input output result q (output+(c.pos q+5#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+5,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant13 : Within base stack input output result q (output+(c.pos q+6#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+6,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant14 : Within base stack input output result q (output+(c.pos q+7#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+7,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant15 : Within base stack input output result q (output+(c.pos q+8#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant16 : Within base stack input output result q (output+(c.pos q+9#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+9,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant7,grant8,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant30,grant31,grant32,grant33,grant34,grant36]
  | ready =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | openFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | openCall =>
    simp only [traceAt,code]
    repeat' split
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant19,grant20,grant21,grant22,grant36]
  | ack =>
    have room : ¬ c.room q < 12 := ok.2
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+1#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+1,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant7 : Within base stack input output result q (output+(c.pos q+10#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+10,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant8 : Within base stack input output result q (output+(c.pos q+11#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+11,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant9 : Within base stack input output result q (output+(c.pos q+2#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+2,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant10 : Within base stack input output result q (output+(c.pos q+3#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+3,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant11 : Within base stack input output result q (output+(c.pos q+4#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+4,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant12 : Within base stack input output result q (output+(c.pos q+5#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+5,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant13 : Within base stack input output result q (output+(c.pos q+6#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+6,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant14 : Within base stack input output result q (output+(c.pos q+7#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+7,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant15 : Within base stack input output result q (output+(c.pos q+8#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant16 : Within base stack input output result q (output+(c.pos q+9#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+9,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant4,grant5,grant6,grant7,grant8,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant30,grant31,grant32,grant33,grant34,grant36]
  | synOnly =>
    have room : ¬ c.room q < 12 := ok.2
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+1#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+1,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant7 : Within base stack input output result q (output+(c.pos q+10#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+10,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant8 : Within base stack input output result q (output+(c.pos q+11#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+11,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant9 : Within base stack input output result q (output+(c.pos q+2#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+2,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant10 : Within base stack input output result q (output+(c.pos q+3#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+3,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant11 : Within base stack input output result q (output+(c.pos q+4#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+4,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant12 : Within base stack input output result q (output+(c.pos q+5#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+5,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant13 : Within base stack input output result q (output+(c.pos q+6#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+6,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant14 : Within base stack input output result q (output+(c.pos q+7#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+7,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant15 : Within base stack input output result q (output+(c.pos q+8#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant16 : Within base stack input output result q (output+(c.pos q+9#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+9,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant7,grant8,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant30,grant31,grant32,grant33,grant34,grant36]
  | small =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant52]
  | updateFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant52]
  | updateCall =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant19,grant20,grant21,grant22,grant36,grant52]
  | updateDone =>
    have room : ¬ c.room q < 12 := ok
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+1#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+1,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant7 : Within base stack input output result q (output+(c.pos q+10#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+10,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant8 : Within base stack input output result q (output+(c.pos q+11#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+11,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant9 : Within base stack input output result q (output+(c.pos q+2#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+2,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant10 : Within base stack input output result q (output+(c.pos q+3#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+3,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant11 : Within base stack input output result q (output+(c.pos q+4#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+4,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant12 : Within base stack input output result q (output+(c.pos q+5#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+5,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant13 : Within base stack input output result q (output+(c.pos q+6#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+6,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant14 : Within base stack input output result q (output+(c.pos q+7#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+7,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant15 : Within base stack input output result q (output+(c.pos q+8#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant16 : Within base stack input output result q (output+(c.pos q+9#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+9,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant7,grant8,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant30,grant31,grant32,grant33,grant34,grant36,grant51,grant52]
  | empty =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant53]
  | stalled h xs =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant50,grant53]
  | dataFull h xs =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant50,grant53]
  | takeCall h xs =>
    simp only [traceAt,code]
    repeat' split
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant19,grant20,grant21,grant22,grant50,grant53]
  | writeCall h xs =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant19,grant20,grant21,grant22,grant36]
  | advance h xs =>
    have room : ¬ c.room q < 12 := by have h13 : ¬c.room q < 13 := ok.2.2; bv_omega
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+1#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+1,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant7 : Within base stack input output result q (output+(c.pos q+10#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+10,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant8 : Within base stack input output result q (output+(c.pos q+11#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+11,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant9 : Within base stack input output result q (output+(c.pos q+2#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+2,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant10 : Within base stack input output result q (output+(c.pos q+3#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+3,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant11 : Within base stack input output result q (output+(c.pos q+4#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+4,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant12 : Within base stack input output result q (output+(c.pos q+5#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+5,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant13 : Within base stack input output result q (output+(c.pos q+6#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+6,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant14 : Within base stack input output result q (output+(c.pos q+7#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+7,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant15 : Within base stack input output result q (output+(c.pos q+8#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant16 : Within base stack input output result q (output+(c.pos q+9#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+9,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant7,grant8,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant30,grant31,grant32,grant33,grant34,grant36,grant50]
  | noFin =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | finSent =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | closeFull =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | closeCall =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant19,grant20,grant21,grant22,grant36]
  | closeDone =>
    have room : ¬ c.room q < 12 := ok
    have fit := headerFits valid room
    have grant5 : Within base stack input output result q (output+c.pos q) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+0,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant6 : Within base stack input output result q (output+(c.pos q+1#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+1,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant7 : Within base stack input output result q (output+(c.pos q+10#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+10,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant8 : Within base stack input output result q (output+(c.pos q+11#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+11,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant9 : Within base stack input output result q (output+(c.pos q+2#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+2,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant10 : Within base stack input output result q (output+(c.pos q+3#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+3,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant11 : Within base stack input output result q (output+(c.pos q+4#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+4,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant12 : Within base stack input output result q (output+(c.pos q+5#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+5,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant13 : Within base stack input output result q (output+(c.pos q+6#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+6,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant14 : Within base stack input output result q (output+(c.pos q+7#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+7,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant15 : Within base stack input output result q (output+(c.pos q+8#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+8,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    have grant16 : Within base stack input output result q (output+(c.pos q+9#64)) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+9,by omega,by
        simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero]
        <;> rfl⟩))
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant7,grant8,grant9,grant10,grant11,grant12,grant13,grant14,grant15,grant16,grant23,grant24,grant25,grant26,grant27,grant28,grant29,grant30,grant31,grant32,grant33,grant34,grant36]
  | both =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | one =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | leave =>
    simp only [traceAt,code]
    all_goals simp [SiteSafe,observation,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant17,grant18,grant35,grant37,grant38,grant39,grant40,grant41,grant42,grant43,grant44,grant45,grant46,grant47,grant49]

end Libp2p.YamuxEmit.RISCV64
