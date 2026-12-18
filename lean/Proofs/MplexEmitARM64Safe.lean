import Requirements.MplexEmitARM64Equal
import Proofs.MplexEmitARM64Walk
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
theorem covered (b base stack input output result : Word) (q : Request) (e : Edge)
    (valid : Ready q e.cursor) (ok : e.ok q) :
    ∀ o ∈ traceAt b base stack input output result q e, SiteSafe base stack input output result q o := by
  obtain ⟨op,c⟩ := e
  change Ready q c at valid
  change All _ _
  have grant0 : Within base stack input output result q (input+16#64) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant1 : Within base stack input output result q (input+24#64) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant2 : Within base stack input output result q (input+8#64) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant5 : Within base stack input output result q (result) 8 :=
    .inr (.inr (.inl ⟨rfl,by simp [BitVec.sub_eq_add_neg]⟩))
  have grant6 : Within base stack input output result q (stack) 8 :=
    .inr (.inl ⟨0,by decide,by simp [word]⟩)
  have grant7 : Within base stack input output result q (stack+128#64) 8 :=
    .inr (.inl ⟨128,by decide,by simp [word]⟩)
  have grant8 : Within base stack input output result q (stack+136#64) 8 :=
    .inr (.inl ⟨136,by decide,by simp [word]⟩)
  have grant9 : Within base stack input output result q (stack+144#64) 8 :=
    .inr (.inl ⟨144,by decide,by simp [word]⟩)
  have grant10 : Within base stack input output result q (stack+152#64) 8 :=
    .inr (.inl ⟨152,by decide,by simp [word]⟩)
  have grant11 : Within base stack input output result q (stack+16#64) 8 :=
    .inr (.inl ⟨16,by decide,by simp [word]⟩)
  have grant12 : Within base stack input output result q (stack+168#64) 8 :=
    .inr (.inl ⟨168,by decide,by simp [word]⟩)
  have grant13 : Within base stack input output result q (stack+192#64) 8 :=
    .inr (.inl ⟨192,by decide,by simp [word]⟩)
  have grant14 : Within base stack input output result q (stack+24#64) 8 :=
    .inr (.inl ⟨24,by decide,by simp [word]⟩)
  have grant15 : Within base stack input output result q (stack+32#64) 8 :=
    .inr (.inl ⟨32,by decide,by simp [word]⟩)
  have grant16 : Within base stack input output result q (stack+40#64) 8 :=
    .inr (.inl ⟨40,by decide,by simp [word]⟩)
  have grant17 : Within base stack input output result q (stack+48#64) 8 :=
    .inr (.inl ⟨48,by decide,by simp [word]⟩)
  have grant18 : Within base stack input output result q (stack+56#64) 8 :=
    .inr (.inl ⟨56,by decide,by simp [word]⟩)
  have grant19 : Within base stack input output result q (stack+64#64) 8 :=
    .inr (.inl ⟨64,by decide,by simp [word]⟩)
  have grant20 : Within base stack input output result q (stack+72#64) 8 :=
    .inr (.inl ⟨72,by decide,by simp [word]⟩)
  have grant21 : Within base stack input output result q (stack+8#64) 8 :=
    .inr (.inl ⟨8,by decide,by simp [word]⟩)
  have grant22 : Within base stack input output result q (stack+80#64) 8 :=
    .inr (.inl ⟨80,by decide,by simp [word]⟩)
  have grant23 : Within base stack input output result q (stack+88#64) 8 :=
    .inr (.inl ⟨88,by decide,by simp [word]⟩)
  have grant24 : Within base stack input output result q (base+(word q.slot+16#64)) 8 :=
    .inl ⟨rfl,q.slot+16,streamField valid 16 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant25 : Within base stack input output result q (base+(word q.slot+24#64)) 8 :=
    .inl ⟨rfl,q.slot+24,streamField valid 24 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have grant26 : Within base stack input output result q (base+(word q.slot+88#64)) 8 :=
    .inl ⟨rfl,q.slot+88,streamField valid 88 (by decide) (by decide),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  cases op with
  | start =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant0,grant1,grant2,grant6,grant11,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant24,grant25]
  | normal =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | resetFull =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | resetCall =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant7,grant8,grant13]
  | resetDone =>
    simp only [traceAt]
    have total := fitsSpace valid
    have lo : 16 ≤ (c.room q).toNat := Nat.le_of_not_lt ok
    have width := headerBound q (resetHeader c) (by change 0 ≤ 65535; decide)
    have wire := wireSafe b base stack input output result q c (resetHeader c) (by omega)
    refine All.append wire ?_
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant9,grant12,grant13]
  | ready =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | openFull =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | openCall =>
    simp only [traceAt]
    refine All.append (All.append ?_ (decimalSafe b base stack input output result q c)) ?_
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant7,grant8,grant13]
  | openDone =>
    simp only [traceAt]
    have total := fitsSpace valid
    have lo : 48 ≤ (c.room q).toNat := Nat.le_of_not_lt ok
    have size := nameBound q
    have len : (openHeader q).length.toNat ≤ 65535 := by
      change (word (name q).length).toNat ≤ 65535
      rw [word,BitVec.toNat_ofNat]
      omega
    have width := headerBound q (openHeader q) len
    have wire := wireSafe b base stack input output result q c (openHeader q) (by omega)
    refine All.append (All.append (All.append wire ?_) (nameSafe b base stack input output result q c (by omega))) ?_
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant9,grant12,grant13]
  | empty =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant26]
  | dataFull h xs =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant26]
  | writeCall h xs =>
    obtain ⟨hd,_,len,sent⟩ := headFacts valid (h:=h) (xs:=xs) ok.1
    have grant3 : Within base stack input output result q (base+(c.head+16#64)) 8 :=
      .inl ⟨rfl,h.heap.offset.toNat+16,sent,by
        simp [hd,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    have grant4 : Within base stack input output result q (base+(c.head+8#64)) 8 :=
      .inl ⟨rfl,h.heap.offset.toNat+8,len,by
        simp [hd,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant3,grant4,grant7,grant8,grant13,grant26]
  | publish h xs =>
    simp only [traceAt]
    have total := fitsSpace valid
    have size := dataFits valid h ok.2
    have wire := wireSafe b base stack input output result q c (dataHeader q c h) (by omega)
    refine All.append wire ?_
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant9,grant12,grant13]
  | takeCall h xs =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant7,grant8,grant9,grant10,grant26]
  | advance h xs =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant8]
  | noFin =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | finSent =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | closeFull =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | closeCall =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant7,grant8,grant13]
  | closeDone =>
    simp only [traceAt]
    have total := fitsSpace valid
    have lo : 16 ≤ (c.room q).toNat := Nat.le_of_not_lt ok
    have width := headerBound q (closeHeader c) (by change 0 ≤ 65535; decide)
    have wire := wireSafe b base stack input output result q c (closeHeader c) (by omega)
    refine All.append wire ?_
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant9,grant12,grant13]
  | both =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | one =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | remote =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  | leave =>
    simp only [traceAt]
    all_goals simp [All,block,SiteSafe,event,BitVec.sub_eq_add_neg,BitVec.add_assoc,grant5,grant6,grant11,grant14,grant15,grant16,grant17,grant18,grant19,grant20,grant21,grant22,grant23,grant25]

end Libp2p.MplexEmit.ARM64
