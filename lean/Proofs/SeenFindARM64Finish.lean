import Proofs.SeenFindARM64Call

namespace Libp2p.SeenFind.ARM64
open Arm64
open VarintLength.ARM64 (ambient)
open IdxFind (Word Request)
open IdxFind.ARM64 (Contains)
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s : State} {q : Request}

@[local simp] theorem sa0 : (0 : Fin 14).val = 0 := rfl
@[local simp] theorem sa1 : (1 : Fin 14).val = 1 := rfl
@[local simp] theorem sa2 : (2 : Fin 14).val = 2 := rfl
@[local simp] theorem sa3 : (3 : Fin 14).val = 3 := rfl
@[local simp] theorem sa4 : (4 : Fin 14).val = 4 := rfl
@[local simp] theorem sa5 : (5 : Fin 14).val = 5 := rfl
@[local simp] theorem sa6 : (6 : Fin 14).val = 6 := rfl
@[local simp] theorem sa7 : (7 : Fin 14).val = 7 := rfl
@[local simp] theorem sa8 : (8 : Fin 14).val = 8 := rfl
@[local simp] theorem sa9 : (9 : Fin 14).val = 9 := rfl
@[local simp] theorem sa10 : (10 : Fin 14).val = 10 := rfl
@[local simp] theorem sa11 : (11 : Fin 14).val = 11 := rfl
@[local simp] theorem sa12 : (12 : Fin 14).val = 12 := rfl
@[local simp] theorem sa13 : (13 : Fin 14).val = 13 := rfl


theorem headerRead (e : CallBoundary b s q) (i : Nat) (hi : i ≤ 40) :
    (result s q).read64 (s.readReg64 .x1 + BitVec.ofNat 64 i) =
      s.mem.read64 (s.readReg64 .x1 + BitVec.ofNat 64 i) := by
  apply (intermediate s q).read64
  intro j hj
  have inside : Contains (s.readReg64 .x1) 80 (address (s.readReg64 .x1 + BitVec.ofNat 64 i) j) :=
    ⟨⟨i+j,by omega⟩,by simp only [address,BitVec.ofNat_add,BitVec.add_assoc]⟩
  rintro (stack|out)
  · exact (e.privateStack _ stack).2.2.2.1 inside
  · exact (e.separate _ out).2.2.1 inside

theorem isMiss (a : Word) :
    (AddWithCarry64 a 1#64 false).2.z = true ↔ a = IdxFind.sentinel := by
  change ((AddWithCarry64 a 1#64 false).1 == 0#64) = true ↔ a = -1#64
  rw [beq_iff_eq]
  simp [AddWithCarry64,BitVec.setWidth_add]
  bv_omega

theorem finish {t : State} (e : CallBoundary b s q) (h : Resume b s t q) :
    let f := roll b t post
    Segment b t (afterCall b (frame s) (s.readReg64 .x1) (s.readReg64 .x2)) f ∧
    Preserved s f ∧ f.readReg64 .x0 = 0#64 ∧ f.mem = expected s q := by
  obtain ⟨fp0,lr0,src0,out0⟩ := savedWords s
  have fp := (kept e (frame s) (fun _ ⟨j,a⟩ => ⟨⟨j.val,by omega⟩,a⟩)).2.trans fp0
  have lr := (kept e _ (fun _ ha => subrange 8 (by decide : 8+8 ≤ 32) ha)).2.trans lr0
  have src := (kept e _ (fun _ ha => subrange 16 (by decide : 16+8 ≤ 32) ha)).1.trans src0
  have out := (kept e _ (fun _ ha => subrange 24 (by decide : 24+8 ≤ 32) ha)).1.trans out0
  have table : (result s q).read64 (s.readReg64 .x1+16) = BitVec.ofNat 64 q.table :=
    (headerRead e 16 (by decide)).trans e.data.2.2.1
  have stride : (result s q).read64 (s.readReg64 .x1+24) = BitVec.ofNat 64 q.stride :=
    (headerRead e 24 (by decide)).trans e.data.2.2.2.1
  have number : (result s q).read64 (s.readReg64 .x2) = IdxFind.reference q := readWordWrite _ _ _
  have endMem : (result s q).write64 (s.readReg64 .x2) (reference q) = expected s q := rfl
  have sp : frame s + 32#64 = s.sp := BitVec.sub_add_cancel _ _
  have code := loaded e (intermediate s q)
  have code' := loaded e (finished s q)
  have grant0 := (finished s q).2.1 _ _ (e.stack 0 (by decide)).1
  have grant1 := (finished s q).2.1 _ _ (e.stack 1 (by decide)).1
  have grant2 := (intermediate s q).2.1 _ _ (e.stack 2 (by decide)).1
  have grant3 := (intermediate s q).2.1 _ _ (e.stack 3 (by decide)).1
  have gr := (intermediate s q).2.1 _ _ e.resultReadable
  have gt := (intermediate s q).2.1 _ _ (e.header 2 (by decide))
  have gs := (intermediate s q).2.1 _ _ (e.header 3 (by decide))
  have gw := (intermediate s q).2.2.1 _ _ |>.trans e.write
  have align := spAlignedOf t (by rw [h.stack]; exact frameAlignment e)
  have zero := h.status
  have offset := convert e.valid
  dsimp only at offset
  have selected : (if (AddWithCarry64 (IdxFind.reference q) 1#64 false).2.z = true then 0#64 else BitVec.ofNat 64 q.table + IdxFind.reference q * BitVec.ofNat 64 q.stride) = reference q := by
    simpa only [isMiss] using offset
  simp [State.readReg64,Reg.lr,Reg.x29,RegFile.read,State.spAligned,h.stack] at grant0 grant1 grant2 grant3 gt gs gr gw src out lr fp table stride number endMem align zero
  have calculated : Located b t post ∧
      trace b t post = afterCall b (frame s) (s.readReg64 .x1) (s.readReg64 .x2) ∧
      (roll b t post).pc = s.readReg64 .lr ∧
      ambient (roll b t post) = {ambient t with sp := s.sp} ∧
      (roll b t post).readReg64 .x0 = 0 ∧ (roll b t post).mem = expected s q := by
    simp [post,Located,trace,roll,allowed,afterCall,accesses,IdxFind.ARM64.accesses,evalAddrMode,
      instructions,scalar,address,r64,State.setPC,State.setMem,State.setPState,State.spAligned,
      State.writeReg64,State.readReg64,Reg.lr,Reg.x29,RegFile.read,RegFile.write,ambient,
      h.pc,h.live,h.stack,h.memory,BitVec.add_assoc,zero,code,code',align,sp,
      grant0,grant1,grant2,grant3,gs,gt,gr,gw,src,out,lr,fp,table,stride,number,
      selected,isMiss,offset,endMem]
  obtain ⟨loc,record,pc,other,status,mem⟩ := calculated
  refine ⟨record ▸ loc.run,⟨pc,?_,?_⟩,status,mem⟩
  · rw [other,h.other]; rfl
  · intro i hi
    have prev := h.preserved i hi
    by_cases h31 : i = 31#5
    · subst i; rfl
    have skip (n : BitVec 5) (small : n.toNat < 16) : i ≠ n := by intro bad; subst i; omega
    have a1 := skip 1 (by decide)
    have a2 := skip 2 (by decide)
    have a9 := skip 9 (by decide)
    have a10 := skip 10 (by decide)
    have a11 := skip 11 (by decide)
    simp [staged,State.readReg64,RegFile.read,RegFile.write,h31] at prev
    simp [post,roll,scalar,address,r64,State.setPC,State.setMem,State.setPState,State.writeReg64,
      State.readReg64,Reg.lr,Reg.x29,RegFile.read,RegFile.write,h.stack,h.memory,BitVec.add_assoc,
      src,out,lr,fp,table,stride,number,selected,isMiss,offset,endMem,h31,a1,a2,a9,a10,a11,prev]
    split <;> simp_all [RegFile.read]

end Libp2p.SeenFind.ARM64
