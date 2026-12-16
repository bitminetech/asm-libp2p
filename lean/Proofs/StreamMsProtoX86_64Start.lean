import Proofs.StreamMsProtoX86_64Memory
namespace Libp2p.StreamMsProto.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}
open StreamQueue (Bytes Clear)
open StreamQueue.X86_64 (self weaken keep wordStable byteStable)

def Fixed (s t : Cpu) := t.ms = none ∧ Kept s t

@[simp] theorem sizeAt0 : (instructions[0]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt1 : (instructions[1]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt2 : (instructions[2]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt3 : (instructions[3]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt4 : (instructions[4]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt5 : (instructions[5]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt6 : (instructions[6]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt7 : (instructions[7]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt8 : (instructions[8]?.getD default).len = 9 := rfl
@[simp] theorem sizeAt9 : (instructions[9]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt10 : (instructions[10]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt11 : (instructions[11]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt12 : (instructions[12]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt13 : (instructions[13]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt14 : (instructions[14]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt15 : (instructions[15]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt16 : (instructions[16]?.getD default).len = 9 := rfl
@[simp] theorem sizeAt17 : (instructions[17]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt18 : (instructions[18]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt19 : (instructions[19]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt20 : (instructions[20]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt21 : (instructions[21]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt22 : (instructions[22]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt23 : (instructions[23]?.getD default).len = 1 := rfl

theorem first (e : Boundary r b s q) :
    ∃ t, Segment r b s (firstTrace b s q) t ∧ Fixed s t ∧ EncodeArgs b s t q := by
  let xs : List (Fin 24) := [0,1,2,3,4,5,6,7,8,9,10,11,12]
  have im := loaded e (widenLocal (oneStable s))
  have pa := pairStable s q
  have im1 := loaded e (widenLocal pa)
  have im2 := loaded e (widenLocal (countStable s q))
  have im3 := loaded e (widenLocal (sliceStable s q))
  have val := e.data.1
  have val1 := (keep pa (a:=arg s+8) (fun j hj => by
    simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using e.requestApart (8+j) (by omega))).trans e.data.2.1
  have val2 := (keep pa (a:=ptr s+word q.entry) (fun j hj => e.entryApart j (by omega))).trans e.data.2.2
  have ready := sliceReady b s q
  have free := e.encodePC
  simp [slot,frame,ptr,arg,src,pair,slice,spill,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at im im1 im2 im3 val val1 val2 ready free
  have check : Located b s xs ∧ trace s xs = firstTrace b s q ∧
      Fixed s (roll s xs) ∧ EncodeArgs b s (roll s xs) q := by
    simp [EncodeArgs,Fixed,Kept,xs,roll,trace,Located,effect,load,store,callEffect,plus,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      ShellSize.X86_64.trunc_quad,firstTrace,ptr,arg,src,pair,slice,slot,frame,spill,ret,readStored,word,
      BitVec.add_comm (BitVec.ofNat 64 q.entry),e.codeImage,e.entry,e.live,free,val,val1,val2,ready,im,im1,im2,im3]
  obtain ⟨loc,tr,out⟩ := check
  have grant : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    have w0 := (e.stack 0 (by decide)).2
    have w1 := (e.stack 5 (by decide)).2
    have w2 := (e.stack 6 (by decide)).2
    have w3 := (e.stack 7 (by decide)).2
    have w4 := (e.stack 8 (by decide)).2
    simp [slot,frame,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at w0 w1 w2 w3 w4
    simp [firstTrace,permits,slot,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,e.requestR,e.entryR,e.countR,w0,w1,w2,w3,w4]
    exact e.entryR
  exact ⟨_,tr ▸ loc.run e.code grant,out⟩

end Libp2p.StreamMsProto.X86_64
