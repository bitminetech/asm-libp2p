import Proofs.SeenFindX86_64Call

namespace Libp2p.SeenFind.X86_64
open X86 hiding Region
open IdxFind (Request)
open IdxFind.X86_64 (Rights)
open VarintPut.X86_64 (Region)
open ShellAddress.X86_64 (widened)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s : Cpu} {q : Request}

@[local simp] theorem sx0 : (0 : Fin 15).val = 0 := rfl
@[local simp] theorem sx1 : (1 : Fin 15).val = 1 := rfl
@[local simp] theorem sx2 : (2 : Fin 15).val = 2 := rfl
@[local simp] theorem sx3 : (3 : Fin 15).val = 3 := rfl
@[local simp] theorem sx4 : (4 : Fin 15).val = 4 := rfl
@[local simp] theorem sx5 : (5 : Fin 15).val = 5 := rfl
@[local simp] theorem sx6 : (6 : Fin 15).val = 6 := rfl
@[local simp] theorem sx7 : (7 : Fin 15).val = 7 := rfl
@[local simp] theorem sx8 : (8 : Fin 15).val = 8 := rfl
@[local simp] theorem sx9 : (9 : Fin 15).val = 9 := rfl
@[local simp] theorem sx10 : (10 : Fin 15).val = 10 := rfl
@[local simp] theorem sx11 : (11 : Fin 15).val = 11 := rfl
@[local simp] theorem sx12 : (12 : Fin 15).val = 12 := rfl
@[local simp] theorem sx13 : (13 : Fin 15).val = 13 := rfl
@[local simp] theorem sx14 : (14 : Fin 15).val = 14 := rfl

private theorem eqFlag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]



theorem headerRead (e : Boundary r b s q) (i : Nat) (hi : i ≤ 40) :
    (result b s q).readSize .q (s.regs.rsi + BitVec.ofNat 64 i) =
      s.mem.readSize .q (s.regs.rsi + BitVec.ofNat 64 i) := by
  apply (intermediate b s q).read
  rintro a ⟨j,hj,eq⟩
  have inside : Region s.regs.rsi 80 a := ⟨i+j,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc]; exact eq⟩
  rintro (stack|out)
  · exact (e.privateStack _ stack).2.2.2.1 inside
  · exact (e.separate _ out).2.2.1 inside

theorem retRead (e : Boundary r b s q) :
    (expected b s q).readSize .q s.regs.rsp = link s := by
  apply (finished b s q).read
  rintro a ret (stack|out)
  · exact (e.privateStack _ stack).2.2.2.2.2 ret
  · exact (e.separate _ out).2.2.2.2 ret

theorem grants (e : Boundary r b s q) :
    ∀ o ∈ afterCall b (frame s) s.regs.rsi s.regs.rdx s.regs.rsp, permits r o := by
  have a := (e.stack 1 (by decide)).1
  have d := (e.stack 2 (by decide)).1
  have x := e.header 2 (by decide)
  have y := e.header 3 (by decide)
  simp at a d x y
  intro o ho
  simp only [afterCall,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [permits,a,d,x,y,e.readReturn,e.write,e.resultReadable]

theorem finish {t : Cpu} (e : Boundary r b s q) (h : Resume r b s t q) :
    let f := roll t post
    Segment r b t (afterCall b (frame s) s.regs.rsi s.regs.rdx s.regs.rsp) f ∧
    Frame s f ∧ f.regs.rax = 0#64 ∧ f.mem = expected b s q := by
  have src : (result b s q).readSize .q (frame s+8) = s.regs.rsi :=
    (kept e 8 (by decide)).trans (savedWords b s).1
  have out : (result b s q).readSize .q (frame s+16) = s.regs.rdx :=
    (kept e 16 (by decide)).trans (savedWords b s).2
  have table : (result b s q).readSize .q (s.regs.rsi+16) = BitVec.ofNat 64 q.table :=
    (headerRead e 16 (by decide)).trans e.data.2.2.1
  have stride : (result b s q).readSize .q (s.regs.rsi+24) = BitVec.ofNat 64 q.stride :=
    (headerRead e 24 (by decide)).trans e.data.2.2.2.1
  have number : (result b s q).readSize .q s.regs.rdx = IdxFind.reference q := readStored _ _ _
  have word : (if IdxFind.reference q = -1#64 then 0#64 else
      (BitVec.ofNat 64 q.stride * IdxFind.reference q) + BitVec.ofNat 64 q.table) = reference q := by
    rw [BitVec.mul_comm,BitVec.add_comm]
    exact convert e.valid
  have code := loaded e (intermediate b s q)
  have code' := loaded e (finished b s q)
  have endMem : (result b s q).writeSize .q s.regs.rdx (reference q) = expected b s q := rfl
  have sp : frame s + 32#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  have sp' : frame s + 40#64 = s.regs.rsp + 8 := by rw [← sp,BitVec.add_assoc]; rfl
  have ret := retRead e
  have can : canonical (link s) = true := e.canonicalRet
  simp at src out table stride
  change (if IdxFind.reference q = 18446744073709551615#64 then 0#64 else BitVec.ofNat 64 q.stride * IdxFind.reference q + BitVec.ofNat 64 q.table) = reference q at word
  simp only [link] at ret
  have reg := h.preserved
  simp only [IdxFind.X86_64.Preserved] at reg
  have loc : Located b t post ∧
      trace t post = afterCall b (frame s) s.regs.rsi s.regs.rdx s.regs.rsp ∧
      Frame s (roll t post) ∧ (roll t post).regs.rax = 0#64 ∧ (roll t post).mem = expected b s q := by
    have atLink (x : Cpu) : link x = x.mem.readSize .q x.regs.rsp := rfl
    simp [post,Located,trace,roll,afterCall,observationAt,offsets,instructions,sites,Frame,
      IdxFind.X86_64.Preserved,effect,load,store,ShellSize.X86_64.multiplied,
      Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Regs.set,Value.writeView,widened,
      BitVec.add_assoc,eqFlag,h.pc,h.live,h.memory,h.stack,h.status,src,out,table,stride,
      number,word,endMem,code,code',sp,sp',atLink,ret,can,link,e.canonicalRet]
    exact reg
  refine ⟨?_,loc.2.2⟩
  rw [← loc.2.1]
  exact loc.1.run e.code (by rw [loc.2.1]; exact grants e)

end Libp2p.SeenFind.X86_64
