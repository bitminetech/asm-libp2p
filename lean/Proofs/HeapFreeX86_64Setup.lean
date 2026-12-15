import Proofs.HeapFreeX86_64Memory

namespace Libp2p.HeapFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open PeerEvict.X86_64 (Stable carry zeroCompare)
open VarintPut.X86_64 (Observation Region)
open McSent.X86_64 (shiftLeft shiftFromCL)
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {k : Block} {m n : Mem}

private theorem shiftFromCL_value (s : Cpu) :
    shiftFromCL s = s.regs.rcx.toNat % 64 := by
  simp [shiftFromCL, Flags.shiftCount, Cpu.getReg, Regs.get, Value.trunc, Size.mask,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [show 255 = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem checkPrepare (e : Boundary r b s q) (h : Ready b s t q 12)
    (eq : q.block = some k) (mem : t.mem = s.mem)
    (base : t.regs.rdi = s.regs.rdi) (off : t.regs.rdx = word (q.start+k.pos+16)) :
    ∃ u, Checked r b s q t (prepare b s.regs.rdi q k) u ∧ Loop b s u q k 77 ∧
      u.mem = write s.mem (s.regs.rdi+word usage) (word (q.used-k.size)) := by
  have v := e.valid
  have fit := (v.allocated _ eq).1
  have le := (v.allocated _ eq).2.2
  have ss := fixed v (i := 1464) (by decide) (by decide)
  have sc := fixed v (i := 1472) (by decide) (by decide)
  have su := fixed v (i := usage) (by decide) (by decide)
  have so := slotTag v fit.2.2.2.2
  have im := loaded e h.intact
  have m1 := storeSlot h.intact su (word (q.used-k.size))
  have im1 := loaded e m1
  have fields := e.fields.2
  rw [inputFields,eq,←mem] at fields
  have rs : t.mem.readSize .q (s.regs.rdi+1464#64) = word q.start := fields.append.1.cons.1
  have ru : t.mem.readSize .q (s.regs.rdi+1976#64) = word q.used := fields.append.1.cons.2.cons.2.cons.1
  have ro := fields.append.1.cons.2.cons.2.cons.2.cons.1
  have rc : (t.mem.writeSize .q (s.regs.rdi+1976#64) (word (q.used-k.size))).readSize .q
      (s.regs.rdi+1472#64) = word q.capacity :=
    (law v s.regs.rdi t.mem _ _ (word (q.used-k.size)) su sc (by decide)).trans fields.append.1.cons.2.cons.1
  have us : word usage = 1976#64 := rfl
  have st : word 1464 = 1464#64 := rfl
  have ca : word 1472 = 1472#64 := rfl
  simp only [us,read] at m1 im1 ro
  have re := remaining le
  have p16 : word (q.start+k.pos+16) - word q.start - 16#64 = word k.pos := position _ _
  have reverse : word q.start + s.regs.rdi = s.regs.rdi + word q.start := BitVec.add_comm ..
  have order := Nat.le_trans fit.2.1 v.upper
  have lim : k.order % 18446744073709551616 % 64 = k.order := by omega
  have nz : k.order ≠ 0 := by have := fit.1; omega
  have sh : (1#64 <<< k.order) = word k.size := width _
  have table : s.regs.rdi + word k.order * 8#64 + 1592#64 = s.regs.rdi + word (head k.order) := by
    rw [BitVec.add_assoc]
    unfold head word
    rw [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm (BitVec.ofNat 64 1592),BitVec.mul_comm]
  have one : Value.trunc .d 1#64 = 1#64 := by decide
  have tag : 4294967296#64 + word k.order = freeTag k.order := rfl
  let xs : List (Fin 51) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  have pcAdd (x y : Val) : b+x+y = b+(x+y) := BitVec.add_assoc ..
  have plus8 (a : Word) (i : Nat) : a + word i + 8#64 = a + word (i+8) := plus a i 8
  have plus16 (a : Word) (i : Nat) : a + word i + 16#64 = a + word (i+16) := plus a i 16
  have here : t.rip = b+12#64 := h.pc
  have stepPC : word 12 = 12#64 := rfl
  have ob3 (z : Cpu) : observationAt z 3 = ⟨z.rip,7,some (z.regs.rdi + 1464,8),none⟩ := rfl
  have ob4 (z : Cpu) : observationAt z 4 = ⟨z.rip,3,none,none⟩ := rfl
  have ob5 (z : Cpu) : observationAt z 5 = ⟨z.rip,4,none,none⟩ := rfl
  have ob6 (z : Cpu) : observationAt z 6 = ⟨z.rip,3,none,none⟩ := rfl
  have ob7 (z : Cpu) : observationAt z 7 = ⟨z.rip,4,some (z.regs.rsi + z.regs.rdx,8),none⟩ := rfl
  have ob8 (z : Cpu) : observationAt z 8 = ⟨z.rip,6,none,none⟩ := rfl
  have ob9 (z : Cpu) : observationAt z 9 = ⟨z.rip,3,none,none⟩ := rfl
  have ob10 (z : Cpu) : observationAt z 10 = ⟨z.rip,7,some (z.regs.rdi + 1976,8),some (z.regs.rdi + 1976,8)⟩ := rfl
  have ob11 (z : Cpu) : observationAt z 11 = ⟨z.rip,8,none,none⟩ := rfl
  have ob12 (z : Cpu) : observationAt z 12 = ⟨z.rip,10,none,none⟩ := rfl
  have ob13 (z : Cpu) : observationAt z 13 = ⟨z.rip,3,none,none⟩ := rfl
  have ob14 (z : Cpu) : observationAt z 14 = ⟨z.rip,7,some (z.regs.rdi + 1472,8),none⟩ := rfl
  have loc : Located b t xs := by
    simp [Located,offsets,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,base,off,rs,ru,ro,rc,us,st,ca,im1,m1,re,p16,reverse,lim,nz,sh,table,one,tag,shiftLeft,shiftFromCL_value,write,h.live,h.stack]
  have val : trace t xs = prepare b s.regs.rdi q k := by
    simp [trace,ob3,ob4,ob5,ob6,ob7,ob8,ob9,ob10,ob11,ob12,ob13,ob14,prepare,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,base,off,rs,ru,ro,rc,us,st,ca,im1,m1,re,p16,reverse,lim,nz,sh,table,one,tag,shiftLeft,shiftFromCL_value,write,h.live,h.stack]
  refine ⟨roll t xs,check e loc val ?_,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Safe,inside,prepare]
    exact ⟨Or.inr (Or.inr ⟨_,ss,rfl⟩),Or.inr (Or.inr ⟨_,so,rfl⟩),⟨Or.inr (Or.inr ⟨_,su,rfl⟩),⟨_,su,rfl⟩⟩,Or.inr (Or.inr ⟨_,sc,rfl⟩)⟩
  all_goals simp [here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,base,off,rs,ru,ro,rc,us,st,ca,im1,m1,re,p16,reverse,lim,nz,sh,table,one,tag,shiftLeft,shiftFromCL_value,write,h.live,h.stack]
  all_goals first | exact h.held | exact h.intact | rw [mem] | rfl

end Libp2p.HeapFree.X86_64
