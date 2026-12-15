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


theorem checkInsert1 (e : Boundary r b s q) (h : Loop b s t q k 161)
    (l : Layout q (.stop k)) (old : read t.mem (s.regs.rdi+word (head k.order)) = link (q.first k.order))
    {y : Nat} (hn : q.first k.order = some y) :
    ∃ u, Checked r b s q t (attach b s.regs.rdi q k) u ∧ Ready b s u q 198 ∧
      u.mem = applyEdits write s.regs.rdi t.mem (insert q k) := by
  have v := e.valid
  have hdr := l.1.2.2.2.2
  have s0 := slotTag v hdr
  have s1 := slotBlock v hdr 8 (by decide) (by decide)
  have s2 := slotBlock v hdr 16 (by decide) (by decide)
  have sh := slotHead v l.1
  have im := loaded e h.intact
  have m1 := storeSlot h.intact s0 (freeTag k.order)
  have im1 := loaded e m1
  have m2 := storeSlot m1 s1 (link (q.first k.order))
  have im2 := loaded e m2
  have m3 := storeSlot m2 s2 nilLink
  have im3 := loaded e m3

  have f := HeapFree.inside (l.2.2 _ hn).1
  have nn := notNil v f
  have s4 := slotBlock v f 16 (by decide) (by decide)
  have m4 := storeSlot m3 s4 (word k.pos)
  have im4 := loaded e m4
  have endMem := storeSlot m4 sh (word k.pos)
  simp [read,link,nilLink,hn] at im1 im2 im3 endMem old im4 nn
  let xs : List (Fin 51) := [40, 41, 42, 43, 44, 45, 46, 47, 48]
  have pcAdd (x y : Val) : b+x+y = b+(x+y) := BitVec.add_assoc ..
  have plus8 (a : Word) (i : Nat) : a + word i + 8#64 = a + word (i+8) := plus a i 8
  have plus16 (a : Word) (i : Nat) : a + word i + 16#64 = a + word (i+16) := plus a i 16
  have here : t.rip = b+161#64 := h.pc
  have stepPC : word 161 = 161#64 := rfl
  have ob40 (z : Cpu) : observationAt z 40 = ⟨z.rip,3,some (z.regs.r8,8),none⟩ := rfl
  have ob41 (z : Cpu) : observationAt z 41 = ⟨z.rip,4,none,some (z.regs.rsi + z.regs.rdx,8)⟩ := rfl
  have ob42 (z : Cpu) : observationAt z 42 = ⟨z.rip,5,none,some (z.regs.rsi + z.regs.rdx + 8,8)⟩ := rfl
  have ob43 (z : Cpu) : observationAt z 43 = ⟨z.rip,7,none,none⟩ := rfl
  have ob44 (z : Cpu) : observationAt z 44 = ⟨z.rip,5,none,some (z.regs.rsi + z.regs.rdx + 16,8)⟩ := rfl
  have ob45 (z : Cpu) : observationAt z 45 = ⟨z.rip,3,none,none⟩ := rfl
  have ob46 (z : Cpu) : observationAt z 46 = ⟨z.rip,2,none,none⟩ := rfl
  have ob47 (z : Cpu) : observationAt z 47 = ⟨z.rip,5,none,some (z.regs.rsi + z.regs.rax + 16,8)⟩ := rfl
  have ob48 (z : Cpu) : observationAt z 48 = ⟨z.rip,3,none,some (z.regs.r8,8)⟩ := rfl
  have loc : Located b t xs := by
    simp [Located,offsets,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,hn,link,nilLink,e.c195,im1,im2,im3,endMem,old,im4,nn,applyEdits,insert,write,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  have val : trace t xs = attach b s.regs.rdi q k := by
    simp [trace,ob40,ob41,ob42,ob43,ob44,ob45,ob46,ob47,ob48,attach,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,hn,link,nilLink,e.c195,im1,im2,im3,endMem,old,im4,nn,applyEdits,insert,write,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  refine ⟨roll t xs,check e loc val ?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Safe,inside,attach,hn]
    exact ⟨Or.inr (Or.inr ⟨_,sh,rfl⟩),⟨_,s0,rfl⟩,⟨_,s1,rfl⟩,⟨_,s2,rfl⟩,⟨_,s4,rfl⟩,⟨_,sh,rfl⟩⟩
  all_goals simp [here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,hn,link,nilLink,e.c195,im1,im2,im3,endMem,old,im4,nn,applyEdits,insert,write,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  all_goals first | exact h.held | exact h.intact | rfl

end Libp2p.HeapFree.X86_64
