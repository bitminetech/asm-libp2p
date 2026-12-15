import Proofs.HeapFreeX86_64Parts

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


theorem checkDetach11 (e : Boundary r b s q) (h : Loop b s t q k 97)
    (fit : k.InHeap q) (l : Linked q k.order k.buddy)
    (hd : Holds (read t.mem) s.regs.rdi (joinFields q k))
    (buddy : t.regs.r11 = word k.buddy)
    {x : Nat} (hp : q.prev k.buddy = some x)
    {y : Nat} (hn : q.next k.buddy = some y) :
    ∃ u, Checked r b s q t (detachOnly b s.regs.rdi q k) u ∧ Loop b s u q k 141 ∧ u.regs.r11 = word k.buddy ∧
      u.mem = applyEdits write s.regs.rdi t.mem (unlink q k) := by
  have v := e.valid
  have hdr := HeapFree.inside l.1
  have s0 := slotTag v hdr
  have s1 := slotBlock v hdr 8 (by decide) (by decide)
  have s2 := slotBlock v hdr 16 (by decide) (by decide)
  have im := loaded e h.intact
  have nxt := (law v s.regs.rdi t.mem _ _ (word k.order) s0 s1 (by omega)).trans hd.cons.2.cons.1
  have prv := (law v s.regs.rdi t.mem _ _ (word k.order) s0 s2 (by omega)).trans hd.cons.2.cons.2.cons.1
  have m1 := storeSlot h.intact s0 (word k.order)
  have im1 := loaded e m1
  have tag := tagOrder v fit



  have prev := l.2.1
  rw [hp] at prev
  have pn := notNil v (HeapFree.inside prev.1)
  have s3 := slotBlock v (HeapFree.inside prev.1) 8 (by decide) (by decide)

  have m2 := storeSlot m1 s3 (link (q.next k.buddy))
  have im2 := loaded e m2

  have next := l.2.2.1
  rw [hn] at next
  have nn := notNil v (HeapFree.inside next.1)
  have s4 := slotBlock v (HeapFree.inside next.1) 16 (by decide) (by decide)
  have m3 := storeSlot m2 s4 (link (q.prev k.buddy))
  have im3 := loaded e m3
  simp [read,write,hp,hn,link,nilLink] at im1 im2 m2 prv nxt pn im3 m3 nn
  let xs : List (Fin 51) := [22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33]
  have pcAdd (x y : Val) : b+x+y = b+(x+y) := BitVec.add_assoc ..
  have plus8 (a : Word) (i : Nat) : a + word i + 8#64 = a + word (i+8) := plus a i 8
  have plus16 (a : Word) (i : Nat) : a + word i + 16#64 = a + word (i+16) := plus a i 16
  have here : t.rip = b+97#64 := h.pc
  have stepPC : word 97 = 97#64 := rfl
  have ob22 (z : Cpu) : observationAt z 22 = ⟨z.rip,3,none,none⟩ := rfl
  have ob23 (z : Cpu) : observationAt z 23 = ⟨z.rip,4,none,some (z.regs.rsi + z.regs.r11,8)⟩ := rfl
  have ob24 (z : Cpu) : observationAt z 24 = ⟨z.rip,5,some (z.regs.rsi + z.regs.r11 + 8,8),none⟩ := rfl
  have ob25 (z : Cpu) : observationAt z 25 = ⟨z.rip,5,some (z.regs.rsi + z.regs.r11 + 16,8),none⟩ := rfl
  have ob26 (z : Cpu) : observationAt z 26 = ⟨z.rip,4,none,none⟩ := rfl
  have ob27 (z : Cpu) : observationAt z 27 = ⟨z.rip,2,none,none⟩ := rfl
  have ob28 (z : Cpu) : observationAt z 28 = ⟨z.rip,5,none,some (z.regs.rsi + z.regs.rcx + 8,8)⟩ := rfl
  have ob29 (z : Cpu) : observationAt z 29 = ⟨z.rip,2,none,none⟩ := rfl
  have ob31 (z : Cpu) : observationAt z 31 = ⟨z.rip,4,none,none⟩ := rfl
  have ob32 (z : Cpu) : observationAt z 32 = ⟨z.rip,2,none,none⟩ := rfl
  have ob33 (z : Cpu) : observationAt z 33 = ⟨z.rip,5,none,some (z.regs.rsi + z.regs.rax + 16,8)⟩ := rfl
  have loc : Located b t xs := by
    simp [Located,offsets,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,hn,hp,link,nilLink,e.c127,e.c130,e.c141,e.c77,tag,buddy,im1,im2,m2,prv,nxt,pn,im3,m3,nn,applyEdits,unlink,write,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  have val : trace t xs = detachOnly b s.regs.rdi q k := by
    simp [trace,ob22,ob23,ob24,ob25,ob26,ob27,ob28,ob29,ob31,ob32,ob33,detachOnly,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,hn,hp,link,nilLink,e.c127,e.c130,e.c141,e.c77,tag,buddy,im1,im2,m2,prv,nxt,pn,im3,m3,nn,applyEdits,unlink,write,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  refine ⟨roll t xs,check e loc val ?_,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simp [Safe,inside,detachOnly,hp,hn]
    exact ⟨⟨_,s0,rfl⟩,Or.inr (Or.inr ⟨_,s1,rfl⟩),Or.inr (Or.inr ⟨_,s2,rfl⟩),⟨_,s3,rfl⟩,⟨_,s4,rfl⟩⟩
  all_goals simp [here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,hn,hp,link,nilLink,e.c127,e.c130,e.c141,e.c77,tag,buddy,im1,im2,m2,prv,nxt,pn,im3,m3,nn,applyEdits,unlink,write,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  all_goals first | exact h.held | exact h.intact | rfl

end Libp2p.HeapFree.X86_64
