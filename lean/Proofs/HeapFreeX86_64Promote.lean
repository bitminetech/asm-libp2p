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


def ascend (b : Val) : List Observation := [⟨b+141,3,none,none⟩,⟨b+144,4,none,none⟩,⟨b+148,3,none,none⟩,
   ⟨b+151,4,none,none⟩,⟨b+155,4,none,none⟩]

theorem checkAscend (e : Boundary r b s q) (h : Loop b s t q k 141)
    (fit : k.InHeap q) (hdr : Header q k.buddy) (buddy : t.regs.r11 = word k.buddy) :
    ∃ u, Checked r b s q t (ascend b) u ∧ Loop b s u q k.parent 159 ∧ u.mem = t.mem := by
  have im := loaded e h.intact
  have pp := parentPos e.valid fit hdr
  simp at pp
  have upHead : word (head k.order) + 8#64 = word (head k.parent.order) := parentHead k
  let xs : List (Fin 51) := [34, 35, 36, 37, 38]
  have pcAdd (x y : Val) : b+x+y = b+(x+y) := BitVec.add_assoc ..
  have plus8 (a : Word) (i : Nat) : a + word i + 8#64 = a + word (i+8) := plus a i 8
  have plus16 (a : Word) (i : Nat) : a + word i + 16#64 = a + word (i+16) := plus a i 16
  have here : t.rip = b+141#64 := h.pc
  have stepPC : word 141 = 141#64 := rfl
  have ob34 (z : Cpu) : observationAt z 34 = ⟨z.rip,3,none,none⟩ := rfl
  have ob35 (z : Cpu) : observationAt z 35 = ⟨z.rip,4,none,none⟩ := rfl
  have ob36 (z : Cpu) : observationAt z 36 = ⟨z.rip,3,none,none⟩ := rfl
  have ob37 (z : Cpu) : observationAt z 37 = ⟨z.rip,4,none,none⟩ := rfl
  have ob38 (z : Cpu) : observationAt z 38 = ⟨z.rip,4,none,none⟩ := rfl
  have loc : Located b t xs := by
    simp [Located,offsets,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,buddy,pp,Value.uval,ShellSize.X86_64.trunc_quad,parentWidth,upTag,upHead,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  have val : trace t xs = ascend b := by
    simp [trace,ob34,ob35,ob36,ob37,ob38,ascend,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,buddy,pp,Value.uval,ShellSize.X86_64.trunc_quad,parentWidth,upTag,upHead,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  refine ⟨roll t xs,check e loc val ?_,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Safe,inside,ascend]

  all_goals simp [here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,buddy,pp,Value.uval,ShellSize.X86_64.trunc_quad,parentWidth,upTag,upHead,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  all_goals first | exact h.held | exact h.intact | rfl

theorem checkPromote (e : Boundary r b s q) (h : Loop b s t q k 141)
    (fit : k.InHeap q) (hdr : Header q k.buddy) (buddy : t.regs.r11 = word k.buddy) :
    ∃ u, Checked r b s q t (promote b) u ∧ Loop b s u q k.parent 77 ∧ u.mem = t.mem := by
  obtain ⟨u,run,hu,m⟩ := checkAscend e h fit hdr buddy
  have back : Checked r b s q u [⟨b+159,2,none,none⟩] (u.setRip (b+77#64)) := by
    refine ⟨?_,by simp [Safe,inside]⟩
    have val : observationAt u 39 = ⟨b+159,2,none,none⟩ := by
      change (⟨u.rip,2,none,none⟩ : Observation) = _
      rw [hu.pc]; rfl
    rw [←val]
    have pc : u.rip = b + BitVec.ofNat 64 offsets[39]! := hu.pc
    refine Segment.next 39 pc hu.live (fetch_site _ _ 39 (by decide) (loaded e hu.intact) hu.pc)
      ?_ (by rw [pc]; exact e.code 39) ?_
    · change permits r (observationAt u 39)
      rw [val];simp [permits]
    rw [instructionEffect 39 u hu.live (by simp),backwards _ b hu.pc e.c77]
    exact .stop _
  exact ⟨_,run.append back,⟨⟨hu.live,rfl,hu.held,hu.stack,hu.intact⟩,hu.heap,hu.pos,
    hu.size,hu.cap,hu.list,hu.tag⟩,m⟩

end Libp2p.HeapFree.X86_64
