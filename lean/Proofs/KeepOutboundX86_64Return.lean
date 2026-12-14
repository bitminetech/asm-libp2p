import Proofs.KeepOutboundX86_64Loop

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {c : Context} {s t u : Cpu} {m n : Mem} {a b : Val} {ps : List Peer} {q : Cursor} {i j k : Nat}
open VarintLength.X86_64 (writeN_outside may_readN)
open MplexHeader.X86_64.Memory (Agree)

def exitTrace (c : Context) :=
  [plain c 263,plain c 265,slotOp c 269 false 8,slotOp c 271 false 9,
    slotOp c 273 false 10,slotOp c 275 false 11,slotOp c 277 false 12,
    slotOp c 278 false 13,slotOp c 279 false 14]

theorem exitSafe (c : Context) : Safe c (exitTrace c) := by
  intro ev he x hx
  simp only [exitTrace,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [plain,slotOp,List.mem_singleton,List.not_mem_nil] at hx
  all_goals first | contradiction | subst x;first | exact .stack (by decide) | exact .ret

structure Returned (c : Context) (s t : Cpu) : Prop where
  pc : t.rip = c.stop
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  result : t.regs.rax = 0
  data : Data c s (adjust c.input) t.mem
  rbx : t.regs.rbx = s.regs.rbx
  rbp : t.regs.rbp = s.regs.rbp
  r12 : t.regs.r12 = s.regs.r12
  r13 : t.regs.r13 = s.regs.r13
  r14 : t.regs.r14 = s.regs.r14
  r15 : t.regs.r15 = s.regs.r15

set_option linter.unusedSimpArgs false in
theorem finish (e : Entry c s) (done : Done c s (adjust c.input) t) :
    ∃ u, Steps c (exitTrace c) t u ∧ Returned c s u := by
  obtain ⟨h,p0⟩ := done
  have l0 := h.running
  have code := h.data.outside.loaded e
  have ret := h.data.outside.returnWord e
  have top : c.slot 1 + 56 = c.slot 8 := slotPlus c 1 7
  obtain ⟨s1,r1,⟨p1,l1,g1,m1⟩,k1⟩ :=
    runBlock (c:=c) (site69 _ _ _) p0 l0 code
  obtain ⟨s2,r2,⟨p2,l2,g2,m2⟩,k2⟩ :=
    runBlock (c:=c) (site70 _ _ _) p1 l1 (by rw [m1];exact code)
  rw [m1] at m2
  simp only [g1,h.sp,top] at g2
  obtain ⟨s3,r3,⟨p3,l3,g3,m3⟩,k3⟩ :=
    runBlock (c:=c) (site71 _ _ _) p2 l2 (by rw [m2];exact code)
  rw [m2] at m3
  simp only [g2,m2,slot_next c 8,h.data.savedRegs 8 (by decide) (by decide)] at r3 g3
  obtain ⟨s4,r4,⟨p4,l4,g4,m4⟩,k4⟩ :=
    runBlock (c:=c) (site72 _ _ _) p3 l3 (by rw [m3];exact code)
  rw [m3] at m4
  simp only [g3,m3,slot_next c 9,h.data.savedRegs 9 (by decide) (by decide)] at r4 g4
  obtain ⟨s5,r5,⟨p5,l5,g5,m5⟩,k5⟩ :=
    runBlock (c:=c) (site73 _ _ _) p4 l4 (by rw [m4];exact code)
  rw [m4] at m5
  simp only [g4,m4,slot_next c 10,h.data.savedRegs 10 (by decide) (by decide)] at r5 g5
  obtain ⟨s6,r6,⟨p6,l6,g6,m6⟩,k6⟩ :=
    runBlock (c:=c) (site74 _ _ _) p5 l5 (by rw [m5];exact code)
  rw [m5] at m6
  simp only [g5,m5,slot_next c 11,h.data.savedRegs 11 (by decide) (by decide)] at r6 g6
  obtain ⟨s7,r7,⟨p7,l7,g7,m7⟩,k7⟩ :=
    runBlock (c:=c) (site75 _ _ _) p6 l6 (by rw [m6];exact code)
  rw [m6] at m7
  simp only [g6,m6,slot_next c 12,h.data.savedRegs 12 (by decide) (by decide)] at r7 g7
  obtain ⟨s8,r8,⟨p8,l8,g8,m8⟩,k8⟩ :=
    runBlock (c:=c) (site76 _ _ _) p7 l7 (by rw [m7];exact code)
  rw [m7] at m8
  simp only [g7,m7,slot_next c 13,h.data.savedRegs 13 (by decide) (by decide)] at r8 g8
  obtain ⟨s9,r9,⟨p9,l9,g9,m9⟩,k9⟩ :=
    runBlock (c:=c) (site77 _ _ _ (by rw [g8,m8];simp only;rw [ret];exact e.returnCanonical)) p8 l8 (by rw [m8];exact code)
  rw [m8] at m9
  simp only [g8,m8,slot_next c 14,ret] at r9 g9 p9
  refine ⟨s9,⟨r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9)))))))),exitSafe c,
    k1.trans (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9))))))))⟩,
    p9,?_,l9,?_,m9.symm ▸ h.data,?_,?_,?_,?_,?_,?_⟩
  · rw [g9,e.stack];exact (slot_next c 14).symm
  all_goals rw [g9] <;> rfl

theorem serial (c : Context) :
    ∃ tr : List Event, tr.length ≤ 64 * (c.input.peers.length + prefixSize c.input) + 58 ∧
      ∀ s, Entry c s → ∃ t, Steps c tr s t ∧ Returned c s t := by
  obtain ⟨a,len,run⟩ := throughLoop c
  refine ⟨a++exitTrace c,?_,?_⟩
  · rw [List.length_append,show (exitTrace c).length = 9 from rfl];omega
  · intro s e
    obtain ⟨t,r,done⟩ := run s e
    obtain ⟨u,r',post⟩ := finish e done
    exact ⟨u,r.join r',post⟩

end Libp2p.KeepOutbound.X86_64
