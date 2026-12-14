import Proofs.KeepOutboundX86_64Spill
import Proofs.KeepOutboundX86_64Choose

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

def initTrace (c : Context) : List Event :=
  [slotOp c 17 true 4,(c.base+22,[(false,c.limits,8)]),(c.base+25,[(false,c.limits+8,8)]),
    (c.base+29,[(false,c.limits+16,8)]),slotOp c 33 true 3,plain c 38,plain c 41,
    plain c 45,slotOp c 48 true 1]

theorem initSafe (c : Context) : Safe c (initTrace c) := by
  intro ev he a ha
  simp only [initTrace,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [plain,slotOp,List.mem_singleton,List.not_mem_nil] at ha
  all_goals first | contradiction | subst a
  · exact .stack (by decide)
  · rw [← BitVec.add_zero c.limits]
    exact .limit (i:=0) (by decide)
  · exact .limit (i:=1) (by decide)
  · exact .limit (i:=2) (by decide)
  · exact .stack (by decide)
  · exact .stack (by decide)

set_option linter.unusedSimpArgs false in
theorem beginLoop (e : Entry c s) :
    ∃ t, Steps c (saveTrace c ++ initTrace c) s t ∧ Inv c s ⟨.count,c.input.peers,0,0,0⟩ t := by
  obtain ⟨u,start,⟨p0,l0,g0,m0⟩⟩ := save e
  have d := spillCore e (k:=6) (by decide)
  let a := (spill c s 6).writeSize .q (c.slot 4) c.node
  have da : Core c s c.input.peers a := d.push e (by decide) _
  let b := a.writeSize .q (c.slot 3) (a.readSize .q (c.limits+16))
  have db : Core c s c.input.peers b := da.push e (by decide) _
  have x : c.slot 1 + 24 = c.slot 4 := slotPlus c 1 3
  have y : c.slot 1 + 16 = c.slot 3 := slotPlus c 1 2
  have node : a.readSize .q (c.slot 4) = c.node := readSize_writeSize_q _ _ _
  have quota : (a.readSize .q (c.limits+16)).toNat = c.input.quota :=
    (congrArg BitVec.toNat (da.outside.limit e (k:=2) (by decide))).trans e.quota
  have size : (a.readSize .q (c.limits+8)).toNat = c.input.peers.length :=
    (congrArg BitVec.toNat (da.outside.limit e (k:=1) (by decide))).trans e.size
  have held : (a.readSize .q c.limits).toNat = c.input.kept := by
    have eq := da.outside.limit e (k:=0) (by decide)
    simp at eq
    rw [eq,e.held]
  have data : Data c s c.input.peers b := by
    refine ⟨db,((spillSaved c s).push (k:=4) (by decide) _).push (k:=3) (by decide) _,?_,?_⟩
    · unfold b;rw [unchanged _ _ (by decide) (by decide) (by decide),node]
    · unfold b;rw [readSize_writeSize_q,quota]
  obtain ⟨s1,r1,⟨p1,l1,g1,m1⟩,k1⟩ :=
    runBlock (c:=c) (site8 _ _ _) p0 l0 (by rw [m0]; exact d.outside.loaded e)
  simp only [g0,m0,prepared,e.array,e.node,e.limits,x,y] at r1 g1 m1
  change s1.mem = a at m1
  obtain ⟨s2,r2,⟨p2,l2,g2,m2⟩,k2⟩ :=
    runBlock (c:=c) (site9 _ _ _) p1 l1 (by rw [m1]; exact da.outside.loaded e)
  simp only [g1,m1,prepared,e.array,e.node,e.limits,x,y] at r2 g2 m2
  obtain ⟨s3,r3,⟨p3,l3,g3,m3⟩,k3⟩ :=
    runBlock (c:=c) (site10 _ _ _) p2 l2 (by rw [m2]; exact da.outside.loaded e)
  simp only [g2,m2,prepared,e.array,e.node,e.limits,x,y] at r3 g3 m3
  obtain ⟨s4,r4,⟨p4,l4,g4,m4⟩,k4⟩ :=
    runBlock (c:=c) (site11 _ _ _) p3 l3 (by rw [m3]; exact da.outside.loaded e)
  simp only [g3,m3,prepared,e.array,e.node,e.limits,x,y] at r4 g4 m4
  obtain ⟨s5,r5,⟨p5,l5,g5,m5⟩,k5⟩ :=
    runBlock (c:=c) (site12 _ _ _) p4 l4 (by rw [m4]; exact da.outside.loaded e)
  simp only [g4,m4,prepared,e.array,e.node,e.limits,x,y] at r5 g5 m5
  change s5.mem = b at m5
  obtain ⟨s6,r6,⟨p6,l6,g6,m6⟩,k6⟩ :=
    runBlock (c:=c) (site13 _ _ _) p5 l5 (by rw [m5]; exact db.outside.loaded e)
  simp only [g5,m5,prepared,e.array,e.node,e.limits,x,y] at r6 g6 m6
  obtain ⟨s7,r7,⟨p7,l7,g7,m7⟩,k7⟩ :=
    runBlock (c:=c) (site15 _ _ _) p6 l6 (by rw [m6]; exact db.outside.loaded e)
  simp only [g6,m6,prepared,e.array,e.node,e.limits,x,y] at r7 g7 m7
  obtain ⟨s8,r8,⟨p8,l8,g8,m8⟩,k8⟩ :=
    runBlock (c:=c) (site16 _ _ _) p7 l7 (by rw [m7]; exact db.outside.loaded e)
  simp only [g7,m7,prepared,e.array,e.node,e.limits,x,y] at r8 g8 m8
  have path : Steps c (initTrace c) u s8 :=
    ⟨r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8))))))),initSafe c,
      k1.trans (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8)))))))⟩
  refine ⟨s8,start.join path,⟨⟨?_,l8,?_,start.kept.trans path.kept⟩,?_,?_,?_,?_,?_,
    fun h => (h rfl).elim⟩,p8⟩
  · rw [m8];exact data.push e (by decide) (by decide) (by decide) _
  · rw [g8]
  · rw [g8]
  · rw [g8]
    simp only
    simp only [held,size,prefixSize]
    split <;> simp only [held,size] <;> omega
  · rw [g8];exact size
  · rw [g8];rfl
  · rw [m8,readSize_writeSize_q];rfl

end Libp2p.KeepOutbound.X86_64
