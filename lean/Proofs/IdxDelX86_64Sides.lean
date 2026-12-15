import Proofs.IdxDelX86_64Move
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem higher {u v : Nat} (hu : u ≤ 33554432) (hv : v ≤ 33554432) (f : Flags) :
    Cc.eval .a (Flags.sub .q (word u) (word v) f) = decide (v < u) := by
  rw [PeerEvict.X86_64.above]
  simp [word]
  omega

theorem lower {u v : Nat} (hu : u ≤ 33554432) (hv : v ≤ 33554432) (f : Flags) :
    Cc.eval .be (Flags.sub .q (word u) (word v) f) = !decide (v < u) := by
  rw [← higher hu hv f]
  simp [Cc.eval]

theorem side0 (e : Boundary r b s q) {h j o : Nat} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : ¬ j < h) (c1 : ¬ h < o)
    (inv : Frame (b+150) s q (word h) (word j) t ∧ t.regs.r9 = word o) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (decideTrace b h j o) u ∧ Frame (b+177) s q (word h) (word j) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,origin⟩ := inv
  have im := loaded e st
  have d0 : h ≤ j := by omega
  have d1 : o ≤ h := by omega
  have goOk : canonical (b+177#64) = true := e.branch 177 (by decide)
  let xs : List (Fin 64) := [44, 45, 46, 47]
  have check : Located b t xs ∧ trace t xs = decideTrace b h j o ∧
      Frame (b+177) s q (word h) (word j) (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,origin,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,lower ho hh,lower ho hj,goOk]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,lower ho hh,lower ho hj,goOk,permits]
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem side1 (e : Boundary r b s q) {h j o : Nat} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : ¬ j < h) (c1 : h < o) (c2 : j < o)
    (inv : Frame (b+150) s q (word h) (word j) t ∧ t.regs.r9 = word o) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (decideTrace b h j o) u ∧ Frame (b+177) s q (word h) (word j) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,origin⟩ := inv
  have im := loaded e st
  have d0 : h ≤ j := by omega
  have d1 : o > h := by omega
  have d2 : o > j := by omega
  have goOk : canonical (b+177#64) = true := e.branch 177 (by decide)
  have s1 : ¬ o ≤ h := by omega
  let xs : List (Fin 64) := [44, 45, 46, 47, 48, 49]
  have check : Located b t xs ∧ trace t xs = decideTrace b h j o ∧
      Frame (b+177) s q (word h) (word j) (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,origin,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,lower ho hh,lower ho hj,goOk,s1]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,lower ho hh,lower ho hj,goOk,s1,permits]
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

def stayPrefix (b : Val) : List Observation :=
  sideTrace b ++ lowTrace b ++ highTrace b

theorem side2 (e : Boundary r b s q) {h j o : Nat} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : ¬ j < h) (c1 : h < o) (c2 : ¬ j < o)
    (inv : Frame (b+150) s q (word h) (word j) t ∧ t.regs.r9 = word o) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (stayPrefix b) u ∧ Frame (b+165) s q (word h) (word j) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,origin⟩ := inv
  have im := loaded e st
  have d0 : h ≤ j := by omega
  have d1 : o > h := by omega
  have d2 : o ≤ j := by omega
  have s1 : ¬ o ≤ h := by omega
  let xs : List (Fin 64) := [44, 45, 46, 47, 48, 49]
  have check : Located b t xs ∧ trace t xs = stayPrefix b ∧
      Frame (b+165) s q (word h) (word j) (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,origin,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,lower ho hh,lower ho hj,s1,stayPrefix]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,lower ho hh,lower ho hj,s1,stayPrefix,permits]
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem side3 (e : Boundary r b s q) {h j o : Nat} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : j < h) (c1 : h < o)
    (inv : Frame (b+150) s q (word h) (word j) t ∧ t.regs.r9 = word o) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (decideTrace b h j o) u ∧ Frame (b+138) s q (word h) (word j) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,origin⟩ := inv
  have im := loaded e st
  have d0 : h > j := by omega
  have d1 : o > h := by omega
  have wrapOk : canonical (b+167#64) = true := e.branch 167 (by decide)
  have stayOk : canonical (b+138#64) = true := e.branch 138 (by decide)
  have s0 : ¬ h ≤ j := by omega
  have s1 : ¬ o ≤ h := by omega
  let xs : List (Fin 64) := [44, 45, 51, 52]
  have check : Located b t xs ∧ trace t xs = decideTrace b h j o ∧
      Frame (b+138) s q (word h) (word j) (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,origin,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,lower ho hh,lower ho hj,wrapOk,stayOk,s0,s1]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,lower ho hh,lower ho hj,wrapOk,stayOk,s0,s1,permits]
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem side4 (e : Boundary r b s q) {h j o : Nat} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : j < h) (c1 : ¬ h < o) (c2 : ¬ j < o)
    (inv : Frame (b+150) s q (word h) (word j) t ∧ t.regs.r9 = word o) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (decideTrace b h j o) u ∧ Frame (b+138) s q (word h) (word j) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,origin⟩ := inv
  have im := loaded e st
  have d0 : h > j := by omega
  have d1 : o ≤ h := by omega
  have d2 : o ≤ j := by omega
  have wrapOk : canonical (b+167#64) = true := e.branch 167 (by decide)
  have stayOk : canonical (b+138#64) = true := e.branch 138 (by decide)
  have s0 : ¬ h ≤ j := by omega
  let xs : List (Fin 64) := [44, 45, 51, 52, 53, 54]
  have check : Located b t xs ∧ trace t xs = decideTrace b h j o ∧
      Frame (b+138) s q (word h) (word j) (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,origin,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,lower ho hh,lower ho hj,wrapOk,stayOk,s0]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,lower ho hh,lower ho hj,wrapOk,stayOk,s0,permits]
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem side5 (e : Boundary r b s q) {h j o : Nat} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : j < h) (c1 : ¬ h < o) (c2 : j < o)
    (inv : Frame (b+150) s q (word h) (word j) t ∧ t.regs.r9 = word o) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (decideTrace b h j o) u ∧ Frame (b+177) s q (word h) (word j) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,origin⟩ := inv
  have im := loaded e st
  have d0 : h > j := by omega
  have d1 : o ≤ h := by omega
  have d2 : o > j := by omega
  have wrapOk : canonical (b+167#64) = true := e.branch 167 (by decide)
  have s0 : ¬ h ≤ j := by omega
  let xs : List (Fin 64) := [44, 45, 51, 52, 53, 54]
  have check : Located b t xs ∧ trace t xs = decideTrace b h j o ∧
      Frame (b+177) s q (word h) (word j) (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,origin,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,lower ho hh,lower ho hj,wrapOk,s0]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,lower ho hh,lower ho hj,wrapOk,s0,permits]
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

end Libp2p.IdxDel.X86_64
