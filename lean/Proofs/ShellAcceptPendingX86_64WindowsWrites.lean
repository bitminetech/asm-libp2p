import Proofs.ShellAcceptPendingX86_64WindowsWorkspace
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {j : Nat} {fd : Word} {old : Mem}

def clear1 (s : Cpu) (q : Request) (m : Mem) :=
  store m (events s+word (q.cursor+24)) (0)

def clear2 (s : Cpu) (q : Request) (m : Mem) :=
  store (clear1 s q m) (events s+word (q.cursor+32)) (0)

def clear3 (s : Cpu) (q : Request) (m : Mem) :=
  store (clear2 s q m) (events s+word (q.cursor+40)) (0)

def clear4 (s : Cpu) (q : Request) (m : Mem) :=
  store (clear3 s q m) (events s+word (q.cursor+48)) (0)

theorem clearStep (e : Boundary r b s q) (good : Good s q old m)
    (hdr : Header s q m) (space : 56 ≤ q.room) (_hj : j < 16)
    (h : StateAt b s 207 m v) (c : cursor s q v)
    (loc : v.regs.r14 = events s + word q.cursor)
    (slot : v.regs.r13 = slotPtr s j) (token : v.regs.r15 = fd) :
    ∃ u, Single r b v (clearTrace b s (events s + word q.cursor)) u ∧
      StateAt b s 225 (clear4 s q m) u ∧
      Good s q (clear4 s q old) (clear4 s q m) ∧ Header s q (clear4 s q m) ∧
      cursor s q u ∧ u.regs.r14 = events s + word q.cursor ∧
      u.regs.r13 = slotPtr s j ∧ u.regs.r15 = fd := by
  have hi : q.cursor+56 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ q.cursor := by unfold Request.cursor; have := e.valid.header; omega
  have g0 := good.recordWord e (q.cursor+24) (by omega) (0)
  have h0 := hdr.later e (q.cursor+24) (by omega) (0) (by omega)
  have w0 := e.data (q.cursor+24) 8 (by omega)
  have g1 := g0.recordWord e (q.cursor+32) (by omega) (0)
  have h1 := h0.later e (q.cursor+32) (by omega) (0) (by omega)
  have w1 := e.data (q.cursor+32) 8 (by omega)
  have g2 := g1.recordWord e (q.cursor+40) (by omega) (0)
  have h2 := h1.later e (q.cursor+40) (by omega) (0) (by omega)
  have w2 := e.data (q.cursor+40) 8 (by omega)
  have g3 := g2.recordWord e (q.cursor+48) (by omega) (0)
  have h3 := h2.later e (q.cursor+48) (by omega) (0) (by omega)
  have w3 := e.data (q.cursor+48) 8 (by omega)
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e good.stable
  suffices ∃ u, Single r b v (clearTrace b s (events s + word q.cursor)) u ∧
      StateAt b s 225 (clear4 s q m) u ∧ cursor s q u ∧
      u.regs.r14 = events s+word q.cursor ∧ u.regs.r13 = slotPtr s j ∧ u.regs.r15 = fd by
    obtain ⟨u,path,atEnd,rest⟩ := this
    exact ⟨u,path,atEnd,g3,h3,rest⟩
  obtain ⟨k6,k7,k8⟩ := held
  have im0 := loaded e g0.stable
  have im1 := loaded e g1.stable
  have im2 := loaded e g2.stable
  have im3 := loaded e g3.stable
  simp [word,BitVec.ofNat_add,BitVec.add_assoc,store] at w0 im0 w1 im1 w2 im2 w3 im3
  apply execute (xs:=clearPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,clearPath,
    clearTrace,ip,live,stk,mem,ct,
    ev,nv,loc,slot,token,im,
    BitVec.ofNat_add,store,k6,k7,k8,clear1,
    clear2,clear3,clear4,w0,im0,w1,
    im1,w2,im2,w3,im3]

def record1 (s : Cpu) (_q : Request) (j : Nat) (fd : Word) (m : Mem) :=
  store m (slotPtr s j) (fd)

def record2 (s : Cpu) (q : Request) (j : Nat) (fd : Word) (m : Mem) :=
  store (record1 s q j fd m) (events s+word (q.cursor)) (56)

def record3 (s : Cpu) (q : Request) (j : Nat) (fd : Word) (m : Mem) :=
  store (record2 s q j fd m) (events s+word (q.cursor+8)) (1)

def record4 (s : Cpu) (q : Request) (j : Nat) (fd : Word) (m : Mem) :=
  store (record3 s q j fd m) (events s+word (q.cursor+16)) (fd)

def record5 (s : Cpu) (q : Request) (j : Nat) (fd : Word) (m : Mem) :=
  store (record4 s q j fd m) (events s+word (16)) (word (q.count+56))

theorem recordStep (e : Boundary r b s q) (good : Good s q old m)
    (hdr : Header s q m) (space : 56 ≤ q.room) (hj : j < 16)
    (h : StateAt b s 247 m v) (c : cursor s q v)
    (loc : v.regs.r14 = events s + word q.cursor)
    (slot : v.regs.r13 = slotPtr s j) (token : v.regs.r15 = fd) :
    ∃ u, Single r b v (recordTrace b s (slotPtr s j) (events s + word q.cursor)) u ∧
      StateAt b s 275 (record5 s q j fd m) u ∧
      Good s q (record5 s q j fd old) (record5 s q j fd m) := by
  have hi : q.cursor+56 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ q.cursor := by unfold Request.cursor; have := e.valid.header; omega
  obtain ⟨g0,h0⟩ := pendingChange e good hdr hj fd
  have w0 := (e.table j hj).2
  have g1 := g0.recordWord e (q.cursor) (by omega) (56)
  have h1 := h0.later e (q.cursor) (by omega) (56) (by omega)
  have w1 := e.data (q.cursor) 8 (by omega)
  have g2 := g1.recordWord e (q.cursor+8) (by omega) (1)
  have h2 := h1.later e (q.cursor+8) (by omega) (1) (by omega)
  have w2 := e.data (q.cursor+8) 8 (by omega)
  have g3 := g2.recordWord e (q.cursor+16) (by omega) (fd)
  have h3 := h2.later e (q.cursor+16) (by omega) (fd) (by omega)
  have w3 := e.data (q.cursor+16) 8 (by omega)
  have g4 := g3.recordWord e (16) (by omega) (word (q.count+56))
  have w4 := e.data (16) 8 (by omega)
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e good.stable
  suffices ∃ u, Single r b v (recordTrace b s (slotPtr s j) (events s + word q.cursor)) u ∧
      StateAt b s 275 (record5 s q j fd m) u by
    obtain ⟨u,path,atEnd⟩ := this
    exact ⟨u,path,atEnd,g4⟩
  obtain ⟨k6,k7,k8⟩ := held
  have im0 := loaded e g0.stable
  have im1 := loaded e g1.stable
  have im2 := loaded e g2.stable
  have im3 := loaded e g3.stable
  have im4 := loaded e g4.stable
  have count := h3.2.2
  have rd := (e.header 16 (by decide))
  simp [word,BitVec.ofNat_add,BitVec.add_assoc,store] at w0 im0 w1 im1 w2 im2 w3 im3 w4 im4 count rd
  apply execute (xs:=recordPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,recordPath,
    recordTrace,ip,live,stk,mem,ct,
    ev,nv,loc,slot,token,im,
    BitVec.ofNat_add,store,k6,k7,k8,record1,
    record2,record3,record4,record5,w0,im0,
    w1,im1,w2,im2,w3,im3,
    w4,im4,count,rd]

end Libp2p.ShellAcceptPending.X86_64.Windows
