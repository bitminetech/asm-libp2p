import Proofs.ShellUdpReadSize
import Proofs.ShellUdpReadX86_64MacOSWorkspace
namespace Libp2p.ShellUdpRead.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : Request}


variable {old : Mem} {p : Request} {n : Nat}

def mark1 (s : Cpu) (p : Request) (n : Nat) (m : Mem) :=
  store m (events s+word (p.cursor)) (word (size n))

theorem mark1OK (e : Boundary r τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room) :
    Good τ s q (mark1 s p n old) (mark1 s p n m) ∧
      Header s p (mark1 s p n m) := by
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  exact ⟨good.recordWord e (p.cursor) (by omega) (word (size n)),
    hdr.later e (p.cursor) (by omega) (word (size n)) (by omega)⟩

def mark2 (s : Cpu) (p : Request) (n : Nat) (m : Mem) :=
  store (mark1 s p n m) (events s+word (p.cursor+8)) (24)

theorem mark2OK (e : Boundary r τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room) :
    Good τ s q (mark2 s p n old) (mark2 s p n m) ∧
      Header s p (mark2 s p n m) := by
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  obtain ⟨good,hdr⟩ := mark1OK (n:=n) e good hdr valid ext space
  exact ⟨good.recordWord e (p.cursor+8) (by omega) (24),
    hdr.later e (p.cursor+8) (by omega) (24) (by omega)⟩

def mark3 (s : Cpu) (p : Request) (n : Nat) (m : Mem) :=
  store (mark2 s p n m) (events s+word (p.cursor+16)) (word p.index)

theorem mark3OK (e : Boundary r τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room) :
    Good τ s q (mark3 s p n old) (mark3 s p n m) ∧
      Header s p (mark3 s p n m) := by
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  obtain ⟨good,hdr⟩ := mark2OK (n:=n) e good hdr valid ext space
  exact ⟨good.recordWord e (p.cursor+16) (by omega) (word p.index),
    hdr.later e (p.cursor+16) (by omega) (word p.index) (by omega)⟩

def mark4 (s : Cpu) (p : Request) (n : Nat) (m : Mem) :=
  store (mark3 s p n m) (events s+word (p.cursor+56)) (word n)

theorem mark4OK (e : Boundary r τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room) :
    Good τ s q (mark4 s p n old) (mark4 s p n m) ∧
      Header s p (mark4 s p n m) := by
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  obtain ⟨good,hdr⟩ := mark3OK (n:=n) e good hdr valid ext space
  exact ⟨good.recordWord e (p.cursor+56) (by omega) (word n),
    hdr.later e (p.cursor+56) (by omega) (word n) (by omega)⟩

def publish (s : Cpu) (p : Request) (n : Nat) (m : Mem) :=
  store (mark4 s p n m) (events s+word (16)) (word (p.count+size n))

theorem publishOK (e : Boundary r τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room) :
    Good τ s q (publish s p n old) (publish s p n m) ∧
      Header s (advance p n) (publish s p n m) := by
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  obtain ⟨good,hdr⟩ := mark4OK (n:=n) e good hdr valid ext space
  exact ⟨good.recordWord e (16) (by omega) (word (p.count+size n)),
    hdr.increment n⟩

theorem recordStep (e : Boundary r τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room)
    (index : q.index = p.index) (bound : n ≤ 2048)
    (h : StateAt b s 151 m v) (c : cursor s q v)
    (loc : v.regs.r14 = events s + word p.cursor) (len : v.regs.r15 = word n) :
    ∃ u, Single r b v (recordTrace b s (events s + word p.cursor)) u ∧
      StateAt b s 31 (publish s p n m) u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv,dv⟩ := c
  have im := loaded e good.stable
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  have cut := sizeWord n bound
  simp [word] at cut
  obtain ⟨k6,k7,k8⟩ := held
  have w0 := e.data (p.cursor) 8 (by omega)
  have g0 := mark1OK (n:=n) e good hdr valid ext space
  have im0 := loaded e g0.1.stable
  have w1 := e.data (p.cursor+8) 8 (by omega)
  have g1 := mark2OK (n:=n) e good hdr valid ext space
  have im1 := loaded e g1.1.stable
  have w2 := e.data (p.cursor+16) 8 (by omega)
  have g2 := mark3OK (n:=n) e good hdr valid ext space
  have im2 := loaded e g2.1.stable
  have w3 := e.data (p.cursor+56) 8 (by omega)
  have g3 := mark4OK (n:=n) e good hdr valid ext space
  have im3 := loaded e g3.1.stable
  have w4 := e.data (16) 8 (by omega)
  have g4 := publishOK (n:=n) e good hdr valid ext space
  have im4 := loaded e g4.1.stable
  have rd := e.header 16 (by decide)
  have count := g3.2.2.2
  simp [word,BitVec.ofNat_add,BitVec.add_assoc,store,mark1,mark2,mark3,mark4,publish] at w0 im0 w1 im1 w2 im2 w3 im3 w4 im4 rd count
  have ok11 : canonical (b+31#64) = true := e.targets 31 (by decide)
  apply execute (xs:=recordPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,recordPath,
    recordTrace,ip,live,stk,mem,ct,
    ev,nv,dv,loc,len,im,
    cut,BitVec.ofNat_add,index,store,k6,k7,
    k8,mark1,mark2,mark3,mark4,publish,
    w0,im0,w1,im1,w2,im2,
    w3,im3,w4,im4,rd,count,
    ok11,Flags.add,BitVec.sub_eq_add_neg]

end Libp2p.ShellUdpRead.X86_64.MacOS
