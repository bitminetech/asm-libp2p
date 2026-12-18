import Models.ShellListenX86_64WindowsEncoded
import Proofs.ShellSockaddrX86_64Equal
import Proofs.ShellListenX86_64WindowsBridge
namespace Libp2p.ShellListen.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {fd : Word}

theorem encodeEntry (e : EncodeGrant .windows (sockaddrPC b) u) (live : u.ms = none)
    (ip : u.rip = sockaddrPC b) : ShellSockaddr.X86_64.Entry .windows (sockaddrPC b) u :=
  ⟨e.loaded,live,ip,e.code,
    e.input,
    e.native,
    e.length,
    e.stack,
    e.inputAligned,
    e.nativeAligned,
    e.lengthAligned,
    e.stackAligned,
    e.stackPop,
    e.owned,
    e.disjoint,
    e.returnCanonical,
    e.returnOutside⟩

theorem encodeKeep (h : ShellSockaddr.X86_64.Result u v) : Kept u v := by

  have env := h.environment
  simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at env
  exact ⟨h.reg .rbx (by simp),h.reg .rbp (by simp),h.reg .r12 (by simp),
    h.reg .r13 (by simp),h.reg .r14 (by simp),h.reg .r15 (by simp),
    env.1,env.2.1,by rw [env.2.2.2.1]⟩

theorem encodeValue (e : Boundary r b s q) (safe : Stable (owned s q) s.mem u.mem)
    (arg : u.regs.rdi = input s) : ShellSockaddr.X86_64.addressValue u = q.address := by
  have eq (j : Nat) (hi : j+8 ≤ 32) : u.mem.readSize .q (input s+word j) = s.mem.readSize .q (input s+word j) :=
    fixed safe (fun x hit own => e.inputFree _ own (slice hi hit))
  have e0 := (eq 0 (by decide))
  have e8 := (eq 8 (by decide))
  have e16 := (eq 16 (by decide))
  have e24 := (eq 24 (by decide))
  simp [word] at e0 e8 e16 e24
  have port := e.portRead
  have lo := e.lowRead
  have hi := e.highRead
  simp only [BitVec.ofNat_eq_ofNat] at port lo hi
  simp [ShellSockaddr.X86_64.addressValue,arg,e0,e8,e16,e24,e.familyRead,port,lo,hi]

theorem encodeFrame (facts : ShellSockaddr.X86_64.Result u t)
    (arg1 : u.regs.rsi = desc s)
    (arg2 : u.regs.rdx = desc s+128) :
    Stable (Workspace s) u.mem t.mem := by
  intro x outside
  apply facts.memory
  unfold ShellSockaddr.X86_64.Output

  rw [arg1,arg2]
  rintro (⟨j,h⟩ | ⟨j,h⟩) <;> apply outside
  · have cover : j.val < 8 ∨ (8 ≤ j.val ∧ j.val < 16) ∨ (16 ≤ j.val ∧ j.val < 24) ∨ 24 ≤ j.val := by omega
    rcases cover with c|c|c|c
    · apply spaceSlot s 48 (by decide) (by decide)
      refine ⟨j.val-0,by omega,?_⟩
      rw [h]
      change frame s + word 48 + word j.val = frame s + word 48 + word (j.val-0)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      simp only [word,← BitVec.ofNat_add]
      congr 2 <;> omega
    · apply spaceSlot s 56 (by decide) (by decide)
      refine ⟨j.val-8,by omega,?_⟩
      rw [h]
      change frame s + word 48 + word j.val = frame s + word 56 + word (j.val-8)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      simp only [word,← BitVec.ofNat_add]
      congr 2 <;> omega
    · apply spaceSlot s 64 (by decide) (by decide)
      refine ⟨j.val-16,by omega,?_⟩
      rw [h]
      change frame s + word 48 + word j.val = frame s + word 64 + word (j.val-16)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      simp only [word,← BitVec.ofNat_add]
      congr 2 <;> omega
    · apply spaceSlot s 72 (by decide) (by decide)
      refine ⟨j.val-24,by omega,?_⟩
      rw [h]
      change frame s + word 48 + word j.val = frame s + word 72 + word (j.val-24)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      simp only [word,← BitVec.ofNat_add]
      congr 2 <;> omega
  · apply spaceSlot s 176 (by decide) (by decide)
    exact ⟨j.val,j.isLt,by rw [show frame s+word 176 = desc s+128 by rw [desc,BitVec.add_assoc]; rfl];exact h⟩

theorem encode (e : Boundary r b s q) (linked : Linked r b s q)
    (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 219 m v) (c : cursor s q v) (len : v.regs.r14 = fd) :
    ∃ u t, Single r b v (sockaddrTrace b s) u ∧ Encoded b q u t ∧
      StateAt b s 240 t.mem t ∧ cursor s q t ∧ t.regs.r14 = fd ∧
      t.mem.readSize .q (desc s+128) = ShellSockaddr.resultLength q.address ∧
      Stable (Workspace s) m t.mem := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,arg0,arg1,arg2⟩ :=
    sockaddrStep e safe h c fd len
  have frameOk : Stable (Workspace s) m u.mem := by rw [mem];exact sockaddrMemOk
  have st := thenWrite safe (widen frameOk (fun _ hit => .inl hit.1))
  have src := encodeValue e st arg0
  have cov := linked.encode u st arg0 arg1 arg2 stk back
  have entry := encodeEntry cov live ip
  obtain ⟨t,facts,eq,run⟩ := ShellSockaddr.X86_64.invoke entry
  have keep := encodeKeep facts
  refine ⟨u,t,path,⟨entry,src,eq,run⟩,⟨facts.returned.trans back,facts.running,?_,held.combine keep,rfl⟩,c1.keep keep,?_,?_,thenWrite frameOk (encodeFrame facts arg1 arg2)⟩
  · rw [facts.stack,stk,link,BitVec.sub_add_cancel]
  · exact keep.2.2.2.2.1.trans len1
  · unfold ShellSockaddr.X86_64.referenceMemory at eq
    rw [eq,← arg2,readStored,src]

end Libp2p.ShellListen.X86_64.Windows
