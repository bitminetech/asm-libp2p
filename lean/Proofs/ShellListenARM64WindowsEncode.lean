import Models.ShellListenARM64WindowsEncoded
import Proofs.ShellSockaddrARM64Equal
import Proofs.ShellListenARM64WindowsBridge
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {fd : Word}

theorem encodeEntry (e : EncodeGrant .windows (sockaddrPC b) u) (live : u.status = .Running)
    (ip : u.pc = sockaddrPC b) : ShellSockaddr.ARM64.Entry .windows (sockaddrPC b) u :=
  ⟨e.loaded,live,ip,e.codeExtent,
    e.inputRead,
    e.nativeWrite,
    e.lengthWrite,
    e.inputAligned,
    e.nativeAligned,
    e.lengthAligned,
    e.inputExtent,
    e.nativeExtent,
    e.lengthExtent,
    e.nativeInput,
    e.lengthInput,
    e.nativeLength,
    e.nativeCode,
    e.lengthCode,
    e.returnAligned,
    e.returnExecutable,
    e.nativeReturn,
    e.lengthReturn,
    e.returnOutside,
    e.stackAligned⟩

theorem encodeKeep (h : ShellSockaddr.ARM64.Result u v) : Kept u v := by

  have tp := congrArg State.tpidrEl0 h.environment
  refine ⟨?_,?_,tp⟩
  · intro j lo hi
    apply h.reg
    intro hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl <;> revert lo <;> decide
  · intro j _ _
    have same := congrArg (fun s => (State.readVReg128 s j).setWidth 64) h.environment
    exact same

theorem encodeValue (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (arg : u.readReg64 .x0 = input s) : ShellSockaddr.ARM64.addressValue u = q.address := by
  have eq (j : Nat) (hi : j+8 ≤ 32) : u.mem.read64 (input s+word j) = s.mem.read64 (input s+word j) :=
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
  simp [ShellSockaddr.ARM64.addressValue,arg,e0,e8,e16,e24,e.familyRead,port,lo,hi]

theorem encodeFrame (facts : ShellSockaddr.ARM64.Result u t)
    (arg1 : u.readReg64 .x1 = desc s)
    (arg2 : u.readReg64 (.gpr 2) = desc s+128) (eq : t.mem = ShellSockaddr.ARM64.referenceMemory .windows u) :
    Stable (Workspace s) u.mem t.mem := by
  refine ⟨facts.memory.1,?_,facts.memory.canWrite,?_⟩
  · intro p n h
    rw [eq,ShellSockaddr.ARM64.referenceMemory,ShellSockaddr.ARM64.nativeBuffer]
    dsimp only [ShellSockaddr.ARM64.clearNative]
    split <;> simp only [Memory.write32,Memory.write16] <;>
      repeat' first | exact h | apply PeerEvict.ARM64.writeWordReadable | apply PeerEvict.ARM64.writeByteReadable
  intro x outside
  apply facts.memory.2
  unfold ShellSockaddr.ARM64.OutputBytes
  change u.readReg64 .x2 = _ at arg2
  rw [arg1,arg2]
  rintro (⟨j,h⟩ | ⟨j,h⟩) <;> apply outside
  · have cover : j.val < 8 ∨ (8 ≤ j.val ∧ j.val < 16) ∨ (16 ≤ j.val ∧ j.val < 24) ∨ 24 ≤ j.val := by omega
    rcases cover with c|c|c|c
    · apply spaceSlot s 64 (by decide) (by decide)
      refine ⟨⟨j.val-0,by omega⟩,?_⟩
      rw [h]
      change frame s + word 64 + word j.val = frame s + word 64 + word (j.val-0)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      simp only [word,← BitVec.ofNat_add]
      congr 2 <;> omega
    · apply spaceSlot s 72 (by decide) (by decide)
      refine ⟨⟨j.val-8,by omega⟩,?_⟩
      rw [h]
      change frame s + word 64 + word j.val = frame s + word 72 + word (j.val-8)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      simp only [word,← BitVec.ofNat_add]
      congr 2 <;> omega
    · apply spaceSlot s 80 (by decide) (by decide)
      refine ⟨⟨j.val-16,by omega⟩,?_⟩
      rw [h]
      change frame s + word 64 + word j.val = frame s + word 80 + word (j.val-16)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      simp only [word,← BitVec.ofNat_add]
      congr 2 <;> omega
    · apply spaceSlot s 88 (by decide) (by decide)
      refine ⟨⟨j.val-24,by omega⟩,?_⟩
      rw [h]
      change frame s + word 64 + word j.val = frame s + word 88 + word (j.val-24)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      simp only [word,← BitVec.ofNat_add]
      congr 2 <;> omega
  · apply spaceSlot s 192 (by decide) (by decide)
    exact ⟨j,by rw [show frame s+word 192 = desc s+128 by rw [desc,BitVec.add_assoc]; rfl];exact h⟩

theorem encode (e : Boundary b s q) (linked : Linked b s q)
    (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 184 m v) (c : cursor s q v) (len : v.readReg64 (.gpr 24) = fd) :
    ∃ u t, Single b v (sockaddrTrace b s) u ∧ Encoded b q u t ∧
      StateAt b s 200 t.mem t ∧ cursor s q t ∧ t.readReg64 (.gpr 24) = fd ∧
      t.mem.read64 (desc s+128) = ShellSockaddr.resultLength q.address ∧
      Stable (Workspace s) m t.mem := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,arg0,arg1,arg2⟩ :=
    sockaddrStep e safe h c fd len
  have frameOk : Stable (Workspace s) m u.mem := by rw [mem];exact sockaddrMemOk
  have st := thenWrite safe (widen frameOk (fun _ hit => .inl hit.1))
  have src := encodeValue e st arg0
  have cov := linked.encode u st arg0 arg1 arg2 stk back
  have entry := encodeEntry cov live ip
  obtain ⟨t,facts,eq,run⟩ := ShellSockaddr.ARM64.invoke entry
  have keep := encodeKeep facts
  refine ⟨u,t,path,⟨entry,src,eq,run⟩,⟨facts.returned.trans back,facts.running.trans live,?_,held.combine keep,rfl⟩,c1.keep keep,?_,?_,thenWrite frameOk (encodeFrame facts arg1 arg2 eq)⟩
  · exact facts.stack.trans stk
  · exact (keep.1 24 (by decide) (by decide)).trans len1
  · change u.readReg64 .x2 = _ at arg2
    rw [eq,ShellSockaddr.ARM64.referenceMemory,← arg2,readWordWrite,src]

end Libp2p.ShellListen.ARM64.Windows
