import Proofs.PeerIdProtoX86_64Coverage

namespace Libp2p.PeerIdProto.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64 platformState savedReg sha256_data_within)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {b : Val} {d : Relocation} {s u v t : Cpu}

theorem length_eq (s : Cpu) : (msg s).bytes.size = (count s).toNat := data_length _ _ _

theorem callResult (h : Ready b d s u) (e : Entry b d s) (size : 42 < (count s).toNat) (tagged : (byteView u.mem).read64 s.regs.rsi = tag) :
    ∃ v, CallSafe b d s u v ∧ Correct b d s v ∧
      Crypto.Baseline.PreservedOutside u.mem.read v.mem.read (buffers b d s).state (buffers b d s).child := by
  have entry := prepare (h.grants e) h.prepared
  obtain ⟨out,ran,ok⟩ := invoke (h.grants e) h.prepared
  change DigestMatches _ u.regs.rsi _ at ok
  rw [h.key] at ok
  have fr : Crypto.Baseline.PreservedOutside u.mem.read out.mem.read (buffers b d s).state (buffers b d s).child := by
    have frame := ran.2.1.frame
    have outEq : Crypto.X86_64.outputRegion u = (buffers b d s).state := by
      change Crypto.Baseline.Region.mk u.regs.rsi 32 = _
      rw [h.key]; rfl
    have stack : Crypto.X86_64.stackRegion u = (buffers b d s).child := by
      change Crypto.Baseline.Region.mk (u.regs.rsp - 504) 512 = _
      rw [h.sp]
      change Crypto.Baseline.Region.mk ((buffers b d s).pack - 8 - 504) 512 =
        Crypto.Baseline.Region.mk ((buffers b d s).pack - 512) 512
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      rfl
    rw [outEq,stack] at frame
    exact frame
  refine ⟨out, ⟨entry, sha256_data_within entry, ran, covered b d s⟩, ⟨?_,hashResult e.valid e.header size tagged fr ok⟩,fr⟩
  · have status := ran.2.1.status
    unfold material at status
    erw [sha_status _ h.packed.sizeBound] at status
    exact status

theorem hashed (e : Entry b d s) (size : 42 < (count s).toNat) :
    ∃ u v t, Run b d s u v t ∧ CallSafe b d s u v ∧ Ready b d s u ∧
      Correct b d s t ∧ ABI s t ∧ Frame (buffers b d s) s.mem.read t.mem.read := by
  obtain ⟨u,pre,ready,kept,tagged,addr⟩ := reach e size
  obtain ⟨v,safe,correct,frame⟩ := callResult ready e size tagged
  have whole : Frame (buffers b d s) s.mem.read v.mem.read := ready.stable.thenCall e.valid frame
  have ran := safe.2.2.1
  have res := ran.2.1
  have pc := res.pc.trans ready.link
  have sp : v.regs.rsp = (buffers b d s).pack := by
    refine res.stack.trans ?_
    change u.regs.rsp + 8 = _
    rw [ready.sp,BitVec.sub_add_cancel]
  have link : v.mem.readSize .q s.regs.rsp = returningTo s := by
    apply Eq.trans _ addr
    rw [byteView_read64,byteView_read64]
    apply same64
    intro i
    have site : (buffers b d s).localArea.Contains (s.regs.rsp + word i.val) := by
      have eq : s.regs.rsp = (buffers b d s).pack + word 8 := (BitVec.sub_add_cancel _ _).symm
      rw [eq,BitVec.add_assoc,← BitVec.ofNat_add]
      exact e.valid.localAt _ (by change 8+i.val < 16; omega)
    have free := e.valid.localFree _ site
    exact frame _ free.1 free.2
  obtain ⟨t,post,mem,regs,ip,live,plat⟩ := epilogue e pc res.live sp link whole
  refine ⟨u,v,t,⟨by rw [if_neg (by rw [length_eq]; omega)]; exact ⟨pre,ran.1⟩,post⟩,safe,ready,⟨?_,?_⟩,
    ⟨⟨plat.trans (ran.2.2.erase.platform.trans kept.1),?_⟩,ip,?_,live⟩,?_⟩
  · rw [regs]; exact correct.1
  · rw [mem]; exact correct.2
  · intro i
    refine Eq.trans ?_ ((res.saved i).trans (kept.2 i))
    rw [regs]
    exact preserved v (s.regs.rsp + 8) v.regs.rax v.regs.rsi i
  · rw [regs]
  · rw [mem]; exact whole

end Libp2p.PeerIdProto.X86_64
