import Proofs.PeerIdProtoRISCV64Coverage

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}


set_option maxRecDepth 16000
set_option maxHeartbeats 1250000
theorem length_eq (s : CPU) : (msg s).bytes.size = (count s).toNat := data_length _ _ _

theorem hashed (e : Entry b d s m) (size : 42 < (count s).toNat) :
    ∃ u a v c t n, Run b d s m u a v c t n ∧ CallSafe b d s u a v c ∧ Ready b d s u ∧
      Correct b d s t ∧ ABI s t m n ∧ Frame (buffers b d s) s.mem.read8 t.mem.read8 := by
  obtain ⟨u,a,pre,r,keep,tagged,slot⟩ := reach e size
  obtain ⟨x,j,a1,a2⟩ := pre
  have start := a2.view (a1.view e.view)
  have ab := e.board.of_system (a1.system.trans a2.system)
  have h := prepare (r.grants e) r.prepared
  obtain ⟨c,v,symbolic,perms,ran,output⟩ :=
    invoke (r.grants e) r.prepared a (r.placement e) ab start
  unfold Input at h ran perms symbolic
  rw [r.key] at output
  have entry : SailEntry (sha b d) u a (msg s) 152 := ⟨h,r.placement e,ab,start⟩
  have placed := entry.placement.access_trace entry.caller
  have safe : CallSafe b d s u a v c := ⟨entry,ran,perms,placed,covered b d s⟩
  obtain ⟨actual,agrees,system,res,frame⟩ := ran
  obtain ⟨whole,previous,code,link,allowed⟩ := frameLink e u v r frame slot
  have status : v.reg 10 = 0 := by
    have eq := res.status
    unfold material at eq
    erw [sha_status _ r.packed.sizeBound] at eq
    exact eq
  have kept : preserved s v := by
    refine ⟨res.restored.trans keep.1,?_⟩
    intro reg hreg
    exact (res.untouched _ (List.mem_cons_of_mem _ hreg)).trans (keep.2 _ hreg)
  obtain ⟨t,n,post,mem,sp,pc,ra,x0,nv⟩ := epilogue e (ab.of_system system) agrees
    code (res.pc.trans r.link) (res.sp.trans r.sp) kept link allowed
  refine ⟨u,a,v,c,t,n,⟨by rw [if_neg (by rw [length_eq]; omega)]; exact ⟨⟨x,j,a1,a2⟩,symbolic,actual⟩,post⟩,safe,r,⟨x0.trans status,?_⟩,
    ⟨nv,sp,pc,ra,((a1.system.trans a2.system).trans system).trans post.system,post.view agrees⟩,?_⟩
  · rw [mem]; exact hashResult e.valid e.header size tagged previous output
  · rw [mem]; exact whole


end Libp2p.PeerIdProto.RISCV64
