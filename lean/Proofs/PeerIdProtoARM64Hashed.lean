import Proofs.PeerIdProtoARM64Coverage

namespace Libp2p.PeerIdProto.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



theorem length_eq (s : State) : (msg s).bytes.size = (count s).toNat := data_length _ _ _

theorem hashed (e : Entry b d s) (size : 42 < (count s).toNat) :
    ∃ u v t, Run b d s u v t ∧ CallSafe b d s u v ∧ Ready b d s u ∧
      Correct b d s t ∧ ABI s t ∧ Frame (buffers b d s) s.mem.read8 t.mem.read8 := by
  obtain ⟨u,pre,r,keptU,tagged,slots⟩ := reach e size
  have entry := prepare (r.grants e) r.prepared
  obtain ⟨v,ran,ok⟩ := invoke (r.grants e) r.prepared
  unfold Input at entry ran
  rw [r.key] at ok
  have caller : CallerEntry (sha b d) u (msg s) 152 := entry
  obtain ⟨whole,previous,code,pair,r0,r1⟩ := frameLink e u v r ran slots
  have safe : CallSafe b d s u v := by
    refine ⟨caller,ran,?_,covered b d s⟩
    intro obs h
    apply strict caller
    exact h
  obtain ⟨exec,_,stable,nv,stack,pc,status,live,_⟩ := ran
  have keptV : kept s v :=
    ⟨stable.trans keptU.1,fun i => (congrFun nv _).trans (keptU.2 i)⟩
  obtain ⟨z,post,mem,sp,ip,run,x0,nvs,platform⟩ := epilogue e code live (pc.trans r.link)
    (stack.trans r.sp) keptV pair r0 r1
  refine ⟨u,v,z,⟨by rw [if_neg (by rw [length_eq]; omega)]; exact ⟨pre,exec⟩,post⟩,safe,r,⟨x0.trans status,?_⟩,
    ⟨nvs,platform,sp,ip,run⟩,?_⟩
  · rw [mem]; exact hashResult e.valid e.header size tagged previous ok
  · rw [mem]; exact whole

end Libp2p.PeerIdProto.ARM64
