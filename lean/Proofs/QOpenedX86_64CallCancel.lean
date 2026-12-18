import Proofs.StreamAbortX86_64Equal
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64LookupAgreement
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64PathCancel
namespace Libp2p.QOpened.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem callCancel (e : Boundary r b s q) (ok : decision q = .abort) (d : Live s t (b+195))
    (m : t.mem = looked b s q) (x : arg t = ptr s) :
    ∃ u w, Part r b s q cancelPath t u ∧ Piece r b s q u w .cancel ∧ Live s w (b+222) ∧
      w.mem = abortStream b s (looked b s q) q.abort ∧ Stable (Rest s q) (spilled s) w.mem := by
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepCancel e d m (lookedSafe b s q) x
  have back : ret u = (b+222) := by
    unfold ret
    rw [sp,memory]
    exact stored _ _ _
  have args : cancelArgs b s u q := ⟨⟨pc,running,sp,back,p0,p1,memory,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  have en := e.cancelEntry ok u args
  obtain ⟨w,run,abi,_,mw,foot,_⟩ := StreamAbort.X86_64.verified en
  have site := args.1
  have live : Live s w (b+222) := by
    obtain ⟨fixed,pc,sp,run⟩ := abi
    change w.rip = ret u at pc
    exact ⟨pc.trans site.ret,run,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  refine ⟨u,w,part,⟨args,en,run⟩,live,?_,?_⟩
  · rw [mw]
    let v := invoke s (b+222) (ptr s) (frame s+64) (out s) (cancelMem s (looked b s q))
    have memory' : u.mem = v.mem := memory
    have p : u.regs.rdi = v.regs.rdi := p0
    have dest : u.regs.rdx = v.regs.rdx := p2
    have sp' : u.regs.rsp = v.regs.rsp := sp
    change StreamAbort.X86_64.result (b-46640) u q.abort = StreamAbort.X86_64.result (b-46640) v q.abort
    have mar : StreamReset.X86_64.marshal (b-46640+160) (StreamAbort.X86_64.nested (b-46640) u q.abort) = StreamReset.X86_64.marshal (b-46640+160) (StreamAbort.X86_64.nested (b-46640) v q.abort) := by
      funext n f
      simp [StreamAbort.X86_64.result,StreamAbort.X86_64.nested,StreamAbort.X86_64.pending,StreamAbort.X86_64.actions,StreamAbort.X86_64.frame,StreamAbort.X86_64.linked,StreamReset.X86_64.result,StreamReset.X86_64.spills,StreamReset.X86_64.initialFrame,StreamReset.X86_64.marshal,StreamReset.X86_64.frame,StreamReset.X86_64.slot,Cpu.setReg,Regs.set,Value.writeView,Regs.get,ShellSize.X86_64.trunc_quad,memory',sp',p,dest]
    unfold StreamAbort.X86_64.result StreamReset.X86_64.result
    rw [mar]
    simp [StreamAbort.X86_64.result,StreamAbort.X86_64.nested,StreamAbort.X86_64.pending,StreamAbort.X86_64.actions,StreamAbort.X86_64.frame,StreamAbort.X86_64.linked,StreamReset.X86_64.result,StreamReset.X86_64.spills,StreamReset.X86_64.initialFrame,StreamReset.X86_64.marshal,StreamReset.X86_64.frame,StreamReset.X86_64.slot,Cpu.setReg,Regs.set,Value.writeView,Regs.get,ShellSize.X86_64.trunc_quad,memory',sp',p,dest]
  · have delta : Stable (StreamAbort.X86_64.owned u q.abort) u.mem w.mem := foot
    rw [site.mem] at delta
    apply chain (linkRest (packet (lookedSafe b s q) 4 24 (by decide)) (b+222))
    apply weaken delta
    intro y hy
    exact .inr (.inr (e.cancelSpace ok u args y hy))

end Libp2p.QOpened.X86_64
