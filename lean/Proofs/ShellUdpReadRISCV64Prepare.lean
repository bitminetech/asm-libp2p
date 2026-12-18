import Proofs.ShellUdpReadRISCV64Receive
import Proofs.ShellUdpReadRISCV64Result
import Proofs.ShellUdpReadRISCV64Held
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {q : Request} {d : Reply}

theorem reserveLength (b : Boundary p s base state stop) (h : Held p s state stop q t) :
    Held p s state stop q (store p t (lengthPtr state) 128) := by
  apply Held.after b h
  intro x free
  apply ShellLayout.RISCV64.patchWord_outside
  intro j hj eq
  apply free
  refine .inl ⟨192+j,by omega,by omega,?_⟩
  change x = p.physical (state.frame+word 192) + word j at eq
  rw [eq,← b.contiguous _ (scratch b 192 (by decide) (by decide)) j hj]
  simp only [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem Held.resume (b : Boundary p s base state stop) (h : Held p s state stop q u)
    (space : 2112 ≤ q.room) (bound : d.bytes.length ≤ 2048) (r : Resume p base state q d u v) :
    Held p s state stop q v := by
  apply Held.after b h
  intro x free
  apply r.memory x
  rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · apply free
    refine .inl ⟨64+j,by omega,by omega,?_⟩
    simp only [source,word,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  · apply free
    simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using
      (Private.eventByte (p := p) h.valid h.extent space (64+j) (by omega))

theorem roomStep (b : Boundary p s base state stop) (l : Live p s base t 15)
    (c : Cursor state t) (h : Held p s state stop q t) :
    ∃ u, Prefix p base stop state t (roomTrace base state) u ∧
      Held p s state stop q u ∧ Cursor state u ∧ u.mem = t.mem ∧
      (q.room < 2112 → Live p s base u 56) ∧
      (2112 ≤ q.room → Live p s base u 23 ∧ u.regs.get? .x6 = some (word q.offset) ∧
        u.regs.get? .x7 = some (word q.count)) := by
  obtain ⟨m,path,ml,sp,ctx,ev,idx,fd,x,off,cnt,limit,mem⟩ :=
    doRoom b l (q := q) c.sp c.ctx c.events c.index c.socket h.total h.offset h.count
  have branch := branch22 b ml x limit
  rw [roomWord q h.valid,show (4096#64+18446744073709549632#64).toNat = 2112 by decide] at branch
  split at branch
  · rename_i short
    refine ⟨_,path.append branch,h.congr mem,?_,mem,fun _ => ml.jumped,fun space => by omega⟩
    constructor <;> simp (disch := decide) only [jumpAdvanced,prepared,read_put_other,sp,ctx,ev,idx,fd]
  · rename_i full
    refine ⟨_,path.append branch,h.congr mem,?_,mem,fun short => by omega,
      fun _ => ⟨ml.fallen (by decide),?_,?_⟩⟩
    all_goals try constructor
    all_goals simp (disch := decide) only [fallthrough,prepared,read_put_other,sp,ctx,ev,idx,fd,off,cnt]

theorem prepare (b : Boundary p s base state stop) (links : Linked p s base state)
    (l : Live p s base t 15) (c : Cursor state t) (h : Held p s state stop q t)
    (space : 2112 ≤ q.room) (bound : d.bytes.length ≤ 2048)
    {y : Machine} {tr : List Observation} (seen : Prefix p base stop state y tr t) :
    ∃ u, Run p base state stop y (tr ++ (roomTrace base state ++ receiveTrace base state)) u ∧
      Ready p base state q u ∧ Same (Temp p state) t u ∧
      ∀ v, Resume p base state q d u v →
        Live p s base v 36 ∧ Held p s state stop q v ∧ Cursor state v ∧
        v.regs.get? .x21 = some (dest state q) := by
  obtain ⟨m,path,mh,mc,eq,_,ok⟩ := roomStep b l c h
  obtain ⟨ml,off,cnt⟩ := ok space
  obtain ⟨u,recv,ul,sp,ctx,ev,idx,fd,dst,sock,ptr,len,flags,src,n,num,mem⟩ :=
    doReceive b ml (q := q) mc.sp mc.ctx mc.events mc.index mc.socket off cnt
  have pc : u.regs.get? .PC = some (base+140) := ul.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) y
      (tr ++ (roomTrace base state ++ receiveTrace base state)) u :=
    seen _ _ (path _ _ (recv _ _ (.done _ (.inr (.inl pc)))))
  have addr : (state.events+word q.offset)+word q.count = dest state q := by
    rw [dest,Request.cursor,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [addr] at dst ptr
  have cap : readAt p u (lengthPtr state) = 128 := by
    have value := onStack b m 128 192 (by decide) (by decide)
    simpa only [readAt,lengthPtr,Placement.view,mem] using value
  refine ⟨u,segment run,⟨space,pc,sock,ptr,len,flags,src,n,num,⟨sp,stackAligned b⟩,cap,
    links.packet q h.valid h.extent space,links.scratch,
    fetch_for_boundary b ul.stable ul.image (siteAt_mem 35) ul.pc,
    decoded_with_extensions u (b.profile u ul.stable).2 (siteAt_mem 35)⟩,?_,?_⟩
  · have same : Same (Temp p state) t m := fun x _ => by rw [eq]
    exact (Same.stackWrite b same 128 192 (by decide) (by decide)).congr mem
  · intro v reply
    have vh := ((reserveLength b mh).congr mem).resume b space bound reply
    refine ⟨⟨ul.stable.trans reply.stable,vh.code links b,reply.pc⟩,vh,?_,?_⟩
    all_goals try constructor
    all_goals rw [reply.keep _ (by decide) (by decide) (by decide)] <;> assumption

end Libp2p.ShellUdpRead.RISCV64
