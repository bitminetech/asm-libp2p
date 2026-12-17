import Models.ShellInitRISCV64Trace
import Proofs.ShellInitRISCV64SlotLoop
import Proofs.ShellInitRISCV64RecordLoop
import Proofs.ShellInitRISCV64Fixed
import Proofs.ShellInitRISCV64Ready
import Proofs.ShellInitRISCV64Beginfill
import Proofs.ShellInitRISCV64Call
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellLayout (Params valid stride rounded entriesOffset pollOffset)
open Libp2p.VarintLength.RISCV64 (patchWord_mem_congr)

theorem headerWritten (b : Boundary p s base state stop) (cap : 264 ≤ state.size.toNat)
    (q : Params) (same : Same (Buffer p state) v t) :
    Same (Buffer p state) v (header (store p) q t state.ctx) := by
  unfold header
  dsimp only
  refine Same.write b ?_ (dataSlot b 96 (by omega) (by decide)) ⟨96,by omega,rfl⟩
  refine Same.write b ?_ (dataSlot b 88 (by omega) (by decide)) ⟨88,by omega,rfl⟩
  refine Same.write b ?_ (dataSlot b 80 (by omega) (by decide)) ⟨80,by omega,rfl⟩
  refine Same.write b ?_ (dataSlot b 32 (by omega) (by decide)) ⟨32,by omega,rfl⟩
  refine Same.write b ?_ (dataSlot b 24 (by omega) (by decide)) ⟨24,by omega,rfl⟩
  refine Same.write b ?_ (dataSlot b 16 (by omega) (by decide)) ⟨16,by omega,rfl⟩
  refine Same.write b ?_ (dataSlot b 8 (by omega) (by decide)) ⟨8,by omega,rfl⟩
  exact same

theorem headerEqual (p : Placement) (q : Params) (a : Address) (eq : t.mem = v.mem) :
    (header (store p) q t a).mem = (header (store p) q v a).mem := by
  unfold header store
  dsimp only
  iterate 7 apply patchWord_mem_congr
  exact eq

theorem fill (b : Boundary p s base state stop) (h : Back p s base state stop v)
    (room : Room state.ctx state.size (params p state s)) :
    ∃ u, Prefix p base stop state v (fillTrace base state (params p state s)) u ∧
      Live p s base u 39 ∧ u.regs.get? .x2 = some state.frame ∧ u.regs.get? .x10 = some 0 ∧
      u.mem = (initialMemory (store p) (params p state s) v state.ctx).mem ∧ Same (Buffer p state) v u := by
  let q := params p state s
  have cap := room.space
  have fields := h.values room.ok
  have status : v.regs.get? .x10 = some 0#64 := by
    rw [h.status,ShellLayout.reference,if_pos room.ok];rfl
  have cmp : ¬state.size.toNat < (word (required q)).toNat := by
    rw [required,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ShellLayout.contextBytes_fits q room.ok)]
    exact Nat.not_lt.mpr room.fits
  obtain ⟨w,rw,lw,sp,ctx,sock,ptr,num,mem⟩ :=
    doBeginfill b h.live h.stack status h.context (headerRead b h.frame) fields.1 cmp
  have start : SlotInv p s base state v 28 v (state.ctx+40) w :=
    ⟨lw,sp,ctx,sock,ptr,num,addAlign b.stateAligned 40 (by decide),mem,fun _ _ => rfl⟩
  obtain ⟨x,rx,lx,spx,ctxx,sockx,mx,sx⟩ := slotLoop b room start
  obtain ⟨_,f1,f2,f3,f4,f5⟩ := bufferValues b fields (sx.congr mx)
  obtain ⟨y,ry,ly,spy,ctxy,inc,socky,addr,cnt,my⟩ :=
    doFixed b lx (q:=q) spx ctxx sockx f1 f2 f3 f4 f5 cap
  let m := header (store p) q (slots (store p) 28 v (state.ctx+40)) state.ctx
  have same : Same (Buffer p state) v m := headerWritten b cap q sx
  have eq : y.mem = m.mem := Eq.trans (show y.mem = (header (store p) q x state.ctx).mem from my)
    (headerEqual p q state.ctx mx)
  have aligned : (state.ctx+entriesOffset q).toNat % 8 = 0 := by
    simp [entriesOffset,pollOffset,BitVec.toNat_add,BitVec.toNat_mul]
    have a := b.stateAligned
    omega
  have next : RecordInv p s base state v (stride q) q.capacity.toNat m (state.ctx+entriesOffset q) y :=
    ⟨ly,spy,ctxy,socky,addr,by simpa [word] using cnt,inc,aligned,eq,same⟩
  obtain ⟨z,rz,lz,spz,ctxz,_,mz,sz⟩ := recordLoop b room next
  obtain ⟨u,ru,lu,spu,statusu,mu⟩ := doReady b lz spz ctxz cap
  refine ⟨u,rw.append (rx.append (ry.append (rz.append ru))),lu,spu,statusu,?_,?_⟩
  · unfold initialMemory
    dsimp only
    have last := patchWord_mem_congr z _ (p.physical (state.ctx+72#64)) 0#64 mz
    exact mu.trans last
  · have final := Same.write b (v:=0) (sz.congr mz) (dataSlot b 72 (by omega) (by decide)) ⟨72,by omega,rfl⟩
    exact final.congr mu

end Libp2p.ShellInit.RISCV64
