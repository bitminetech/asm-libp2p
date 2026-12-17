import Proofs.CandidatesRISCV64Data
noncomputable section
namespace Libp2p.Candidates.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 80} {xs : List Index} {k l : Nat} {v : Index}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

theorem stableCell (st : Stable p s t) (a : Address) (v : Index)
    (within : ∀ i < 4, p.ordinary (a + word i)) :
    Stable p s (patchU32 t a v) := by
  unfold patchU32
  generalize hx : List.range 4 = indices
  have valid : ∀ i ∈ indices, i < 4 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact st
  | cons i rest ih =>
    apply ih
    · exact ⟨st.registers, st.tags, st.effects, st.cycles, st.choices,
        st.ordinary.trans (RAMFrame.insert (within i (valid i (by simp))) _)⟩
    · intro j member;exact valid j (by simp [member])

theorem cellAligned (e : Boundary c p s) (k : Nat) : (cell c.list k).toNat % 4 = 0 := by
  have h := e.listAligned
  simp only [cell,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  simp [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,show c.list.toNat % 4 = 0 by omega]


open Sail.ConcurrencyInterfaceV1.PreSail
theorem execute_load32 (s : Machine) (src dst : regidx)
    (word : BitVec 32) (after : Machine)
    (target : (wX_bits dst (word.setWidth 64)).run s = .ok () after)
    (read : (vmem_read src (sign_extend (m := 64) (4 : BitVec 12)) 4 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 4 src dst true 4).run s = .ok (.Retire_Success ()) after := by
  have asserted : ((LeanRV64D.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have extension : extend_value true word = word.setWidth 64 := rfl
  simp only [execute_LOAD, run_bind, asserted, read, extension, target, run_pure, RETIRE_SUCCESS]

theorem Live.loadState (l : Live c p s t i) (e : Boundary c p s)
    (src dst : regidx) (reg : Register) (castWord : Address → RegisterType reg)
    (shape : (siteAt i).scalar = .LOAD (4,src,dst,true,4))
    (hk : k < c.q.count)
    (pointer : (rX_bits src).run (prepared c.base i t) = .ok (peer c.table k) (prepared c.base i t))
    (value : loadPeer p t (peer c.table k + 4) = v)
    (write : ∀ m w, (wX_bits dst w).run m = .ok () (put m reg (castWord w)))
    (changed : volatile reg = true) (other : .nextPC ≠ reg)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := advanceRegister c.base i t reg (castWord (v.setWidth 64))
    Edge c i t n ∧ Live c p s n j := by
  apply l.writeReg e reg _ changed other seq
  let m := prepared c.base i t
  have st : Stable p s m := l.stable.put .nextPC _ rfl
  have grant : c.readable (peer c.table k + 4) 4 := .state hk
  obtain ⟨status,mode,h1,h2,h3,h4⟩ := e.dataProfile m st
  have ram := PeerConns.RISCV64.phase_vmem_from_RAM src status mode h1 h2 h3 h4
    (e.read m st _ 4 grant).ordinary (e.aligned _ _ grant)
    pointer (show peer c.table k + sign_extend (m:=64) (4#12) = peer c.table k + 4 from rfl) (e.readUnmasked m st _ 4 grant)
  have data : mappedBytes (p.view m) (peer c.table k + 4) 4 = v := value
  rw [data] at ram
  rw [shape]
  exact execute_load32 m _ _ v _ (write m _) ram

def storeAdvanced (c : Call) (p : Mapping) (i : Fin 80) (t : Machine) (k : Nat) (v : Index) :=
  put (patch c p (prepared c.base i t) k v) .PC (sequentialTarget c.base i)

theorem store_other (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (storeAdvanced c p i t k v).regs.get? reg = t.regs.get? reg := by
  rw [storeAdvanced,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem Live.store (l : Live c p s t i) (e : Boundary c p s)
    (src dst : regidx) (shape : (siteAt i).scalar = .STORE (0,src,dst,4))
    (hk : k < c.q.count)
    (pointer : (rX_bits dst).run (prepared c.base i t) = .ok (cell c.list k) (prepared c.base i t))
    (value : (rX_bits src).run (prepared c.base i t) = .ok (v.setWidth 64) (prepared c.base i t))
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := storeAdvanced c p i t k v
    Edge c i t n ∧ Live c p s n j := by
  let m := prepared c.base i t
  have st : Stable p s m := l.stable.put .nextPC _ rfl
  have ram := MuxRst.RISCV64.vmem_write_U32 dst ((v.setWidth 64).setWidth 32)
    (e.write _ st k hk) (cellAligned e k) pointer
  have eff := MuxRst.RISCV64.execute_store_U32 m _ (v.setWidth 64) src dst value ram
  rw [show (v.setWidth 64).setWidth 32 = v by simp] at eff
  have effect : (executeScalar (siteAt i).scalar).run m =
      .ok (.Retire_Success ()) (patch c p m k v) := by rw [shape];exact eff
  refine ⟨l.step e effect (read_put _ _ _),?_,?_,(read_put _ _ _).trans (congrArg some (pc_next _ _ _ seq))⟩
  · apply Stable.put _ .PC _ rfl
    apply stableCell st
    intro n hn
    have h := e.ordinary _ (.inl (listCell e hk n hn))
    rw [e.contiguous _ ⟨k,hk,rfl⟩ n hn] at h
    exact h
  · intro n hn
    have span := region_contains_offset _ e.textValid n (Nat.lt_of_lt_of_le hn
      (by change image.length ≤ executableExtent;decide +kernel))
    have sep := written e hk (p.physical (c.base+word n)) (fun a ha => e.apart a (.inl ha) _ (.inl span))
    rw [← l.loaded n hn]
    change ((patch c p t k v).mem[(p.physical (c.base+word n)).toNat]?).getD 0 = _
    rw [patch,patchU32_outside _ _ _ _ sep];rfl

end Libp2p.Candidates.RISCV64
