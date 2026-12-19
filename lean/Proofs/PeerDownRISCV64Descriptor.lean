import Proofs.PeerDownBytes
import Proofs.PeerDownRISCV64Transport
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem recordFrame (e : Boundary c p s) (room : ShellEvent.Fits c.a.q.action)
    (mem : u.mem = (storeWord p (storeWord p t (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)).mem) :
    Delta p c.a.actionBytes t u := by
  have d0 := Delta.refl p c.a.actionBytes t
  have d1 := Delta.word e d0 (a:=c.a.record+16) (.inr (.inr ⟨room,.inl rfl⟩))
    (fun i hi => e.geometry.actionFields _ ⟨room,.inl rfl⟩ _ ⟨i,hi,rfl⟩) (handle c.a.q)
  have d2 := Delta.word e d1 (a:=c.a.record+24) (.inr (.inr ⟨room,.inr rfl⟩))
    (fun i hi => e.geometry.actionFields _ ⟨room,.inr rfl⟩ _ ⟨i,hi,rfl⟩) (word c.a.q.id.length)
  exact d2.same mem

theorem originalId (e : Boundary c p s) (d : Delta p (staged c) s t) :
    Identity c.a ((p.view t).byteAt) := by
  intro i hi
  refine Eq.trans ?_ (e.identity i hi)
  exact d.view (fun _ h => e.sourceApart _ (stagedOwned _ h) i hi)

theorem jobRead
    (h : Descriptor c.a (loadWord p t) c.work) :
    Copy.RISCV64.readCopyJob p t c.work = jobWords c.a := by
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := h
  have extend (v : BitVec 64) : extend_value false v = v := by
    unfold extend_value sign_extend Sail.BitVec.signExtend
    simp
  unfold Copy.RISCV64.readCopyJob jobWords
  congr 1
  all_goals rw [Copy.RISCV64.descriptorWord,extend]
  · change loadWord p t (c.work+0#64) = _
    rw [BitVec.add_zero];exact w0
  · exact w1
  · exact w2
  · exact w3
  · exact w4
  · exact w5

end Libp2p.PeerDown.RISCV64
