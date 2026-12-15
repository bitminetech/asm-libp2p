import Proofs.OnTopicParamsScanX86_64Traverse
import Proofs.TopicFindBounds


namespace Libp2p.OnTopicParamsSearch.X86_64
open Libp2p.TopicGet.Scan.X86_64
open X86
open Libp2p.TopicFind
open Libp2p.TopicFind.X86_64 (stepEffect stepEffectWith load cmp branch zero innerBack outerBack)
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open Libp2p.VarintPut.X86_64 (Region)
def headerSites : List Nat := [0, 1, 2, 3, 4, 5]
def callSites (q : Request) := headerSites ++ loopSites q q.entries

theorem setup {rights : Rights} {b : Word} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    Located rights b s headerSites ∧ Invariant b s q (roll s headerSites) 0 ∧
    eventPath s headerSites = headerTrace b s.regs.rdi s.regs.rsi := by
  obtain ⟨table,total,head,_,_⟩ := entry.data
  have t := entry.table
  have n := entry.count
  simp at t n
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [headerSites, headerTrace, record, proposal,
    Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,TopicFind.X86_64.sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, table, total, head, count_eq, t, n, entry.head,
    entry.entry,entry.live,Cpu.setFlags,Cpu.undefBit,zero, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_comm (BitVec.ofNat 64 q.table) s.regs.rdi]

theorem search_execution {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    let path := callSites q
    let f := roll s path
    Located rights b s path ∧ Found b s q (reference q) f ∧
    eventPath s path =
    headerTrace b s.regs.rdi s.regs.rsi ++ loopTrace b (proposal s.regs.rsi q) (record s.regs.rdi q 0) (name q) q.entries := by
  obtain ⟨pre, inv, trace⟩ := setup entry
  obtain ⟨steps, found, obs⟩ := traverse (rows := q.entries) entry inv (fun _ h => h) (by simp) entry.data.2.2.2.2
  dsimp only [callSites]
  rw [roll_append,eventPath_append,trace,obs]
  exact ⟨pre.append steps,found,rfl⟩

theorem call_size (q : Request) : (callSites q).length ≤ (8 * q.count + 13) * q.entries.length + 15 := by
  have h := scan_bound (name q) 0 [6, 7, 25] (fun _ => [6, 7, 8, 9, 10, 11, 12])
    [13] [14, 15] (fun _ _ => [16, 17, 18, 19]) [20, 21] [22, 23, 24] 8 13
    (fun _ _ => Nat.le_refl _) (fun _ => Nat.le_refl _) 0 (q.entries.map Entry.name)
  rw [name_length,List.length_map] at h
  change (loopSites q q.entries).length ≤ (8 * q.count + 13) * q.entries.length + 3 at h
  simp only [callSites,headerSites,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.OnTopicParamsSearch.X86_64
