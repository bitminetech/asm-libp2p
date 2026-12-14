import Proofs.KeepOutboundX86_64PatchOps
import Proofs.KeepOutboundX86_64Identity

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

open VarintLength.X86_64 (RelatedPatch)
set_option maxHeartbeats 20000000

theorem caller_patch (i : Fin offsets.length) : Preserves instructions[i.val]! := by
  obtain ⟨i,hi⟩ := i
  change i < 78 at hi
  have casesIx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 := by omega
  rcases casesIx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact patch_push .rbx 1
  · exact patch_push .rbp 1
  · exact patch_push .r12 2
  · exact patch_push .r13 2
  · exact patch_push .r14 2
  · exact patch_push .r15 2
  · exact patch_subI .rsp 56 4
  · exact patch_move .rbx .rdi 3
  · exact patch_storeQ .rdx {base := some .rsp, disp := 24} 5
  · exact patch_loadQ .rbp {base := some .rsi} 3
  · exact patch_loadQ .r12 {base := some .rsi, disp := 8} 4
  · exact patch_loadQ .rax {base := some .rsi, disp := 16} 4
  · exact patch_storeQ .rax {base := some .rsp, disp := 16} 5
  · exact patch_cmp .rbp .r12 3
  · exact patch_cmov .rbp .r12 4
  · exact patch_xor .r13 .r13 3
  · exact patch_zero {base := some .rsp} 8
  · exact patch_loadQ .rsi {base := some .rsp} 4
  · exact patch_cmp .rsi .rbp 3
  · exact patch_jcc .ae 42 2
  · exact patch_storeQ .rsi {base := some .rsp, disp := 32} 5
  · exact patch_move .rdi .rbx 3
  · exact patch_lea .rsi {base := some .rsp, disp := 32} 5
  · exact patch_loadQ .rdx {base := some .rsp, disp := 24} 5
  · exact patch_lea .rcx {base := some .rsp, disp := 40} 5
  · exact patch_call (-1405) 5
  · exact patch_loadQ .rax {base := some .rsp, disp := 40} 5
  · exact patch_add .r13 .rax 3
  · exact patch_incM {base := some .rsp} 4
  · exact patch_jump (-51) 2
  · exact patch_storeQ .rbp {base := some .rsp} 4
  · exact patch_storeQ .rbp {base := some .rsp, disp := 8} 5
  · exact patch_cmpM .r13 {base := some .rsp, disp := 16} 5
  · exact patch_jcc .ae 136 6
  · exact patch_loadQ .rsi {base := some .rsp} 4
  · exact patch_cmp .rsi .r12 3
  · exact patch_jcc .ae 127 2
  · exact patch_storeQ .rsi {base := some .rsp, disp := 32} 5
  · exact patch_move .rdi .rbx 3
  · exact patch_lea .rsi {base := some .rsp, disp := 32} 5
  · exact patch_loadQ .rdx {base := some .rsp, disp := 24} 5
  · exact patch_lea .rcx {base := some .rsp, disp := 40} 5
  · exact patch_call (-1476) 5
  · exact patch_loadQ .rax {base := some .rsp, disp := 40} 5
  · exact patch_test .rax .rax 3
  · exact patch_jcc .e 80 2
  · exact patch_loadQ .rsi {base := some .rsp, disp := 8} 5
  · exact patch_test .rsi .rsi 3
  · exact patch_jcc .e 79 2
  · exact patch_dec .rsi 3
  · exact patch_storeQ .rsi {base := some .rsp, disp := 8} 5
  · exact patch_storeQ .rsi {base := some .rsp, disp := 32} 5
  · exact patch_move .rdi .rbx 3
  · exact patch_lea .rsi {base := some .rsp, disp := 32} 5
  · exact patch_loadQ .rdx {base := some .rsp, disp := 24} 5
  · exact patch_lea .rcx {base := some .rsp, disp := 40} 5
  · exact patch_call (-1532) 5
  · exact patch_loadQ .rax {base := some .rsp, disp := 40} 5
  · exact patch_test .rax .rax 3
  · exact patch_jcc .ne (-56) 2
  · exact patch_loadQ .rax {base := some .rsp} 4
  · exact patch_loadQ .rcx {base := some .rsp, disp := 8} 5
  · exact patch_loadD .rdx {base := some .rbx, index := some .rax, scale := .s4} 3
  · exact patch_loadD .rsi {base := some .rbx, index := some .rcx, scale := .s4} 3
  · exact patch_storeD .rdx {base := some .rbx, index := some .rcx, scale := .s4} 3
  · exact patch_storeD .rsi {base := some .rbx, index := some .rax, scale := .s4} 3
  · exact patch_inc .r13 3
  · exact patch_incM {base := some .rsp} 4
  · exact patch_jump (-147) 5
  · exact patch_xor .rax .rax 2
  · exact patch_addI .rsp 56 4
  · exact patch_pop .r15 2
  · exact patch_pop .r14 2
  · exact patch_pop .r13 2
  · exact patch_pop .r12 2
  · exact patch_pop .rbp 1
  · exact patch_pop .rbx 1
  · exact patch_ret 1

private theorem observed_mem (s : Cpu) (m : Mem) (inst : Instr) :
    observe {s with mem := m} inst = observe s inst := by
  cases inst with
  | mk op width => cases op <;> rfl

private theorem fetch_patch {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (away : ¬ Span base image.length a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    rw [related.2, Mem.read_write_ne _ _ _ _ (fun eq => away ⟨i, List.mem_range.mp hi, eq.symm⟩)]
  unfold fetch
  rw [pc, bytes]

theorem step_patch {base : Val} {s after patched : Cpu} {event : Event} {a : Val} {b : BitVec 8}
    (current : Single base s after event) (related : RelatedPatch s patched a b)
    (code : CodeSafe base a) (data : PeerSafe event a) :
    ∃ next, Single base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | body i pc ident live fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans live
    have pc' : patched.rip = base + BitVec.ofNat 64 offsets[i.val]! := (congrArg Cpu.rip related.1).trans pc
    have found := (fetch_patch related code.1).trans fetched
    cases ident
    have same : observe patched instructions[i.val]! = observe s instructions[i.val]! := by
      rw [related.1, observed_mem]
    refine ⟨step instructions[i.val]! patched, ?_, ?_⟩
    · rw [← same]
      exact .body i pc' rfl running' found
    · have keeps := caller_patch i s patched.mem a b live related.2 data
      rw [related.1]
      exact keeps
  | lookup h =>
    obtain ⟨next, executed, relation⟩ := lookup_replay h related
      (fun i bound eq => code.2 ⟨i, bound, eq.symm⟩)
      (fun w p n seen i bound eq => data w p n seen ⟨i, bound, eq.symm⟩)
    exact ⟨next, .lookup executed, relation⟩

end Libp2p.KeepOutbound.X86_64
