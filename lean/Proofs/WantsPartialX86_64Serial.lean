import Proofs.WantsPartialX86_64Return

namespace Libp2p.WantsPartial.X86_64

open X86

structure Outcome (rights : Rights) (base : Addr) (s t : Cpu) : Prop where
  run : Run rights base s t
  pc : t.rip = callerReturn s
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp + 8
  memory : t.mem = finalMemory base s
  result : t.regs.rax = status

theorem serial {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) :
    ∃ t, Outcome rights base s t := by
  obtain ⟨f, pre, flags⟩ := startsFlags e
  obtain ⟨r, first, rip, live, stack, memory, _⟩ := returnsFlags e flags
  obtain ⟨q, bridge, topic⟩ := bridge_run e ⟨rip, live, stack, memory⟩
  obtain ⟨v, second, topicRip, topicLive, topicStack, topicMem, _, _⟩ := returnsTopic e topic
  obtain ⟨t, post, stop, running, rsp, final, status⟩ := suffix_run e topicRip topicLive topicStack topicMem
  exact ⟨t, (((pre.append first).append bridge).append second).append post,
    stop, running, rsp, final, status⟩

end Libp2p.WantsPartial.X86_64
