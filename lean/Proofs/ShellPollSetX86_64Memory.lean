import Requirements.ShellPollSetX86_64
import Proofs.VarintLengthX86_64
import Proofs.ShellPollSetReference

namespace Libp2p.ShellPollSet.X86_64
open X86

theorem record_contains {layout : Layout} {record a : Val} :
    InBytes a record (socketWidth layout) ∨ InBytes a (eventsAddress layout record) 2 ∨
      InBytes a (reventsAddress layout record) 2 → InBytes a record layout.stride := by
  rintro (⟨i, eq⟩ | ⟨i, eq⟩ | ⟨i, eq⟩)
  · exact ⟨⟨i.val, by cases layout <;> exact Nat.lt_trans i.isLt (by decide)⟩, eq⟩
  · refine ⟨⟨socketWidth layout + i.val, ?_⟩, ?_⟩
    · have := i.isLt
      cases layout <;> simp only [socketWidth, ShellPollEvents.Layout.stride,
        ShellPollEvents.Layout.shift] <;> omega
    · simpa [eventsAddress, BitVec.ofNat_add, BitVec.add_assoc] using eq
  · refine ⟨⟨layout.reventsOffset + i.val, ?_⟩, ?_⟩
    · have := i.isLt
      cases layout <;> simp only [ShellPollEvents.Layout.reventsOffset,
        ShellPollEvents.Layout.stride, ShellPollEvents.Layout.shift] <;> omega
    · simpa [reventsAddress, BitVec.ofNat_add, BitVec.add_assoc] using eq

theorem outside_store (m : Mem) (size : Size) (p a v : Val) (outside : ¬ InBytes a p size.bytes) :
    (m.writeSize size p v).read a = m.read a :=
  VarintLength.X86_64.writeN_outside _ _ _ _ _ (fun i hi eq => outside ⟨⟨i, hi⟩, eq⟩)

theorem outside_socketMemory (layout : Layout) (s : Cpu) (a : Val)
    (outside : ¬ InBytes a (record layout s) layout.stride) :
    (socketMemory layout s).read a = s.mem.read a := by
  apply outside_store
  intro hit
  apply outside
  apply record_contains
  left
  exact (show (socketSize layout).bytes = socketWidth layout by cases layout <;> rfl) ▸ hit

theorem outside_eventMemory (layout : Layout) (s : Cpu) (a : Val)
    (outside : ¬ InBytes a (record layout s) layout.stride) :
    (eventMemory layout s).read a = s.mem.read a :=
  (outside_store _ .w _ _ _ (fun hit => outside (record_contains (Or.inr (Or.inl hit))))).trans
    (outside_socketMemory _ _ _ outside)

theorem outside_referenceMemory (layout : Layout) (s : Cpu) (a : Val)
    (outside : ¬ InBytes a (record layout s) layout.stride) :
    (referenceMemory layout s).read a = s.mem.read a :=
  (outside_store _ .w _ _ _ (fun hit => outside (record_contains (Or.inr (Or.inr hit))))).trans
    (outside_eventMemory _ _ _ outside)

theorem agrees_loaded {layout : Layout} {base : Val} {m n : Mem}
    (loaded : ImageLoaded layout base m)
    (agree : ∀ a, InBytes a base (image layout).length → n.read a = m.read a) :
    ImageLoaded layout base n := by
  unfold ImageLoaded memoryImage
  apply Eq.trans _ loaded
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (agree _ ⟨⟨i, by simpa using hi⟩, rfl⟩)

theorem apart_code {layout : Layout} {base : Val} {s : Cpu}
    (entry : Entry layout base s) (a : Val) (code : InBytes a base (image layout).length) :
    ¬ InBytes a (record layout s) layout.stride := by
  rintro ⟨i, rfl⟩
  exact (entry.arrayBorrow.owned i).2.1 code

theorem stable_events {layout : Layout} {base : Val} {s : Cpu} (entry : Entry layout base s) :
    (socketMemory layout s).readSize .w s.regs.rsi = s.mem.readSize .w s.regs.rsi := by
  apply Mem.readN_congr _ _ _ 2
  intro j hj
  apply outside_socketMemory
  rintro ⟨i, eq⟩
  exact (entry.arrayBorrow.owned i).2.2.2.1 ⟨⟨j, by omega⟩, eq.symm⟩

theorem stable_return {layout : Layout} {base : Val} {s : Cpu} (entry : Entry layout base s) :
    (referenceMemory layout s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  apply outside_referenceMemory
  rintro ⟨i, eq⟩
  exact (entry.arrayBorrow.owned i).2.2.2.2.2 ⟨⟨j, hj⟩, eq.symm⟩

end Libp2p.ShellPollSet.X86_64
