import Proofs.KeepOutboundX86_64Contract

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {c : Context} {s t u : Cpu} {m n : Mem} {a b : Val} {ps : List Peer} {q : Cursor} {i j k : Nat}
open VarintLength.X86_64 (writeN_outside may_readN)
open MplexHeader.X86_64.Memory (Agree)
open ListOutbound.X86_64 (indexWord listCell peerNumber tableStart tableCount stateBytes tableField flagsAddress resultWord ReturnWord)

def invokeTrace (c : Context) (call : Fin 3) (ps : List Peer) (i : Nat) :=
  setupTrace c call ++ [slotOp c (callOff call) true 0] ++ leafTrace c ps i ++
    [slotOp c (resumeOff call) false 6]

theorem invokeSafe (e : Entry c s) (call : Fin 3) (perm : ps.Perm c.input.peers)
    {bit : Bool} (known : Classified c.input.outbound ps i bit) :
    Safe c (invokeTrace c call ps i) := by
  intro ev he
  simp only [invokeTrace,List.mem_append,List.mem_singleton] at he
  rcases he with ((setup|rfl)|leaf)|rfl
  · exact setupSafe c call ev setup
  · intro a ha; obtain rfl := List.mem_singleton.mp ha;exact .stack (by decide)
  · exact leafSafe e perm known ev leaf
  · intro a ha; obtain rfl := List.mem_singleton.mp ha;exact .stack (by decide)

theorem reload (base : Val) (call : Fin 3) (r : Regs) (m : Mem) :
    Block base (base+resumeOff call) r m [(base+resumeOff call,[(false,r.rsp+40,8)])]
      (base+(resumeOff call+5)) {r with rax := m.readSize .q (r.rsp+40)} m := by
  have cases : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 := by decide
  rcases cases call with rfl|rfl|rfl
  · exact site26 _ _ _
  · exact site43 _ _ _
  · exact site57 _ _ _

theorem invoke (e : Entry c s) (h : Body c s q t) (call : Fin 3)
    (pc : t.rip = c.base + setupOff call) (ix : t.regs.rsi.toNat = i)
    {bit : Bool} (known : Classified c.input.outbound q.peers i bit) :
    ∃ u, Steps c (invokeTrace c call q.peers i) t u ∧ Body c s q u ∧
      u.rip = c.base + (resumeOff call+5) ∧ u.regs.rax = ListOutbound.outcome bit := by
  have ind : t.regs.rsp + 32 = c.slot 5 := by rw [h.sp];exact slotPlus c 1 4
  have nod : t.regs.rsp + 24 = c.slot 4 := by rw [h.sp];exact slotPlus c 1 3
  have out : t.regs.rsp + 40 = c.slot 6 := by rw [h.sp];exact slotPlus c 1 5
  let m := t.mem.writeSize .q (c.slot 5) t.regs.rsi
  have w : Working c s q m := h.work.temp e 5 (by decide) _
  have loaded : ImageLoaded c.base (t.mem.writeSize .q (t.regs.rsp+32) t.regs.rsi) := by
    rw [ind];exact w.outside.loaded e
  obtain ⟨v,rv,⟨pv,lv,gv,mv⟩,kv⟩ :=
    runBlock (c:=c) (setupBlock _ call _ _ loaded) pc h.running (h.loaded e)
  rw [ind,nod] at rv
  rw [ind] at gv mv
  change v.mem = m at mv
  have sp : v.regs.rsp = c.slot 1 := by rw [gv];exact h.sp
  have target : canonical (outboundBase c.base) = true :=
    e.canonicalCode _ (.inr ⟨0,by decide,by simp⟩)
  obtain ⟨a,ra,pa,ga,ma,la,am,df,oracle⟩ :=
    linked_lookup_branch call (show ImageLoaded c.base v.mem by rw [mv];exact w.outside.loaded e) lv pv target
  have stack : v.regs.rsp - 8 = c.slot 0 := by rw [sp];exact slot_prev c 0
  rw [stack,pv] at ra
  rw [stack] at ga
  rw [stack,mv,pv,BitVec.add_assoc] at ma
  have wa : Working c s q a.mem := by
    rw [ma];exact w.temp e 0 (by decide) _
  have spa : a.regs.rsp = c.slot 0 := by rw [ga]
  have arr : a.regs.rdi = c.array := by rw [ga,gv];exact h.array
  have idx : a.regs.rsi = c.slot 5 := by rw [ga,gv];exact ind
  have node : a.regs.rdx = c.node := by rw [ga,gv];change m.readSize .q (t.regs.rsp+24) = _;rw [nod,w.node]
  have dst : a.regs.rcx = c.slot 6 := by rw [ga,gv];exact out
  have lr : ReturnWord a = c.base + resumeOff call := by
    rw [ReturnWord,spa,ma,readSize_writeSize_q];rfl
  have stored : (a.mem.readSize .q (c.slot 5)).toNat = i := by
    rw [ma,unchanged _ _ (by decide) (by decide) (by decide)]
    unfold m;rw [readSize_writeSize_q,ix]
  obtain ⟨entry,value,trace⟩ := contract e call wa.toData la pa arr idx node dst spa lr stored known
  obtain ⟨b,rb,pb,sb,_,mb,lb,regs,bam,bits,bdf⟩ := linked_lookup_return entry
  rw [trace] at rb
  rw [lr] at pb
  rw [spa,slot_next] at sb
  rw [ListOutbound.X86_64.resultMemory,dst,value] at mb
  have wb : Working c s q b.mem := by rw [mb];exact wa.temp e 6 (by decide) _
  obtain ⟨u,ru,⟨pu,lu,gu,mu⟩,ku⟩ := runBlock (c:=c) (reload _ call _ _) pb lb (wb.outside.loaded e)
  have result : b.regs.rsp + 40 = c.slot 6 := by rw [sb];exact slotPlus c 1 5
  rw [result] at ru gu
  have kept : Kept t u := kv.trans ((Kept.mk am df oracle).trans ((Kept.mk bam bdf bits).trans ku))
  have stays (r : GPR) (a0 : r ≠ .rax) (a1 : r ≠ .rsi) (a2 : r ≠ .rsp) :=
    regs r a0 a1 a2
  refine ⟨u,⟨((rv.append ra).append rb).append ru,invokeSafe e call h.data.perm known,kept⟩,
    h.restore (mu.symm ▸ wb) lu kept ?_ ?_ ?_ ?_ ?_,pu,?_⟩
  · rw [gu];exact sb
  · have eq := stays .rbx (by decide) (by decide) (by decide)
    rw [ga,gv] at eq
    rw [gu];exact eq
  · have eq := stays .rbp (by decide) (by decide) (by decide)
    rw [ga,gv] at eq
    rw [gu];exact eq
  · have eq := stays .r12 (by decide) (by decide) (by decide)
    rw [ga,gv] at eq
    rw [gu];exact eq
  · have eq := stays .r13 (by decide) (by decide) (by decide)
    rw [ga,gv] at eq
    rw [gu];exact eq
  · rw [gu];change b.mem.readSize .q (c.slot 6) = _;rw [mb,readSize_writeSize_q]

end Libp2p.KeepOutbound.X86_64
