import Proofs.GossipOutReadyX86_64Test
import Proofs.GossipOutReadyX86_64Middle
namespace Libp2p.GossipOutReady.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}

theorem extendPeer (e : Boundary r b s q) (h : AtPC s t (if advertise q = 0 then b+59 else b+49) (marked s q))
    (key : t.regs.rdi = s.regs.rdi) :
    ∃ y, Begin r b s q t y ∧ AtPC s y (b+59) (started b s q) ∧ Saved s q (started b s q) := by
  have st := savedMark e
  by_cases skip : advertise q = 0
  · rw [if_pos skip] at h
    simp only [Begin,started,if_pos skip]
    exact ⟨t,rfl,h,st⟩
  rw [if_neg skip] at h
  obtain ⟨v,call,ip,live,regs,stk,mem,state,input⟩ := offer e h st key
  have entry := e.extension skip v ip live stk state input mem
  obtain ⟨y,run,⟨saved,pc,sp,ok⟩,_,out,delta⟩ := GSSendExt.X86_64.verified entry
  have output : y.mem = started b s q := by
    simp only [started,if_neg skip,out]
    exact extSent (s:={nested s with mem := saveExt b s (marked s q)}) _ q.ext state input mem stk
  unfold GSSendExt.X86_64.Footprint at delta
  rw [extFootprint (s:=nested s) q.ext state input stk,mem,output] at delta
  rw [GSSendExt.X86_64.ret,mem,stk,saveExt,write,readStored] at pc
  rw [stk] at sp
  have post : AtPC s y (b+59) (started b s q) := ⟨pc,ok,extCompose regs saved,sp,output⟩
  have ev := GSSendExt.X86_64.traceEq (s:=v) (t:=nested s) (b+44000) q.ext state input stk
  obtain ⟨d,_,_⟩ := savedExt st b
  have keep (i : Nat) (hi : i+8 ≤ 48) :
      peek (started b s q) (frame s+word i) = peek (saveExt b s (marked s q)) (frame s+word i) :=
    kept delta (fun _ hy w => e.reserved _ (asRegion.mp (subrange i hi hy)) (.inr (.inl ⟨skip,w⟩)))
  have closed : Saved s q (started b s q) :=
    ⟨thenWrite d.stable (widen delta (fun _ w => .inr (.inr (.inl ⟨skip,w⟩)))),
      (keep 8 (by decide)).trans d.state,(keep 16 (by decide)).trans d.request⟩
  refine ⟨y,?_,post,closed⟩
  rw [Begin,if_neg skip]
  exact ⟨v,call,run,ev⟩

end Libp2p.GossipOutReady.X86_64
