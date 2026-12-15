import Proofs.OnConnectedX86_64Memory
namespace Libp2p.OnConnected.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

theorem reserve (e : Boundary r b s q) (hi : inTable q) (hd : dialing q) (ht : tcp q) (hf : fits q) :
    ∃ u, Segment r b s (start b s q) u ∧ Cursor b s u q 0 ∧ u.mem = booked s q := by
  let path : List (Fin 41) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
  obtain ⟨ha,coff,soff,fields,_⟩ := e.fields
  have gh := e.handle
  have gc := e.count
  have testI : (Slot.low32 q.handle < word q.geom.count) ↔ True := by
    simpa only [iff_true,iff_false] using hi
  obtain ⟨he,fl,us⟩ := fields hi
  have gs := e.startField
  have gr := e.header hi
  have testD : (q.header = Slot.high32 q.handle ||| 4294967296) ↔ True := by
    simpa only [iff_true,iff_false] using hd
  have gf := e.flags hi
  have testT : (q.flags &&& 1024#64 = 0#64) ↔ True := by
    simpa only [iff_true,iff_false] using ht
  have gu := e.used hi
  have cap := capacity e.valid
  have f : commit q := ⟨⟨hi,hd,ht⟩,hf⟩
  have st0 := (initial s q).word (p:=(record s.regs.rdi q)) (v:=security q) (fun _ x => ⟨f,.inl x⟩)
  have st1 := (st0).word (p:=(record s.regs.rdi q)+8) (v:=updated q) (fun _ x => ⟨f,.inr (.inl x)⟩)
  have st2 := (st1).word (p:=(record s.regs.rdi q)+152) (v:=word (q.used+28)) (fun _ x => ⟨f,.inr (.inr (.inl x))⟩)
  have st3 := (st2).word (p:=(record s.regs.rdi q)+1624) (v:=word (q.used+28)) (fun _ x => ⟨f,.inr (.inr (.inr (.inl x)))⟩)
  have im0 := loaded e st0
  have gw0 := e.headerW f
  have im1 := loaded e st1
  have gw1 := e.flagsW f
  have im2 := loaded e st2
  have gw2 := e.usedW f
  have im3 := loaded e st3
  have gw3 := e.rawW f
  have below : (q.geom.count % 18446744073709551616 ≤ (Slot.low32 q.handle).toNat) ↔ False := by
    simpa [BitVec.lt_def,word] using (not_congr testI)
  have jump := e.c165
  have fail := e.c159
  simp [read,write,ret,BitVec.add_assoc,word,BitVec.ofNat_add,dest,record,offset,index,updated,security,booked,book] at ha coff soff gh gc testI he fl us gs gr testD gf testT gu cap im0 gw0 im1 gw1 im2 gw2 im3 gw3 jump fail
  simp [show q.header = Slot.high32 q.handle ||| 4294967296 from hd] at im0 im1 im2 im3
  have all : Located b s path ∧ trace s path = start b s q ∧
      (∀ o ∈ start b s q, permits r o) ∧
      Cursor b s (roll s path) q 0 ∧ (roll s path).mem = booked s q := by
    simp [start,finish,path,Cursor,word,BitVec.ofNat_add,dest,record,offset,index,updated,security,booked,book,Preserved,Kept,trace,Located,roll,effect,effectWith,load,store,mark,test,plus,combine,shiftLeft,OnStreamClose.X86_64.shiftRight32,OnStreamClose.X86_64.advanced,ShellSize.X86_64.multiplied,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      e.c139,e.c159,e.c165,OnStreamClose.X86_64.aeFlag,OnStreamClose.X86_64.neFlag,OnStreamClose.X86_64.logic_ne,Slot.X86_64.trunc_double,OnStreamClose.X86_64.twice,logicTest,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,(show Value.trunc .d 0#64 = 0#64 by decide),
      (show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 28#64 = 28#64 by decide),
      hi,hd,ht,hf,ha,coff,soff,gh,gc,testI,he,fl,us,gs,gr,testD,gf,testT,gu,cap,im0,gw0,im1,gw1,im2,gw2,im3,gw3,below,jump,fail]
    exact BitVec.add_comm _ _
  exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.OnConnected.X86_64
