import Proofs.QuicConfigX86_64Memory
namespace Libp2p.QuicConfig.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem check (e : Boundary r b s q) :
    Located b s path ∧ trace s path = events b s ∧
    (∀ o ∈ events b s, permits r o) ∧ Preserved s (roll s path) ∧
    (roll s path).regs.rax = 0#64 ∧ (roll s path).mem = stage s q 24 := by
  have out0 := e.writable 0 (by decide)
  have put0 : write s.mem (s.regs.rsi+word 0) (field q 0) = stage s q 1 := rfl
  have image1 := loaded e (stable s q 1 (by decide))
  have out1 := e.writable 1 (by decide)
  have put1 : write (stage s q 1) (s.regs.rsi+word 8) (field q 1) = stage s q 2 := rfl
  have image2 := loaded e (stable s q 2 (by decide))
  have input2 := stageInput e 2 (by decide) 8 (by decide) (by decide)
  have grant2 := e.readable 8 (by decide) (by decide)
  have out2 := e.writable 2 (by decide)
  have put2 : write (stage s q 2) (s.regs.rsi+word 16) (field q 2) = stage s q 3 := rfl
  have image3 := loaded e (stable s q 3 (by decide))
  have input3 := stageInput e 3 (by decide) 16 (by decide) (by decide)
  have grant3 := e.readable 16 (by decide) (by decide)
  have out3 := e.writable 3 (by decide)
  have put3 : write (stage s q 3) (s.regs.rsi+word 24) (field q 3) = stage s q 4 := rfl
  have image4 := loaded e (stable s q 4 (by decide))
  have input4 := stageInput e 4 (by decide) 24 (by decide) (by decide)
  have grant4 := e.readable 24 (by decide) (by decide)
  have out4 := e.writable 4 (by decide)
  have put4 : write (stage s q 4) (s.regs.rsi+word 32) (field q 4) = stage s q 5 := rfl
  have image5 := loaded e (stable s q 5 (by decide))
  have input5 := stageInput e 5 (by decide) 32 (by decide) (by decide)
  have grant5 := e.readable 32 (by decide) (by decide)
  have out5 := e.writable 5 (by decide)
  have put5 : write (stage s q 5) (s.regs.rsi+word 40) (field q 5) = stage s q 6 := rfl
  have image6 := loaded e (stable s q 6 (by decide))
  have input6 := stageInput e 6 (by decide) 40 (by decide) (by decide)
  have grant6 := e.readable 40 (by decide) (by decide)
  have out6 := e.writable 6 (by decide)
  have put6 : write (stage s q 6) (s.regs.rsi+word 48) (field q 6) = stage s q 7 := rfl
  have image7 := loaded e (stable s q 7 (by decide))
  have input7 := stageInput e 7 (by decide) 88 (by decide) (by decide)
  have grant7 := e.readable 88 (by decide) (by decide)
  have out7 := e.writable 7 (by decide)
  have put7 : write (stage s q 7) (s.regs.rsi+word 56) (field q 7) = stage s q 8 := rfl
  have image8 := loaded e (stable s q 8 (by decide))
  have input8 := stageInput e 8 (by decide) 96 (by decide) (by decide)
  have grant8 := e.readable 96 (by decide) (by decide)
  have out8 := e.writable 8 (by decide)
  have put8 : write (stage s q 8) (s.regs.rsi+word 64) (field q 8) = stage s q 9 := rfl
  have image9 := loaded e (stable s q 9 (by decide))
  have input9 := stageInput e 9 (by decide) 712 (by decide) (by decide)
  have grant9 := e.readable 712 (by decide) (by decide)
  have out9 := e.writable 9 (by decide)
  have put9 : write (stage s q 9) (s.regs.rsi+word 72) (field q 9) = stage s q 10 := rfl
  have image10 := loaded e (stable s q 10 (by decide))
  have input10 := stageInput e 10 (by decide) 720 (by decide) (by decide)
  have grant10 := e.readable 720 (by decide) (by decide)
  have out10 := e.writable 10 (by decide)
  have put10 : write (stage s q 10) (s.regs.rsi+word 80) (field q 10) = stage s q 11 := rfl
  have image11 := loaded e (stable s q 11 (by decide))
  have input11 := stageInput e 11 (by decide) 184 (by decide) (by decide)
  have grant11 := e.readable 184 (by decide) (by decide)
  have out11 := e.writable 11 (by decide)
  have put11 : write (stage s q 11) (s.regs.rsi+word 88) (field q 11) = stage s q 12 := rfl
  have image12 := loaded e (stable s q 12 (by decide))
  have input12 := stageInput e 12 (by decide) 728 (by decide) (by decide)
  have grant12 := e.readable 728 (by decide) (by decide)
  have out12 := e.writable 12 (by decide)
  have put12 : write (stage s q 12) (s.regs.rsi+word 96) (field q 12) = stage s q 13 := rfl
  have image13 := loaded e (stable s q 13 (by decide))
  have input13 := stageInput e 13 (by decide) 736 (by decide) (by decide)
  have grant13 := e.readable 736 (by decide) (by decide)
  have out13 := e.writable 13 (by decide)
  have put13 : write (stage s q 13) (s.regs.rsi+word 104) (field q 13) = stage s q 14 := rfl
  have image14 := loaded e (stable s q 14 (by decide))
  have input14 := stageInput e 14 (by decide) 744 (by decide) (by decide)
  have grant14 := e.readable 744 (by decide) (by decide)
  have out14 := e.writable 14 (by decide)
  have put14 : write (stage s q 14) (s.regs.rsi+word 112) (field q 14) = stage s q 15 := rfl
  have image15 := loaded e (stable s q 15 (by decide))
  have input15 := stageInput e 15 (by decide) 752 (by decide) (by decide)
  have grant15 := e.readable 752 (by decide) (by decide)
  have out15 := e.writable 15 (by decide)
  have put15 : write (stage s q 15) (s.regs.rsi+word 120) (field q 15) = stage s q 16 := rfl
  have image16 := loaded e (stable s q 16 (by decide))
  have input16 := stageInput e 16 (by decide) 768 (by decide) (by decide)
  have grant16 := e.readable 768 (by decide) (by decide)
  have out16 := e.writable 16 (by decide)
  have put16 : write (stage s q 16) (s.regs.rsi+word 128) (field q 16) = stage s q 17 := rfl
  have image17 := loaded e (stable s q 17 (by decide))
  have input17 := stageInput e 17 (by decide) 704 (by decide) (by decide)
  have grant17 := e.readable 704 (by decide) (by decide)
  have out17 := e.writable 17 (by decide)
  have put17 : write (stage s q 17) (s.regs.rsi+word 136) (field q 17) = stage s q 18 := rfl
  have image18 := loaded e (stable s q 18 (by decide))
  have input18 := stageInput e 18 (by decide) 760 (by decide) (by decide)
  have grant18 := e.readable 760 (by decide) (by decide)
  have out18 := e.writable 18 (by decide)
  have put18 : write (stage s q 18) (s.regs.rsi+word 144) (field q 18) = stage s q 19 := rfl
  have image19 := loaded e (stable s q 19 (by decide))
  have out19 := e.writable 19 (by decide)
  have put19 : write (stage s q 19) (s.regs.rsi+word 152) (field q 19) = stage s q 20 := rfl
  have image20 := loaded e (stable s q 20 (by decide))
  have out20 := e.writable 20 (by decide)
  have put20 : write (stage s q 20) (s.regs.rsi+word 160) (field q 20) = stage s q 21 := rfl
  have image21 := loaded e (stable s q 21 (by decide))
  have out21 := e.writable 21 (by decide)
  have put21 : write (stage s q 21) (s.regs.rsi+word 168) (field q 21) = stage s q 22 := rfl
  have image22 := loaded e (stable s q 22 (by decide))
  have out22 := e.writable 22 (by decide)
  have put22 : write (stage s q 22) (s.regs.rsi+word 176) (field q 22) = stage s q 23 := rfl
  have image23 := loaded e (stable s q 23 (by decide))
  have out23 := e.writable 23 (by decide)
  have put23 : write (stage s q 23) (s.regs.rsi+word 184) (field q 23) = stage s q 24 := rfl
  have image24 := loaded e (stable s q 24 (by decide))
  have retEq := retRead e
  have can := e.canonicalRet
  simp [field,word,ret,read,write] at out0 put0 image1 out1 put1 image2 input2 grant2 out2 put2 image3 input3 grant3 out3 put3 image4 input4 grant4 out4 put4 image5 input5 grant5 out5 put5 image6 input6 grant6 out6 put6 image7 input7 grant7 out7 put7 image8 input8 grant8 out8 put8 image9 input9 grant9 out9 put9 image10 input10 grant10 out10 put10 image11 input11 grant11 out11 put11 image12 input12 grant12 out12 put12 image13 input13 grant13 out13 put13 image14 input14 grant14 out14 put14 image15 input15 grant15 out15 put15 image16 input16 grant16 out16 put16 image17 input17 grant17 out17 put17 image18 input18 grant18 out18 put18 image19 out19 put19 image20 out20 put20 image21 out21 put21 image22 out22 put22 image23 out23 put23 image24 retEq can
  simp [path,events,Preserved,Kept,trace,Located,roll,effect,load,store,clearBit,permits,
      observationAt,instructions,sites,offsets,BehaviourPenalty.X86_64.shiftHalf,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      ShellSize.X86_64.trunc_quad,(show Value.trunc .d 0#64 = 0#64 by decide),
      out0,put0,image1,out1,put1,image2,input2,grant2,out2,put2,
      image3,input3,grant3,out3,put3,image4,input4,grant4,out4,put4,
      image5,input5,grant5,out5,put5,image6,input6,grant6,out6,put6,
      image7,input7,grant7,out7,put7,image8,input8,grant8,out8,put8,
      image9,input9,grant9,out9,put9,image10,input10,grant10,out10,put10,
      image11,input11,grant11,out11,put11,image12,input12,grant12,out12,put12,
      image13,input13,grant13,out13,put13,image14,input14,grant14,out14,put14,
      image15,input15,grant15,out15,put15,image16,input16,grant16,out16,put16,
      image17,input17,grant17,out17,put17,image18,input18,grant18,out18,put18,
      image19,out19,put19,image20,out20,put20,image21,out21,put21,image22,
      out22,put22,image23,out23,put23,image24,retEq,can]

end Libp2p.QuicConfig.X86_64
