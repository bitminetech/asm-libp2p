import Proofs.MplexFrameX86_64Resolve
import Proofs.MplexFrameX86_64New
import Proofs.MplexFrameX86_64Find
import Proofs.MplexFrameX86_64Restore
import Proofs.MplexFrameX86_64Branch1

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem searchRoute (e : Boundary rights c s) (env : Environment rights c s) (ok : malformed c.a.q = false)
    (h : At c s t (c.base+99)) (args : Accepted c t)
    (old : Untouched c.a (view s.mem) (view t.mem)) (off : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Runs rights c t (searchPath c) u ∧ At c s u (c.base+967) ∧
      (result c s).2 (project c.a (view u.mem)) := by
  obtain ⟨a,ra,ha,site,prev,data⟩ := setup e ok h args old off
  obtain ⟨b,rb,hb,mb⟩ := invokeFind e (env.search ok) ha site prev data
  have same : Untouched c.a (view a.mem) (view b.mem) := by
    rw [mb]
    exact placeData e _ (⟨88,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+88)) _
  have found : (view b.mem).read64 (c.frame+88) = lookup c.a.q := by rw [mb,savedHere]
  have fields : QueryData c.a c.frame (view b.mem) := by
    refine ⟨data.toReadOnly.keep same,?_,?_,?_,?_⟩
    · erw [mb,savedWord e _ (c.frame+88) (c.frame+48) _ ⟨88,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),data.saved]
    · erw [mb,savedWord e _ (c.frame+88) (c.frame+64) _ ⟨88,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),data.head]
    · erw [mb,savedWord e _ (c.frame+88) (c.frame+72) _ ⟨88,by decide,by decide,by decide,rfl⟩ ⟨72,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),data.id]
    · erw [mb,savedWord e _ (c.frame+88) (c.frame+80) _ ⟨88,by decide,by decide,by decide,rfl⟩ ⟨80,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),data.side]
  have state := carry prev same
  obtain ⟨d,rd,hd,md,d4,d5⟩ := getMatch e hb fields.header found
  change d.regs.r9 = flag c.a.q at d5
  by_cases fresh : flag c.a.q = 0
  · obtain ⟨g,rg,hg,mg,g4⟩ := existingNo e hd d5 fresh
    rw [md] at mg
    rw [← mg] at fields state
    obtain ⟨u,ru,hu,post⟩ := newRoute e env ok fresh hg (g4.trans d4) state fields
    rw [searchPath,if_pos fresh]
    refine ⟨u,Runs.join ?_ ru,hu,post⟩
    exact ⟨_,.next ⟨rfl,ra⟩ (.next ⟨rfl,rb⟩ (.next ⟨rfl,rd.append rg⟩ (.done _)))⟩
  · obtain ⟨g,rg,hg,mg,g4⟩ := existingYes e hd d5 fresh
    rw [md] at mg
    rw [← mg] at fields state found
    obtain ⟨u,ru,hu,post⟩ := existingRoute e env ok fresh hg (g4.trans d4)
      state fields.toReadOnly fields.saved found
    rw [searchPath,if_neg fresh]
    refine ⟨u,Runs.join ?_ ru,hu,post⟩
    exact ⟨_,.next ⟨rfl,ra⟩ (.next ⟨rfl,rb⟩ (.next ⟨rfl,rd.append rg⟩ (.done _)))⟩

theorem verified (entry : Entry rights c s) :
    ∃ tr u, Execution rights c s tr u ∧ Good c s u := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,ra,old,off,whereAt⟩ := validate e
  have body : ∃ t, Runs rights c a (if malformed c.a.q then failurePath c else searchPath c) t ∧
      At c s t (c.base+967) ∧ (result c s).2 (project c.a (view t.mem)) := by
    cases ok : malformed c.a.q with
    | false =>
      simp only [ok,Bool.false_eq_true,if_false] at whereAt ⊢
      exact searchRoute e env ok whereAt.1 whereAt.2 old off
    | true =>
      simp only [ok,if_true] at whereAt ⊢
      obtain ⟨u,ru,hu,post⟩ := failRoute e (env.malformedInput ok) whereAt
        (funext fun x => (old _ x.property).symm)
        ((protectData e old .selected).trans (initialData e).selected)
      simp only [result,reference,if_pos ok]
      exact ⟨u,ru,hu,post⟩
  obtain ⟨t,rt,ht,post⟩ := body
  obtain ⟨u,ru,abi,status,frame,mu⟩ := finish e ht
  have run : Runs rights c s (route c) u := Runs.join (Runs.join (Runs.code ra) rt) (Runs.code ru)
  obtain ⟨tr,path⟩ := run
  rw [← mu] at post
  exact ⟨tr,u,path,⟨status,post⟩,abi,frame⟩

end Libp2p.MplexFrame.X86_64
