import Proofs.StreamX86_64Equal
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64Ranges
namespace Libp2p.QOpened.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

local instance : Stream.X86_64.Placement := streamPlacement

def early (s : Cpu) (x : Word) := scratch s x ∨ nested s x
def lookupWrites (s : Cpu) (x : Word) :=
  Region (frame s+64) 8 x ∨ Region (link s) 8 x ∨ nested s x

theorem earlyRead (e : Boundary r b s q) (st : Stable (early s) s.mem m)
    (i : Nat) (hi : i+8 ≤ q.extent) :
    read m (ptr s+word i) = read s.mem (ptr s+word i) := by
  apply st.read
  intro x hx
  have h := sub i hi hx
  rintro (g|g)
  · exact e.stackApart _ g h
  · exact (e.privateStack _ g).2 h

theorem earlySaved (s : Cpu) (q : Request) : Stable (early s) s.mem (saved s q) :=
  wrote (weaken (savedAll s) (Q:=early s) (fun _ h => .inl (.inl h)))
    (p:=frame s+56) (v:=q.wire) (fun _ h => .inl (.inl (sub 56 (by decide) h)))

theorem starting (s : Cpu) (q : Request) : Stable (early s) s.mem (lookupMem s q) :=
  wrote (earlySaved s q) (p:=frame s+72) (v:=q.tag) (fun _ h => .inl (.inl (sub 72 (by decide) h)))

theorem firstImage (b : Word) (s : Cpu) (q : Request) : Stable (early s) s.mem (write (lookupMem s q) (link s) (b+73)) :=
  wrote (starting s q) (p:=link s) (v:=b+73) (fun _ h => .inl (.inr h))

theorem firstSafe (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (spilled s) (write (lookupMem s q) (link s) (b+73)) :=
  linkRest (packet (savedSafe s q) q.tag 16 (by decide)) (b+73)

theorem readLink (_e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ 152) (v : Word) :
    read (write m (link s) v) (frame s+word i) = read m (frame s+word i) := by
  have change : Stable (Region (link s) 8) m (write m (link s) v) :=
    wrote (self _ _) (fun _ h => h)
  apply change.read
  rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
  unfold link word at eq; bv_omega

theorem lookupResult (e : Boundary r b s q) :
    Stream.X86_64.result (invoke s (b+73) (ptr s) (frame s+72) (frame s+64) (lookupMem s q)) q.streams = localSlot q := by
  have k : read (write (lookupMem s q) (link s) (b+73)) (frame s+72) = q.tag :=
    (readLink (m:=lookupMem s q) e 72 (by decide) (b+73)).trans (stored _ _ _)
  change word (Stream.lookup q.streams (fun x => read (write (lookupMem s q) (link s) (b+73)) (ptr s+word x))
    (read (write (lookupMem s q) (link s) (b+73)) (frame s+72))) = localSlot q
  rw [k]
  apply localSlotRead
  intro j hj
  apply Eq.trans _ (e.fields.headers _ hj)
  apply earlyRead e (firstImage b s q)
  have g := e.valid.streams.inState
  unfold Stream.stride at g
  omega


theorem lookupRead (e : Boundary r b s q) :
    read (looked b s q) (frame s+64) = localSlot q :=
  by
  rw [← lookupResult e]
  exact stored (Stream.X86_64.spent (b-81584) (invoke s (b+73) (ptr s) (frame s+72) (frame s+64) (lookupMem s q))) _ _

theorem lookupStable (b : Word) (s : Cpu) (q : Request) :
    Stable (lookupWrites s) (lookupMem s q) (looked b s q) := by
  let u := invoke s (b+73) (ptr s) (frame s+72) (frame s+64) (lookupMem s q)
  have init : Stable (lookupWrites s) (lookupMem s q) u.mem :=
    wrote (self _ _) (p:=link s) (v:=b+73) (fun _ h => .inr (.inl h))
  intro x hx
  apply Eq.trans _ (init x hx)
  apply Stream.X86_64.outside (s:=u) (g:=q.streams) (base:=b-81584) (a:=x)
  · rintro ⟨k,hk,eq⟩
    apply hx
    right; right
    refine ⟨1216+k,by omega,?_⟩
    change x = link s - 64#64 + word k at eq
    unfold word at eq
    bv_omega
  · exact fun h => hx (.inl h)

end Libp2p.QOpened.X86_64
