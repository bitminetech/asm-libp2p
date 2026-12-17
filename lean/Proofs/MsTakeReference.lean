import Requirements.MsTake
import Proofs.VarintGetLoop

namespace Libp2p.MsTake
open VarintGet (scan padGroup addGroup)
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {q : Request} {n j : Nat}

theorem Step.fits {a b l} (st : Step q n a l j b) (h : Fits q n) : Fits q j := by
  cases st <;> try exact h
  unfold Fits size at *
  omega

theorem Path.append {a b d xs ys k} (p : Path q n a xs j b) (s : Path q j b ys k d) :
    Path q n a (xs ++ ys) k d := by
  induction p with
  | stop => exact s
  | next h _ ih => exact .next h (ih s)

theorem prefixSize (h : Fits q n) : (prefixBytes q n).length = size q n := by
  simp [size,prefixBytes,Nat.min_eq_left h.1]

theorem prefixStep {b xs} (tail : q.incoming.drop n = b::xs) :
    prefixBytes q (n+1) = prefixBytes q n ++ [b] := by
  unfold prefixBytes
  rw [List.take_add,tail]
  simp

private theorem limit {xs : List UInt8} {length width slots : Nat} (h : scan slots xs = .complete length width) :
    length < 128^slots ∧ width ≤ xs.length := by
  induction slots generalizing xs length width with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons b tail =>
      simp only [scan] at h
      split at h
      · cases h; simp
      split at h <;> contradiction
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons b tail =>
      simp only [scan] at h
      rw [Nat.pow_succ]
      split at h
      · cases h
        have : 0 < 128^k := Nat.pow_pos (by decide)
        simp only [List.length_cons]
        omega
      rename_i high
      cases e : scan k tail <;> rw [e] at h
      · cases h
        have := ih e
        simp only [List.length_cons]
        omega
      all_goals contradiction

def afterScan (i : Nat) (a : Word) : VarintGet.Result → Stage
  | .complete len width => .check (i+width) (a + (word len <<< (7*i)))
  | .truncated => .outer
  | .malformed => .report none .invalid

theorem carry (i : Nat) (a : Word) (b : UInt8) (r : VarintGet.Result) :
    afterScan (i+1) (addGroup b i a) r = afterScan i a (padGroup b r) := by
  cases r with
  | complete v w =>
    have h := congrArg Prod.fst (VarintGet.pad_scaled b i w v a)
    change addGroup b i a + (word v <<< (7*(i+1))) =
        a + (word (b.toNat % 128 + 128*v) <<< (7*i)) at h
    simp only [afterScan,padGroup,h,show i+1+w = i+(w+1) by omega]
  | _ => rfl

theorem lastMask (b : UInt8) : (b.toBitVec &&& 254 = 128) ↔ b = 128 ∨ b = 129 := by
  have classify (value : BitVec 8) : value &&& 254 = 128 ↔ value = 128 ∨ value = 129 := by
    decide +revert +kernel
  rw [classify, ← UInt8.toBitVec_inj (b := 128), ← UInt8.toBitVec_inj (b := 129)]; rfl

theorem scanPath (h : Fits q n) (i slots : Nat) (width : i+slots = 9)
    (a : Word) (xs : List UInt8) (tail : (prefixBytes q n).drop i = xs) (bound : i ≤ size q n) :
    ∃ labels, Path q n (.scan i a) labels n (afterScan i a (scan slots xs)) ∧
      labels.length ≤ slots+1 := by
  induction slots generalizing i a xs with
  | zero =>
    have eq : i = 9 := by omega
    subst i
    cases xs with
    | nil =>
      have len := congrArg List.length tail
      rw [List.length_drop,prefixSize h,List.length_nil] at len
      exact ⟨_,.next (.short (by decide) (by omega)) .stop, by simp⟩
    | cons b rest =>
      have len := congrArg List.length tail
      rw [List.length_drop,prefixSize h,List.length_cons] at len
      have inside : 9 < size q n := by omega
      have byte : byteAt (prefixBytes q n) 9 = b.toBitVec := by
        unfold byteAt
        rw [← List.head?_drop,tail]; rfl
      rw [scan]
      by_cases zero : b = 0
      · rw [if_pos zero,afterScan]
        simp only [word,BitVec.zero_shiftLeft,BitVec.add_zero]
        exact ⟨_,.next (.tenth inside (by rw [byte,zero];rfl)) .stop,by simp⟩
      rw [if_neg zero]
      by_cases last : b = 128 ∨ b = 129
      · have high : byteAt (prefixBytes q n) 9 = 128 ∨ byteAt (prefixBytes q n) 9 = 129 := by
          rw [byte]; rcases last with rfl|rfl
          · exact .inl rfl
          · exact .inr rfl
        cases rest with
        | nil =>
          rw [if_pos ⟨last,rfl⟩]
          simp only [List.length_nil] at len
          exact ⟨_,.next (.incomplete (by omega) high) .stop,by simp⟩
        | cons x xs =>
          rw [if_neg (by simp)]
          simp only [List.length_cons] at len
          exact ⟨_,.next (.overflow (by omega) high) .stop,by simp⟩
      rw [if_neg (fun h => last h.1)]
      exact ⟨_,.next (.badTenth inside (by rw [byte]; exact fun z => zero (UInt8.toBitVec_inj.mp z))
        (by rw [byte];exact mt (lastMask b).mp last)) .stop,by simp⟩
  | succ k ih =>
    have len := congrArg List.length tail
    rw [List.length_drop,prefixSize h] at len
    cases xs with
    | nil =>
      simp only [List.length_nil] at len
      exact ⟨_,.next (.short (by omega) (by omega)) .stop,by simp⟩
    | cons b rest =>
      simp only [List.length_cons] at len
      have inside : i < size q n := by omega
      have byte : byteAt (prefixBytes q n) i = b.toBitVec := by
        unfold byteAt
        rw [← List.head?_drop,tail]; rfl
      rw [scan]
      by_cases low : b.toNat < 128
      · rw [if_pos low,afterScan]
        have val : addGroup b i a = a + (word b.toNat <<< (7*i)) := by
          rw [addGroup,VarintGet.lowGroup_eq,Nat.mod_eq_of_lt low]
        rw [← val]
        exact ⟨_,.next (.terminal (by omega) inside byte low) .stop,by simp⟩
      rw [if_neg low,← carry]
      have restEq : (prefixBytes q n).drop (i+1) = rest := by
        rw [← List.drop_drop,tail]; rfl
      obtain ⟨labels,run,lim⟩ := ih (i+1) (by omega) (addGroup b i a) rest restEq inside
      exact ⟨_,.next (.advance (by omega) inside byte low) run,by simp;omega⟩

def Reaches (q : Request) (n : Nat) (r : Response) (fuel : Nat) :=
  ∃ xs, Path q n .outer xs r.taken (.report r.width r.outcome) ∧
    xs.length ≤ fuel ∧ Fits q r.taken ∧ r.held = prefixBytes q r.taken

private theorem join {xs r fuel} (p : Path q n .outer xs j .outer)
    (cost : xs.length ≤ 12) (tail : Reaches q j r fuel) :
    Reaches q n r (fuel+12) := by
  obtain ⟨ys,run',bound,fit,end'⟩ := tail
  exact ⟨_, p.append run',by rw [List.length_append];omega,fit,end'⟩

private theorem wordLt {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) :
    word a < word b ↔ a < b := by
  simp [BitVec.lt_def,word,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

private theorem wordSub {a b : Nat} (h : b ≤ a) :
    word a - word b = word (a-b) := by
  rw [eq_comm, BitVec.eq_sub_iff_add_eq, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

private theorem readPath (v : Valid q) (h : Fits q n) (r : List UInt8)
    (tail : q.incoming.drop n = r) :
    Reaches q n (take q.capacity (prefixBytes q n) n r) (12*r.length+1) := by
  induction r generalizing n with
  | nil =>
    have e := congrArg List.length tail
    rw [List.length_drop,List.length_nil] at e
    rw [take]
    exact ⟨_,.next (.empty (by omega)) .stop, by simp,h,rfl⟩
  | cons b rest ih =>
    have e := congrArg List.length tail
    rw [List.length_drop,List.length_cons] at e
    have more : n < q.incoming.length := by omega
    rw [take,prefixSize h,List.length_cons,show 12*(rest.length+1)+1 = 12*rest.length+1+12 by omega]
    by_cases room : size q n < q.capacity
    · rw [if_pos room]
      have fit := (Step.push more room).fits h
      have pos : 0 < size q (n+1) := by unfold size;omega
      have rem : q.incoming.drop (n+1) = rest := by rw [← List.drop_drop,tail];rfl
      have rec' := ih fit rem
      have nxt := prefixStep tail
      dsimp only
      rw [← nxt,← VarintGet.scan_eq_reference]
      obtain ⟨xs,p,cost⟩ := scanPath fit 0 9 rfl 0 _ List.drop_zero (by omega)
      cases dec : scan 9 (prefixBytes q (n+1)) with
      | truncated =>
        rw [dec] at p
        exact join (.next (.push more room) p) (by simp;omega) rec'
      | malformed =>
        rw [dec] at p
        exact ⟨_,.next (.push more room) p,by simp;omega,fit,rfl⟩
      | complete len w =>
        rw [dec] at p
        have chk : Path q n .outer (⟨.push,n,0⟩ :: xs) (n+1) (.check w (word len)) :=
          .next (.push more room) (by simpa [afterScan] using p)
        obtain ⟨small,within⟩ := limit dec
        rw [prefixSize fit] at within
        have cap := v.capacity
        have valid := fit.2
        have lenSmall : len < 2^64 := by omega
        have cmp : word q.capacity - word w < word len ↔ q.capacity < len+w := by
          rw [wordSub (by omega), wordLt (by omega) lenSmall]; omega
        dsimp only
        by_cases zero : len = 0
        · subst len
          rw [if_pos (.inl rfl)]
          exact ⟨_,chk.append (.next .zero .stop),by simp;omega,fit,rfl⟩
        have nz : word len ≠ 0 := by
          intro eq
          have t := congrArg BitVec.toNat eq
          simp [word,Nat.mod_eq_of_lt lenSmall] at t
          exact zero t
        by_cases long : q.capacity < len+w
        · rw [if_pos (.inr long)]
          exact ⟨_,chk.append (.next (.tooLong nz (cmp.mpr long)) .stop),by simp;omega,fit,rfl⟩
        rw [if_neg (not_or.mpr ⟨zero,long⟩),prefixSize fit]
        have enough := mt cmp.mp long
        have cmp' : word (size q (n+1)) < word len + word w ↔ size q (n+1) < len+w := by
          rw [← BitVec.ofNat_add,wordLt (by omega) (by omega)]
        split
        · rename_i short
          exact join (chk.append (.next (.waitMore nz enough (cmp'.mpr short)) .stop)) (by simp;omega) rec'
        rename_i done
        have last : byteAt (prefixBytes q (n+1)) (size q (n+1)-1) = b.toBitVec := by
          rw [nxt,show size q (n+1)-1 = (prefixBytes q n).length by rw [prefixSize h];unfold size;omega]
          simp [byteAt]
        by_cases newline : b = 10
        · subst b
          exact ⟨_,chk.append (.next (.newline nz enough (mt cmp'.mp done) pos last) .stop),by simp;omega,fit,rfl⟩
        rw [if_neg newline]
        exact ⟨_,chk.append (.next (.wrongEnd nz enough (mt cmp'.mp done) pos
          (by rw [last];exact fun eq => newline (UInt8.toBitVec_inj.mp eq))) .stop),by simp;omega,fit,rfl⟩
    rw [if_neg room]
    exact ⟨_,.next (.full more room) .stop,by simp,h,rfl⟩

theorem schedule (v : Valid q) : (∃ xs, Schedule q xs) ∧ ResultValid q := by
  have h : Fits q 0 := by simpa [Fits,size] using v.held
  have r : Reaches q 0 (reference q) (12*q.incoming.length+1) := by
    simpa [prefixBytes, reference] using readPath v h _ List.drop_zero
  obtain ⟨xs,p,cost,fit,eq⟩ := r
  exact ⟨⟨xs,p,cost⟩,fit.1,by rw [eq,prefixSize fit];exact fit.2,eq⟩

theorem prior (h : Fits q (n+1)) : Fits q n := by
  unfold Fits size at *
  omega

theorem smallSize (v : Valid q) (h : Fits q n) : size q n ≤ 160 := by
  have := v.capacity
  have := h.2
  omega

theorem address_inj {i k : Nat} (hi : i < 2^64) (hk : k < 2^64) (p : Word) :
    p+word i = p+word k ↔ i = k := by
  constructor
  · intro eq
    have x := congrArg BitVec.toNat (show word i = word k by simpa using congrArg (fun y => y-p) eq)
    simpa [word,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk] using x
  exact fun eq => by rw [eq]

theorem state_ne {p : Word} {i k : Nat} (hi : i ≤ 160) (hk : k < 24) :
    buffer p + word i ≠ p + word k := by
  rw [buffer,BitVec.add_assoc,show (24 : Word) = word 24 from rfl,← BitVec.ofNat_add,
    ne_eq]
  exact fun eq => by have := (address_inj (i:=24+i) (k:=k) (by omega) (by omega) p).mp eq; omega

theorem lastAddress (p : Word) {i : Nat} (hi : 0 < i) :
    p+23+word i = buffer p+word (i-1) := by
  have e : 23 + i = 24 + (i-1) := by omega
  have h := congrArg word e
  simp only [word,BitVec.ofNat_add] at h
  rw [buffer,BitVec.add_assoc,BitVec.add_assoc]
  exact congrArg (p+·) h

theorem readFill {M : Type} (byte : M → Word → Byte) (put : M → Word → Byte → M)
    (write : M → Word → Word → M) (m : M) (p : Word)
    (input : ∀ i, i < q.held.length → byte m (buffer p+word i) = byteAt q.held i)
    (store : ∀ t a b x, byte (put t a x) b = if b = a then x else byte t b)
    (save : ∀ t i, i ≤ 160 → ∀ x, byte (write t (p+8) x) (buffer p+word i) = byte t (buffer p+word i))
    (v : Valid q) (h : Fits q n) (i : Nat) (hi : i < size q n) :
    byte (fill put write m p q n) (buffer p+word i) = byteAt (prefixBytes q n) i := by
  induction n generalizing i with
  | zero => simpa [prefixBytes] using input i (by simpa [size] using hi)
  | succ n ih =>
    have small := smallSize v h
    have prev := smallSize v (prior h)
    have count : size q (n+1) = size q n+1 := by simp [size,Nat.add_assoc]
    have more := h.1
    have next : prefixBytes q (n+1) = prefixBytes q n ++ [q.incoming[n]] := by
      unfold prefixBytes; rw [List.take_succ_eq_append_getElem (by omega), List.append_assoc];rfl
    rw [fill,save _ i (by omega),store,next]
    simp only [address_inj (i:=i) (k:=size q n) (by omega) (by omega)]
    by_cases e : i = size q n
    · subst i
      rw [if_pos rfl,← prefixSize (prior h)]
      simp [byteAt,show n < q.incoming.length by omega];rfl
    rw [if_neg e,ih (prior h) i (by omega)]
    unfold byteAt
    rw [List.getElem?_append_left (by rw [prefixSize (prior h)]; omega)]

theorem wideMask (x : Byte) : ((x.setWidth 64 &&& 254#64) = 128#64) ↔ x &&& 254 = 128 := by
  decide +revert +kernel

theorem wideZero (x : Byte) : x.setWidth 64 = 0#64 ↔ x = 0 := by decide +revert +kernel
theorem wideTen (x : Byte) : x.setWidth 64 = 10#64 ↔ x = 10 := by decide +revert +kernel
theorem bitHigh (x : Byte) : x[7] = decide (¬x.toNat < 128) := by decide +revert +kernel
theorem wideLow (x : Byte) : x.setWidth 64 < 128#64 ↔ x.toNat < 128 := by decide +revert +kernel
theorem unmasked (x : Byte) (low : x.toNat < 128) : x.setWidth 64 &&& 127 = x.setWidth 64 := by
  revert low
  decide +revert +kernel

theorem nextIndex (k : Nat) : word (k+1) = word k+1 := by rw [word,BitVec.ofNat_add]; rfl
theorem nextShift (k : Nat) : word (7*(k+1)) = word (7*k)+7 := by
  rw [Nat.mul_add,Nat.mul_one,word,BitVec.ofNat_add]; rfl

end Libp2p.MsTake
