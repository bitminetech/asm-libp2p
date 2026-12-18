import Requirements.ScoreDecay

namespace Libp2p.ScoreDecay

variable {q : Request}

inductive Plan (q : Request) : Spot → Spot → List Edge → List Job → Prop
  | nil (a) : Plan q a a [] []
  | cons (e : Edge) {es js z} (ok : e.ok q) (r : Plan q (e.dst q) z es js) :
      Plan q (e.src q) z (e::es) (e.work q ++ js)
  | append {a b c es fs ys zs} (l : Plan q a b es ys) (r : Plan q b c fs zs) :
      Plan q a c (es ++ fs) (ys ++ zs)

theorem batchPlan {i j : Nat} (p : i < q.peerCount) (t : j < q.topicCount) :
    Plan q (.inner i j) (.next i j) (batch q i j)
      (if Params.active (q.used j) (q.flags j) q.scoring then counters q i j else []) ∧
    (batch q i j).length ≤ 5 := by
  unfold batch
  by_cases hu : q.used j = 0
  · rw [if_pos hu, if_neg (fun a => a.1 hu)]
    exact ⟨.cons (.absent i j) ⟨p,t,hu⟩ (.nil _),by simp⟩
  rw [if_neg hu]
  by_cases hf : q.flags j &&& 2 = 0
  · rw [if_pos hf, if_neg (fun a => a.2.1 hf)]
    exact ⟨.cons (.unscored i j) ⟨p,t,hu,hf⟩ (.nil _),by simp⟩
  rw [if_neg hf]
  by_cases hs : q.scoring = 0
  · rw [if_pos hs, if_neg (fun a => a.2.2 hs)]
    exact ⟨.cons (.disabled i j) ⟨p,t,hu,hf,hs⟩ (.nil _),by simp⟩
  have ha : Params.active (q.used j) (q.flags j) q.scoring := ⟨hu,hf,hs⟩
  rw [if_neg hs, if_pos ha]
  exact ⟨.cons (.enabled i j) ⟨p,t,ha⟩ (.cons (.p2 i j) ⟨p,t⟩
    (.cons (.p3 i j) ⟨p,t⟩ (.cons (.p3b i j) ⟨p,t⟩
    (.cons (.p4 i j) ⟨p,t⟩ (.nil _))))),by simp⟩

theorem topicPlan {i j n : Nat} (p : i < q.peerCount) (remaining : j+n = q.topicCount) :
    Plan q (.inner i j) (.advance i) (topicLoop q i j n)
      (byTopic q i j n ++ [behaviour q i]) ∧
    (topicLoop q i j n).length ≤ 2 + n*6 := by
  induction n generalizing j with
  | zero =>
    simp only [Nat.add_zero] at remaining
    subst j
    exact ⟨.cons (.p7 i) p (.cons (.jump i) p (.nil _)),by simp [topicLoop]⟩
  | succ n ih =>
    obtain ⟨h,count⟩ := batchPlan p (show j < q.topicCount by omega)
    obtain ⟨next,len⟩ := ih (j:=j+1) (by omega)
    simp only [topicLoop,byTopic,List.length_append,List.length_cons,List.append_assoc]
    exact ⟨.append h (.cons (.more i j) ⟨p,by omega⟩ next),by omega⟩

theorem peerPlan {i n : Nat} (remaining : i+n = q.peerCount) :
    Plan q (.outer i) .done (peerLoop q i n) (byPeer q i n) ∧
    (peerLoop q i n).length ≤ 1 + n*(4+q.topicCount*6) := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.add_zero] at remaining
    subst i
    exact ⟨.cons .exit trivial (.nil _),by simp [peerLoop]⟩
  | succ n ih =>
    have hi : i < q.peerCount := by omega
    obtain ⟨h,c⟩ := ih (i:=i+1) (by omega)
    have advance := Plan.cons (.bump i) hi h
    simp only [peerLoop,byPeer,List.length_append,List.length_cons,Nat.succ_mul]
    by_cases free : q.peerHeader i >>> 32 = 0
    · rw [if_pos free, if_pos free]
      exact ⟨.cons (.unused i) ⟨hi,free⟩ advance,by simp; omega⟩
    · rw [if_neg free, if_neg free]
      obtain ⟨t,l⟩ := topicPlan hi (j:=0) (n:=q.topicCount) (by omega)
      exact ⟨.append (.cons (.live i) ⟨hi,free⟩ t) advance,by simp; omega⟩

theorem routePlan (q : Request) : Plan q .entry .done (route q) (jobs q) ∧
    (route q).length ≤ budget q := by
  obtain ⟨p,c⟩ := peerPlan (q:=q) (i:=0) (n:=q.peerCount) (by omega)
  exact ⟨.cons .start trivial p,by simp only [budget,route,List.length_cons]; omega⟩

variable {S : Type} {op : Operation} {piece : Edge → Store → S → S → Prop}
  {a z : Spot} {es : List Edge} {js : List Job} {s t u : S} {v : Store}

def Witness (q : Request) (op : Operation) (piece : Edge → Store → S → S → Prop)
    (inv : Spot → S → Store → Prop) := ∀ e : Edge, e.ok q →
  ∀ s v, inv (e.src q) s v → ∃ t, piece e v s t ∧ inv (e.dst q) t (e.update q op v)

theorem Plan.fold (h : Plan q a z es js) (op : Operation) (v : Store) :
    es.foldl (fun w e => e.update q op w) v = js.foldl (applyOne op) v := by
  induction h generalizing v with
  | nil => rfl
  | cons e _ _ ih =>
    rw [List.foldl_cons,List.foldl_append]
    exact ih _
  | append _ _ ih ih' =>
    rw [List.foldl_append,List.foldl_append,ih,ih']

theorem concat {fs : List Edge} (p : Chain q op piece v s t es)
    (r : Chain q op piece (es.foldl (fun w e => e.update q op w) v) t u fs) :
    Chain q op piece v s u (es ++ fs) := by
  induction es generalizing s v with
  | nil => cases (show s = t from p); exact r
  | cons e es ih =>
    obtain ⟨x,l,k⟩ := p
    exact ⟨x,l,ih k r⟩

theorem Plan.chain (h : Plan q a z es js) {fs : List Edge}
    (p : Chain q op piece v s t es) (r : Chain q op piece (js.foldl (applyOne op) v) t u fs) :
    Chain q op piece v s u (es ++ fs) := by
  apply concat p
  rw [h.fold]
  exact r

theorem Plan.execute (h : Plan q a z es js) {inv : Spot → S → Store → Prop}
    (step : Witness q op piece inv) (initial : inv a s v) :
    ∃ t, Chain q op piece v s t es ∧ inv z t (js.foldl (applyOne op) v) := by
  induction h generalizing s v with
  | nil => exact ⟨s,rfl,initial⟩
  | cons e ok _ ih =>
    obtain ⟨u,part,m⟩ := step e ok s v initial
    obtain ⟨t,g,fin⟩ := ih m
    rw [List.foldl_append]
    exact ⟨t,⟨u,part,g⟩,fin⟩
  | append h _ ih ih' =>
    obtain ⟨u,l,m⟩ := ih initial
    obtain ⟨t,r,k⟩ := ih' m
    rw [List.foldl_append]
    exact ⟨t,h.chain l r,k⟩

theorem unique (det : ∀ {e v s t u}, piece e v s t → piece e v s u → t = u)
    (l : Chain q op piece v s t es) (r : Chain q op piece v s u es) : t = u := by
  induction es generalizing s v with
  | nil => exact (Eq.symm l).trans r
  | cons e es ih =>
    obtain ⟨x,a,b⟩ := l
    obtain ⟨y,c,d⟩ := r
    cases det a c
    exact ih b d

end Libp2p.ScoreDecay
