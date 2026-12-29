module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Linking

/-!
# Clients that observe only complete bags

A sealed library can be replaced at every public port by another with
the same possible completed bags if the client consumes its replies by
pure sequencing, union and collection. This includes negative tests on
completed bags. First-answer clients can distinguish more, even from a
producer for which no complete bag exists.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Bags

open Search

universe u v w z
variable {Q : Type u} {V : Type v} {R : Type w} {L : Type z}

def Rows (k : V → Search V) (xs : List V) : Multiset V → Prop :=
  ends (series k (exactList []) xs)

theorem rows_nil (k : V → Search V) (b : Multiset V) : Rows k [] b ↔ b = 0 := by
  constructor
  · rintro ⟨vs, h, rfl⟩
    have eq : vs = [] := Report.done.inj h
    rw [eq]
    rfl
  · rintro rfl
    exact ⟨[], rfl, rfl⟩

theorem rows_cons (k : V → Search V) (x : V) (xs : List V) (b : Multiset V) :
    Rows k (x :: xs) b ↔ ∃ u v, ends (k x) u ∧ Rows k xs v ∧ u + v = b := by
  constructor
  · rintro ⟨vs, ⟨ys, zs, head, tail, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨ys, head, rfl⟩, ⟨zs, tail, rfl⟩, rfl⟩
  · rintro ⟨_, _, ⟨ys, head, rfl⟩, ⟨zs, tail, rfl⟩, rfl⟩
    exact ⟨ys ++ zs, ⟨ys, zs, head, tail, rfl⟩, rfl⟩

theorem rows_perm (k : V → Search V) {xs ys : List V} (perm : xs.Perm ys) (b : Multiset V) :
    Rows k xs b ↔ Rows k ys b := by
  induction perm generalizing b with
  | nil => rfl
  | cons x _ ih => simp only [rows_cons, ih]
  | swap x y rest =>
    simp only [rows_cons]
    constructor
    · rintro ⟨a, _, ha, ⟨c, d, hc, hd, rfl⟩, rfl⟩
      exact ⟨c, _, hc, ⟨a, d, ha, hd, rfl⟩, add_left_comm _ _ _⟩
    · rintro ⟨a, _, ha, ⟨c, d, hc, hd, rfl⟩, rfl⟩
      exact ⟨c, _, hc, ⟨a, d, ha, hd, rfl⟩, add_left_comm _ _ _⟩
  | trans _ _ left right => exact (left b).trans (right b)

theorem ends_choice {o : Order} (a b : Search V) (m : Multiset V) :
    ends (choice o a b) m ↔ ∃ s t, ends a s ∧ ends b t ∧ s + t = m := by
  constructor
  · rintro ⟨_, (⟨ys, zs, l, r, rfl⟩ | ⟨_, ⟨ys, zs, r, l, rfl⟩⟩), rfl⟩
    · exact ⟨_, _, ⟨ys, l, rfl⟩, ⟨zs, r, rfl⟩, rfl⟩
    · exact ⟨_,_,⟨zs,l,rfl⟩,⟨ys,r,rfl⟩,add_comm _ _⟩
  · rintro ⟨_, _, ⟨ys, l, rfl⟩, ⟨zs, r, rfl⟩, rfl⟩
    exact ⟨ys ++ zs, .inl ⟨ys, zs, l, r, rfl⟩, rfl⟩

def Included (a b : Search V) : Prop :=
  ∀ s, ends a s → ends b s

theorem rows_included {k l : V → Search V} (each : ∀ x, Included (k x) (l x))
    (xs : List V) (b : Multiset V) (h : Rows k xs b) : Rows l xs b := by
  induction xs generalizing b with
  | nil => exact (rows_nil l b).mpr ((rows_nil k b).mp h)
  | cons x xs ih =>
    obtain ⟨a, b, head, tail, rfl⟩ := (rows_cons ..).mp h
    exact (rows_cons ..).mpr ⟨a, b, each x a head, ih b tail, rfl⟩

theorem ends_bind (s : Search V) (k : V → Search V) (b : Multiset V) :
    ends (bind s k) b ↔ ∃ xs, s (.done xs) ∧ Rows k xs b := by
  constructor
  · rintro ⟨ys,h,rfl⟩
    obtain ⟨xs,g,rest⟩ := bind_done.mp h
    exact ⟨xs,g,ys,rest,rfl⟩
  · rintro ⟨xs,h,ys,g,rfl⟩
    exact ⟨ys,bind_done.mpr ⟨_,h,g⟩,rfl⟩

theorem ends_gather (s : Search V) (k : Multiset V → Search V) (b : Multiset V) :
    ends (gather s k) b ↔ ∃ m, ends s m ∧ ends (k m) b := by
  constructor
  · rintro ⟨ys,h,rfl⟩
    obtain ⟨m,hm,hy⟩ := (collect_done ..).mp h
    exact ⟨m,hm,ys,hy,rfl⟩
  · rintro ⟨m,h,ys,g,rfl⟩
    exact ⟨ys,(collect_done ..).mpr ⟨m,h,g⟩,rfl⟩

theorem ends_start (s : Search V) (b : Multiset V) : ends (start s) b ↔ ends s b := by
  simp [ends,start]

theorem Included.choice {s t s' t' : Search V} {o o' : Order}
    (l : Included s s') (r : Included t t') :
    Included (Search.choice o s t) (Search.choice o' s' t') := by
  intro b h
  obtain ⟨x,y,hx,hy,rfl⟩ := (ends_choice ..).mp h
  exact (ends_choice ..).mpr ⟨x,y,l x hx,r y hy,rfl⟩

theorem Included.bind {s s' : Search V} {k k' : V → Search V}
    (p : Included s s') (body : ∀ x, Included (k x) (k' x)) :
    Included (Search.bind s k) (Search.bind s' k') := by
  intro b h
  obtain ⟨xs,head,tail⟩ := (ends_bind ..).mp h
  obtain ⟨ys,head',same⟩ := p _ ⟨xs,head,rfl⟩
  exact (ends_bind ..).mpr ⟨ys,head',
    (rows_perm _ (Multiset.coe_eq_coe.mp same) b).mpr (rows_included body xs b tail)⟩

theorem Included.gather {s s' : Search V} {k k' : Multiset V → Search V}
    (p : Included s s') (body : ∀ x, Included (k x) (k' x)) :
    Included (Search.gather s k) (Search.gather s' k') := by
  intro b h
  obtain ⟨m,head,tail⟩ := (ends_gather ..).mp h
  exact (ends_gather ..).mpr ⟨m,p m head,body m b tail⟩

/-- This syntactic test suffices. It is not a decision procedure for
all terms whose first answer happens to be stable. -/
inductive UsesBags : Code Q V → Prop where
  | empty : UsesBags .empty
  | quote {x} : UsesBags (.quote x)
  | call {q} : UsesBags (.call q)
  | alt {x y} : UsesBags x → UsesBags y → UsesBags (.superpose x y)
  | letE {x k} : UsesBags x → (∀ v, UsesBags (k v)) → UsesBags (.letE x k)
  | gather {x k} : UsesBags x → (∀ m, UsesBags (k m)) → UsesBags (.collapse x k)

theorem respects {ρ σ : Replies Q V} {e : Code Q V} (safe : UsesBags e)
    (env : ∀ q, Included (ρ q) (σ q)) (o o' : Order) :
    Included (e.eval o ρ) (e.eval o' σ) := by
  induction safe with
  | empty | quote => exact fun _ h => h
  | @call q =>
    intro b
    rw [Code.eval,Code.eval,ends_start,ends_start]
    exact env q b
  | alt _ _ a b => exact a.choice b
  | letE _ _ a b => exact a.bind b
  | gather _ _ a b => exact a.gather b

theorem refine_client {ρ σ : Replies R V} {client : L → Code (R ⊕ L) V}
    (safe : ∀ c, UsesBags (client c)) (ports : ∀ r, Included (ρ r) (σ r))
    (o o' : Order) (c : L) :
    Included (Reported (Equations.clientStep ρ client o) c)
      (Reported (Equations.clientStep σ client o') c) := by
  let G := Equations.clientStep σ client o'
  let ok : Replies L V := fun i r => ∀ xs, r = .done xs → ends (Reported G i) xs
  have move : Reported (Equations.clientStep ρ client o) ≤ ok := by
    refine Reported.least (fun _ _ h => by cases h) ?_
    intro answers all i r step xs eq
    subst r
    have le : ∀ q, Included (Sum.elim ρ answers q) (Sum.elim σ (Reported G) q) := by
      rintro (p | j)
      · exact ports p
      · rintro _ ⟨ys,run,rfl⟩
        exact all j _ run ys rfl
    obtain ⟨zs,h,same⟩ := respects (safe i) le o o' _ ⟨xs,step,rfl⟩
    exact ⟨zs, Reported.step (ρ := Reported G) (fun _ _ h => h) h, same⟩
  rintro _ ⟨xs,h,rfl⟩
  exact move c _ h xs rfl

/-- No implementation of a client's private recursion is inspected.
Only its import observations and the forms in which it uses them matter. -/
theorem replace_library {Q' : Type*} (P : Equations Q V) (P' : Equations Q' V)
    (a : R → Q) (b : R → Q') (o o' : Order)
    (same : ∀ r m, P.Returns o (a r) m ↔ P'.Returns o' (b r) m)
    (client : L → Code (R ⊕ L) V) (safe : ∀ c, UsesBags (client c)) (c : L) (m : Multiset V) :
    (P.link a client).Returns o (.inr c) m ↔ (P'.link b client).Returns o' (.inr c) m := by
  rw [Equations.Returns,Equations.Returns,Equations.link_iff,Equations.link_iff]
  exact ⟨refine_client safe (fun r n => (same r n).mp) _ _ c m,
    refine_client safe (fun r n => (same r n).mpr) _ _ c m⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.Bags
