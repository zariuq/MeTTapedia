module

public import Mettapedia.GSLT.Compilation.Correctness.DependentGrammar
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralLaws

/-!
# Recovering the actual arguments of a movement at a given point

Each occurrence of a slot in a substituted type or term determines its
value. Under a binder, that value must be in the image of weakening.
The final comparison checks all occurrences, including repeated slots.

A finite test may discard a pair with incompatible rigid heads. If
there is too little information to recover an argument, the test
declines to certify that case. Every actual instantiation of the
written fields is covered by a successful test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

namespace Slots

variable {m n : Nat}

/-- A candidate under a binder is published only after lifting back
to exactly the submitted term. -/
def outside (a : Term n) (v : Term (n+1)) : Option (Term n) :=
  let t := inst0 a v
  if rename wk t = v then some t else none

theorem outside_iff (a : Term n) (v : Term (n+1)) (x : Term n) :
    outside a v = some x ↔ rename wk x = v := by
  constructor
  · intro read
    dsimp only [outside] at read
    split at read
    · cases read; assumption
    · contradiction
  · rintro rfl
    simp [outside]

def lookup : {m n : Nat} → Fin m → Term m → Term n → Option (Term n)
  | _,_,i,.var j,t => if i = j then some t else none
  | _,_,i,.app f a,.app g b | _,_,i,.pair f a,.pair g b =>
    lookup i f g <|> lookup i a b
  | _,_,i,.fst p,.fst q | _,_,i,.snd p,.snd q | _,_,i,.refl p,.refl q => lookup i p q
  | _,_,i,.id a x y,.id b u v => lookup i a b <|> lookup i x u <|> lookup i y v
  | _,_,i,.lam p,.lam q => (lookup i.succ p q).bind (outside (.lam q))
  | _,_,i,.pi a p,.pi b q | _,_,i,.sigma a p,.sigma b q =>
    lookup i a b <|> (lookup i.succ p q).bind (outside b)
  | _,_,_,_,_ => none
termination_by structural _ _ _ p _ => p

private def Reads (x : Term n) (p : Option (Term n)) := p = none ∨ p = some x

private theorem Reads.orElse {x : Term n} {a b : Option (Term n)}
    (left : Reads x a) (right : Reads x b) : Reads x (a <|> b) := by
  rcases left with rfl | rfl
  · exact right
  · exact .inr rfl

private theorem Reads.below {x : Term n} {v : Option (Term (n+1))}
    (h : Reads (rename wk x) v) (a : Term n) : Reads x (v.bind (outside a)) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr ((outside_iff a _ x).mpr rfl)

private theorem located (p : Term m) (σ : Assignment m n) (i : Fin m) :
    Reads (σ i) (lookup i p (subst σ p)) := by
  induction p generalizing n with
  | var j =>
    rw [subst,lookup]
    split
    · next eq => exact .inr (by rw [eq])
    · exact .inl rfl
  | const | head => exact .inl rfl
  | app _ _ l r | pair _ _ l r => exact (l σ i).orElse (r σ i)
  | fst _ ih | snd _ ih | refl _ ih => exact ih σ i
  | id _ _ _ a x y => exact (a σ i).orElse ((x σ i).orElse (y σ i))
  | lam p ih => exact (ih (liftSub σ) i.succ).below _
  | pi _ _ l r | sigma _ _ l r => exact (l σ i).orElse ((r (liftSub σ) i.succ).below _)

def fields (i : Fin m) : List (Term m) → List (Term n) → Option (Term n)
  | p :: ps,t :: ts => lookup i p t <|> fields i ps ts
  | _,_ => none

theorem from_substitution (ps : List (Term m)) (σ : Assignment m n) (i : Fin m) {v : Term n}
    (seen : fields i ps (ps.map (subst σ)) = some v) : v = σ i := by
  have found : Reads (σ i) (fields i ps (ps.map (subst σ))) := by
    clear seen
    induction ps with
    | nil => exact .inl rfl
    | cons p ps ih => exact (located p σ i).orElse ih
  rw [seen] at found
  exact Option.some.inj (found.resolve_left (by simp))

def clash (p : Term m) (t : Term n) : Bool :=
  match Objects.rigid p with
  | none => false
  | some h => decide (Objects.rigid t ≠ some h)

theorem compatible (ps : List (Term m)) (σ : Assignment m n) :
    (ps.zip (ps.map (subst σ))).any (fun pair => clash pair.1 pair.2) = false := by
  have one (p : Term m) : clash p (subst σ p) = false := by
    unfold clash
    split
    · rfl
    · rename_i h; simp [Objects.rigid_subst h σ]
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [one,ih]

def test (ps : List (Term m)) (ts : List (Term n)) (accept : Assignment m n → Bool) : Bool :=
  if (ps.zip ts).any (fun pair => clash pair.1 pair.2) then true
  else if found : ∀ i : Fin m, (fields i ps ts).isSome then
    let σ := fun i => (fields i ps ts).get (found i)
    if ps.map (subst σ) = ts then accept σ else true
  else false

theorem covers (ps : List (Term m)) (σ : Assignment m n) (accept : Assignment m n → Bool)
    (ok : test ps (ps.map (subst σ)) accept) : accept σ := by
  unfold test at ok
  rw [compatible ps σ] at ok
  simp only [Bool.false_eq_true,ite_false] at ok
  split at ok
  · rename_i found
    have same : (fun i => (fields i ps (ps.map (subst σ))).get (found i)) = σ :=
      funext fun i => from_substitution ps σ i (Option.some_get _).symm
    simpa only [same,ite_true] using ok
  · contradiction

#print axioms outside_iff
#print axioms from_substitution
#print axioms covers

end Slots
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
