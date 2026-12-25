module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementInvariantCheck

/-!
# Finite upper bounds on one-step movement

An invariant closed under paths cannot distinguish a self-loop from a
state with no successor. Instead, bound the targets of *one* firing and
make both the source set and the target set stable under conversion.
A finite set of excluded judgments can prevent a conditional firing.
The checks take all substitutions into account. Failure to recover an
argument is inconclusive, and never an absent answer.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Relation (EqvGen)

structure Bound (ds : Signature) where
  starts : List (Point ds)
  ends : List (Point ds)
  denied : List (Request ds)

namespace Bound

variable {ds : Signature} {n : Nat}

section Permissions

variable {T : Theory} (B : Bound T.judgments)

def permits (q : Sequent T.judgments) : Bool :=
  match observe q with
  | .step x y => decide (x ∈ B.starts → y ∈ B.ends)
  | .equation x y => decide ((x ∈ B.starts ↔ y ∈ B.starts) ∧ (x ∈ B.ends ↔ y ∈ B.ends))
  | .path .. => true
  | .ordinary =>
    match q.goal with
    | .judgment c => decide (Request.mk q.depth q.context q.assumptions c ∉ B.denied)
    | _ => separated q

abbrev Holds (q : Sequent T.judgments) : Prop := B.permits q

def safe (f : Firing T.judgments) : Bool :=
  !f.obligations.waiting.isEmpty || !f.obligations.children.all B.permits || B.permits f.result

def point (r : Scheme T.judgments) (x : Endpoint r.size) (p : Point T.judgments) : Bool :=
  Slots.test [x.type,x.value] [p.endpoint.type,p.endpoint.value] fun σ =>
    B.safe (applyAt r p.context p.assumptions σ)

def claim (r : Scheme T.judgments) (c : Call T.judgments r.size)
    (q : Request T.judgments) : Bool :=
  if c.index ≠ q.goal.index then true else
    Slots.test (forward c.values) (forward q.goal.values) fun σ =>
      B.safe (applyAt r q.context q.assumptions σ)

def site (r : Scheme T.judgments) : Bool :=
  match r.conclusion with
  | .step x _ => B.starts.all (B.point r x)
  | .judgment c => B.denied.all (B.claim r c)
  | .equation t x y =>
    (B.starts ++ B.ends).all (B.point r ⟨t,x⟩) && (B.starts ++ B.ends).all (B.point r ⟨t,y⟩)
  | .path .. => true
  | .apart .. | .absent .. => false

variable (r : Scheme T.judgments) (Γ : Context n) (hs : List (Call T.judgments n))
  (σ : Assignment r.size n)

theorem at_point {points : List (Point T.judgments)} {x : Endpoint r.size}
    (checked : points.all (B.point r x)) (hit : Point.mk n Γ hs (x.atSub σ) ∈ points) :
    B.safe (applyAt r Γ hs σ) :=
  Slots.covers [x.type,x.value] σ (fun τ => B.safe (applyAt r Γ hs τ))
    (List.all_eq_true.mp checked _ hit)

theorem at_claim {c : Call T.judgments r.size} (checked : B.denied.all (B.claim r c))
    (hit : Request.mk n Γ hs (c.atSub σ) ∈ B.denied) :
    B.safe (applyAt r Γ hs σ) := by
  have one := List.all_eq_true.mp checked _ hit
  unfold claim at one
  rw [Call.forward_atSub,ite_eq_right (not_not.mpr (show c.index = (c.atSub σ).index from rfl))] at one
  exact Slots.covers (forward c.values) σ (fun τ => B.safe (applyAt r Γ hs τ)) one

theorem preserved (checked : B.site r) : B.safe (applyAt r Γ hs σ) := by
  by_contra bad
  have result : B.permits (applyAt r Γ hs σ).result := by
    change B.permits (Sequent.mk n Γ hs (r.conclusion.atSub σ)) = true
    cases head : r.conclusion with
    | judgment c =>
      simp only [site,head] at checked
      exact decide_eq_true (fun h => bad (B.at_claim r Γ hs σ checked h))
    | step x y =>
      simp only [site,head] at checked
      exact decide_eq_true (fun h => (bad (B.at_point r Γ hs σ checked h)).elim)
    | equation t x y =>
      simp only [site,head,Bool.and_eq_true] at checked
      have left := fun h => bad (B.at_point r Γ hs σ checked.1 h)
      have right := fun h => bad (B.at_point r Γ hs σ checked.2 h)
      simp only [List.mem_append] at left right
      exact decide_eq_true
        ⟨iff_of_false (fun h => left (.inl h)) (fun h => right (.inl h)),
         iff_of_false (fun h => left (.inr h)) (fun h => right (.inr h))⟩
    | path => rfl
    | apart | absent => simp [site,head] at checked
  exact bad (Bool.or_eq_true_iff.mpr (.inr result))

theorem conversion {x y : Point T.judgments}
    (chain : EqvGen (PathConversion.equation observe B.Holds) x y) :
    (x ∈ B.starts ↔ y ∈ B.starts) ∧ (x ∈ B.ends ↔ y ∈ B.ends) := by
  induction chain with
  | rel a b h =>
    obtain ⟨q,law,ok⟩ := h
    simpa only [Holds,permits,law,decide_eq_true_iff] using ok
  | refl => exact ⟨Iff.rfl,Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ f g => exact ⟨f.1.trans g.1,f.2.trans g.2⟩

end Permissions

variable (T : Theory) (I : Bound T.judgments)

def check : Bool :=
  I.denied.all (fun q => decide (q.goal ∉ q.assumptions)) && T.sites.all I.site

theorem instantiated (ok : I.check T) {q : Query T} (site : InstanceAt T I.Holds q) : I.Holds q := by
  obtain ⟨i,_,Δ,us,τ,rfl,ready,_,children⟩ := site
  have valid := I.preserved _ Δ us τ
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (List.get_mem T.sites (i.cast T.count)))
  have calls := List.all_eq_true.mpr children
  simpa only [safe,atIndex,ready,calls,List.isEmpty_nil,Bool.not_true,Bool.false_or] using valid

theorem direct (ok : I.check T) {q : Query T} (use : Direct T I.Holds q) : I.Holds q := by
  cases use with
  | source inst => exact I.instantiated T ok inst
  | assumption Δ us c mem _ =>
    exact decide_eq_true (fun denied =>
      of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ denied) mem)
  | structural q different _ =>
    rcases q with ⟨_,_,_,g⟩
    cases g <;> first | exact different | cases different
  | conversion Δ us a x y _ chain => exact decide_eq_true (I.conversion chain)

theorem advances (ok : I.check T) (q : Query T) (progress : Advance T I.Holds q) : I.Holds q := by
  unfold Advance at progress
  cases seen : observe q with
  | ordinary | equation =>
    rw [seen] at progress
    exact I.direct T ok progress
  | path x y => simp [Holds,permits,seen]
  | step x y =>
    rw [seen] at progress
    obtain ⟨a,b,left,⟨q',edge,inst⟩,right⟩ := progress
    have allowed := I.instantiated T ok inst
    unfold PathPremises.step at edge
    split at edge <;> try contradiction
    rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj edge)
    simp only [Holds,permits,seen,h,decide_eq_true_iff] at allowed ⊢
    exact fun m => (I.conversion right).2.mp (allowed ((I.conversion left).1.mp m))

theorem covers (ok : I.check T) {q : Query T} {x y : Point T.judgments}
    (kind : observe q = .step x y) (inside : x ∈ I.starts) (derived : Derives T q) : y ∈ I.ends := by
  have allowed := derived I.Holds (I.advances T ok)
  rw [Holds,permits,kind,decide_eq_true_iff] at allowed
  exact allowed inside

theorem empty (ok : I.check T) {q : Query T} {x y : Point T.judgments}
    (kind : observe q = .step x y) (inside : x ∈ I.starts) (none : I.ends = []) :
    ¬ Derives T q := by
  intro derived
  simpa [none] using I.covers T ok kind inside derived

/-- Candidate generation only. The checker above quantifies over
every substitution, including instances not found by these routines. -/
def opening {m : Nat} (xs : List (Term m)) (ys : List (Term n)) : Option (Assignment m n) := do
  if (xs.zip ys).any (fun p => Slots.clash p.1 p.2) then none else
    if ok : ∀ i : Fin m, (Slots.fields i xs ys).isSome then
      let σ := fun i => (Slots.fields i xs ys).get (ok i)
      guard (xs.map (subst σ) = ys)
      return σ
    else none

def atSource (r : Scheme ds) (p : Point ds) : Option (Firing ds) := do
  let .step x _ := r.conclusion | none
  let σ ← opening [x.type,x.value] [p.endpoint.type,p.endpoint.value]
  return applyAt r p.context p.assumptions σ

def atRequest (r : Scheme ds) (q : Request ds) : Option (Firing ds) := do
  let .judgment c := r.conclusion | none
  guard (c.index = q.goal.index)
  let σ ← opening (forward c.values) (forward q.goal.values)
  return applyAt r q.context q.assumptions σ

def requests (f : Firing ds) : List (Request ds) :=
  f.obligations.children.filterMap fun q => match q.goal with
    | .judgment c => some ⟨_,q.context,q.assumptions,c⟩
    | _ => none

/-- An external relation with no producer is unresolved. A local
hypothesis can also defeat an attempted exclusion. -/
def hasProducer (q : Request T.judgments) : Bool :=
  let d := T.judgments.get q.goal.index
  decide (q.goal ∉ q.assumptions) && !d.header.externalRelation &&
    d.header.observation == .ordinary &&
    T.sites.any fun r => match r.conclusion with
      | .judgment c => c.index == q.goal.index
      | _ => false

def explore : Nat → List (Request T.judgments) → List (Request T.judgments) → List (Request T.judgments)
  | 0,seen,_ | _,seen,[] => seen
  | fuel+1,seen,x::xs =>
    if seen.contains x || !hasProducer T x then explore fuel seen xs
    else
      let next := (T.sites.filterMap fun r => atRequest r x).flatMap requests
      explore fuel (x::seen) (xs ++ next)

def retain (items : List (Request T.judgments)) : List (Request T.judgments) :=
  items.filter fun q =>
    let b : Bound T.judgments := ⟨[],[],items⟩
    T.sites.all fun r => match r.conclusion with
      | .judgment c => b.claim r c q
      | _ => true

def refineDenials : Nat → List (Request T.judgments) → List (Request T.judgments)
  | 0,xs => xs
  | fuel+1,xs =>
    let ys := retain T xs
    if ys.length == xs.length then ys else refineDenials fuel ys

def propose (p : Point T.judgments) (ends : List (Point T.judgments)) : Bound T.judgments :=
  let pending := (T.sites.filterMap fun r => atSource r p).flatMap requests
  let candidates := explore T ((T.sites.length + 1) * (pending.length + 1)) [] pending
  Bound.mk [p] ends (refineDenials T candidates.length candidates)

/-- If all possible targets have a different sort, the requested
projection can be empty even when there are real firings. -/
def projected (p : Point T.judgments) : List (Point T.judgments) :=
  T.sites.filterMap fun r => do
    let f ← atSource r p
    let .step _ q := observe f.result | none
    return q

end Bound
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
