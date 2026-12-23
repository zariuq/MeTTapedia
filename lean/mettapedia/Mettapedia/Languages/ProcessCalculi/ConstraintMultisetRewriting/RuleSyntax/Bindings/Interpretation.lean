module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Search
public import Mettapedia.TypeTheory.WitnessRetainingDependentSequencing

/-!
# Interpreting an ordered body with an explicit choice of effects

A premise may perform work before any answer is returned. The interpretation
uses only return and sequencing. In particular it need not identify a
computation ending in failure with immediate failure.

For the existing answer effects the interpretation commutes with their
morphisms. For a finite listing of the primitive answers, membership of
the resulting transcripts is exactly the inductive semantics. No quotient
on substitutions, proof occurrences, order or multiplicity is implicit.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Interpretation

open Mettapedia.GSLT.Dynamics.AnswerEffects
open Mettapedia.TypeTheory.WitnessRetainingDependentSequencing

variable {Op : Type → Type → Type 1} {Γ R : Type} {M N : Type → Type}

abbrev Handler (Op : Type → Type → Type 1) (M : Type → Type) :=
  ∀ {A B}, Op A B → A → M B

/-- All the answers used in a conclusion remain in the transcript.
Evaluation of a premise is sequenced exactly once per incoming branch. -/
def run (m : Monad M) (H : Handler Op M) :
    {G : Type} → (p : Body Op G R) → G → M (Search.Trace p)
  | _, .ret e, g => m.pure (e.get g)
  | _, .bind op e rest, g =>
    m.bind (H op (e.get g)) fun x =>
      m.bind (run m H rest (g,x)) fun t => m.pure ⟨x,t⟩
  | _, .branch e l r, g =>
    match e.get g with
    | .inl a => m.bind (run m H l (g,a)) fun t => m.pure (Sum.inl (a,t))
    | .inr b => m.bind (run m H r (g,b)) fun t => m.pure (Sum.inr (b,t))

theorem transport (m : Monad M) (n : Monad N) (H : Handler Op M) (K : Handler Op N)
    (send : ∀ {A}, M A → N A)
    (value : ∀ {A} (x : A), send (m.pure x) = n.pure x)
    (bind : ∀ {A B} (u : M A) (f : A → M B),
      send (m.bind u f) = n.bind (send u) (fun x => send (f x)))
    (primitive : ∀ {A B} (op : Op A B) (a : A), send (H op a) = K op a)
    (p : Body Op Γ R) (g : Γ) :
    send (run m H p g) = run n K p g := by
  induction p with
  | ret e => exact value _
  | bind op e rest ih =>
    rw [run,run,bind,primitive]
    congr 1
    funext x
    rw [bind,ih]
    congr 1
    funext t
    exact value _
  | branch e l r il ir =>
    rw [run,run]
    cases e.get g with
    | inl a => simp only [bind,il]; congr 1; funext t; exact value _
    | inr b => simp only [bind,ir]; congr 1; funext t; exact value _

/-- This instance is passed explicitly. No ambient instance on the
carrier is replaced. -/
@[instance_reducible] def sequencing (E : AnswerEffect.{0}) : Monad E.Carrier where
  pure := E.pure
  bind := E.bind

theorem sigma (E : AnswerEffect.{0}) (H : Handler Op E.Carrier)
    {A B : Type} (op : Op A B) (e : Expr Γ A) (rest : Body Op (Γ × B) R) (g : Γ) :
    run (sequencing E) H (.bind op e rest) g =
      bindSigma (Family := fun _ => Search.Trace rest) E (H op (e.get g))
        (fun x => run (sequencing E) H rest (g,x)) := by
  rw [run]
  rfl

theorem natural {E F : AnswerEffect.{0}} (f : AnswerEffect.Morphism E F)
    (H : Handler Op E.Carrier) (p : Body Op Γ R) (g : Γ) :
    f.map (run (sequencing E) H p g) =
      run (sequencing F) (fun op a => f.map (H op a)) p g :=
  transport (sequencing E) (sequencing F) _ _ f.map f.map_pure f.map_bind
    (fun _ _ => rfl) _ _

/-- A finite ordered enumeration for each primitive. It can contain
duplicate answers. -/
abbrev listed (H : Handler Op List) (p : Body Op Γ R) (g : Γ) : List (Search.Trace p) :=
  run (sequencing listEffect) H p g

variable (H : Handler Op List) (I : Meaning Op)
  (primitive : ∀ {A B} (op : Op A B) (a : A) (b : B), b ∈ H op a ↔ I op a b)
include primitive

theorem valid (p : Body Op Γ R) (g : Γ) (t : Search.Trace p) :
    t ∈ listed H p g ↔ Search.Valid I p g t := by
  induction p with
  | ret e =>
    exact ⟨fun h => (List.mem_singleton.mp h).symm,fun h => List.mem_singleton.mpr (Eq.symm h)⟩
  | bind op e rest ih =>
    change t ∈ (H op (e.get g)).flatMap (fun x =>
      (listed H rest (g,x)).flatMap (fun u => [(⟨x,u⟩ : Search.Trace (.bind op e rest))])) ↔ _
    constructor
    · intro h
      obtain ⟨x,hx,more⟩ := List.mem_flatMap.mp h
      obtain ⟨u,hu,only⟩ := List.mem_flatMap.mp more
      rw [List.mem_singleton.mp only]
      exact ⟨(primitive ..).mp hx,(ih _ _).mp hu⟩
    · rintro ⟨hx,hu⟩
      exact List.mem_flatMap.mpr ⟨t.1,(primitive ..).mpr hx,List.mem_flatMap.mpr
        ⟨t.2,(ih _ _).mpr hu,List.mem_singleton.mpr rfl⟩⟩
  | branch e l r il ir =>
    simp only [listed,run,Search.Valid]
    change (_ × Search.Trace l) ⊕ (_ × Search.Trace r) at t
    cases tag : e.get g with
    | inl a =>
      change t ∈ (listed H l (g,a)).flatMap (fun x =>
        [(Sum.inl (a,x) : Search.Trace (.branch e l r))]) ↔ _
      rcases t with ⟨b,t⟩ | ⟨b,t⟩ <;>
        simp [List.mem_flatMap, Search.alternative, il, eq_comm]
      grind
    | inr a =>
      change t ∈ (listed H r (g,a)).flatMap (fun x =>
        [(Sum.inr (a,x) : Search.Trace (.branch e l r))]) ↔ _
      rcases t with ⟨b,t⟩ | ⟨b,t⟩ <;>
        simp [List.mem_flatMap, Search.alternative, ir, eq_comm]
      grind

theorem answers (p : Body Op Γ R) (g : Γ) (y : R) :
    y ∈ (listed H p g).map (Search.Last p) ↔ Nonempty (Derivation I p g y) := by
  rw [List.mem_map,derives_iff,Search.yields_iff]
  simp only [valid H I primitive]

omit primitive in
/-- A deterministic partial implementation loses neither answers nor
the refusal case in the finite interpretation. -/
theorem deterministic (M : Machine Op) (p : Body Op Γ R) (g : Γ) :
    (listed (fun op a => (M op a).toList) p g).map (Search.Last p) =
      (p.run M g).1.toList := by
  induction p with
  | ret e => rfl
  | bind op e rest ih =>
    change List.map _ ((M op (e.get g)).toList.flatMap (fun x =>
      (listed (fun op a => (M op a).toList) rest (g,x)).flatMap (fun u =>
        [(⟨x,u⟩ : Search.Trace (.bind op e rest))]))) = _
    rw [Body.run]
    cases found : M op (e.get g) with
    | none => rfl
    | some x =>
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [← ih (g,x)]
      generalize listed _ rest (g,x) = xs
      induction xs with
      | nil => rfl
      | cons a xs tail =>
        simp only [List.flatMap_cons,List.singleton_append,List.map_cons]
        exact congrArg (List.cons (Search.Last rest a)) tail
  | branch e l r il ir =>
    simp only [listed,run,Body.run]
    cases tag : e.get g with
    | inl a =>
      change List.map _ ((listed (fun op a => (M op a).toList) l (g,a)).flatMap
        (fun x => [(Sum.inl (a,x) : Search.Trace (.branch e l r))])) =
        (l.run M (g,a)).1.toList
      rw [← il]
      generalize listed _ l (g,a) = xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons,List.singleton_append,List.map_cons]
        exact congrArg (List.cons (Search.Last l x)) ih
    | inr b =>
      change List.map _ ((listed (fun op a => (M op a).toList) r (g,b)).flatMap
        (fun x => [(Sum.inr (b,x) : Search.Trace (.branch e l r))])) =
        (r.run M (g,b)).1.toList
      rw [← ir]
      generalize listed _ r (g,b) = xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons,List.singleton_append,List.map_cons]
        exact congrArg (List.cons (Search.Last r x)) ih

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Interpretation
