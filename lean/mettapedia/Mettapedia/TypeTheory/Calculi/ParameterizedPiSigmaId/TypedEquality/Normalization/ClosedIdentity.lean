module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.AlgorithmSoundness

/-!
# Closed identity proofs without rigid declarations

Inspection may descend through any number of constructor fields.
A blocked typed computation then contains a smaller typed blocker
in the very same context. This argument uses no global uniqueness
of proofs and does not apply to open contexts or opaque assumptions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ClosedIdentity

open Mettapedia.TypeTheory.UniverseLevel (LevelOrder)
variable {H L : Type} [LevelOrder L] {S : Setting H L}
    {R : Rules H} {roles : Roles H} {n : Nat} {Γ : Ctx H n}
    {c : DeclName} {xs : List (Tm H n)} {x T : Tm H n}

def Inputs (R : Rules H) (Γ : Ctx H n) (xs : List (Tm H n)) :=
  ∀ x ∈ xs, ∃ A, Typed R Γ x A

theorem spine (d : Typed R Γ (appSpine (.const c) xs) T) :
    (∃ type, R.constantType c = some type) ∧ Inputs R Γ xs := by
  induction xs using List.reverseRecOn generalizing T with
  | nil =>
    rw [appSpine_nil] at d
    obtain ⟨D,_,decl,_,_,_⟩ := Typed.generation d
    exact ⟨⟨D,decl⟩,fun _ e => (List.not_mem_nil e).elim⟩
  | append_singleton before a ih =>
    rw [appSpine_concat] at d
    obtain ⟨A,B,f,t,_⟩ := Typed.generation d
    obtain ⟨decl,old⟩ := ih f
    refine ⟨decl,?_⟩
    intro x h
    rcases List.mem_append.mp h with e | e
    · exact old _ e
    obtain rfl := List.mem_singleton.mp e
    exact ⟨A,t⟩


theorem fields {a : Tm H n} {key : InspectKey}
    (d : Typed R Γ a T) (v : ConstructorView roles a key xs) : Inputs R Γ xs := by
  cases v with
  | spine => exact (spine d).2
  | refl a =>
    obtain ⟨A,t,_⟩ := Typed.generation d
    intro x h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨A,t⟩

theorem focused {tree : InspectTree} {k : Inspection} {ys : List (Tm H n)} {y : Tm H n}
    (f : tree.Focus roles xs ys k x y) (args : Inputs R Γ xs) :
    ∃ A, Typed R Γ x A := by
  induction f with
  | here => exact args _ (List.mem_append_right _ List.mem_cons_self)
  | headForm _ _ _ ih => exact ih args
  | constructor _ _ _ view _ _ ih =>
    obtain ⟨_,t⟩ := args _ (List.mem_append_right _ List.mem_cons_self)
    apply ih
    intro u mem
    rcases List.mem_append.mp mem with e | e
    · rcases List.mem_append.mp e with l | fs
      · exact args u (List.mem_append_left _ l)
      exact fields t view u fs
    exact args u (List.mem_append_right _ (List.mem_cons_of_mem _ e))

def NoRigid (R : Rules H) (roles : Roles H) :=
  ∀ {c D}, R.constantType c = some D → roles c ≠ .rigid


theorem no_neutral (pure : NoRigid R roles) (nx : Neutral roles x)
    (closed : n = 0) (d : Typed R Γ x T) : False := by
  induction nx generalizing T with
  | var i => subst n; exact i.elim0
  | app _ ih =>
    obtain ⟨_,_,f,_,_⟩ := Typed.generation d
    exact ih f
  | fst _ ih | snd _ ih =>
    obtain ⟨_,_,t,_⟩ := Typed.generation d
    exact ih t
  | rigid _ role =>
    obtain ⟨_,decl⟩ := (spine d).1
    exact pure decl role
  | stuck _ _ focus _ _ ih =>
    obtain ⟨_,t⟩ := focused focus (spine d).2
    exact ih t

variable (laws : S.E.Laws S.R S.roles) (constants : SemanticConstants S)
    (pure : NoRigid S.R S.roles)

include laws constants pure

theorem canonical {A a b p : Tm H 0} (proof : Typed S.R .nil p (.id A a b)) :
    ∃ z, RedTm S.R S.roles .nil p (.refl z) (.id A a b) := by
  obtain ⟨r,h⟩ := Typed.reducible laws constants proof .nil
  obtain ⟨q,eq,_⟩ := Reducible.id_view r
  rw [eq] at h
  obtain ⟨nf,step,_,form⟩ := h
  rcases form with ⟨z,rfl,_⟩ | ⟨neutral,_⟩
  · exact ⟨z,step⟩
  exact (no_neutral pure neutral rfl step.target).elim

theorem endpoints {A a b p : Tm H 0} (proof : Typed S.R .nil p (.id A a b)) :
    Equal S.R .nil a b A ∧ Equal S.R .nil p (.refl a) (.id A a b) := by
  obtain ⟨z,red⟩ := canonical laws constants pure proof
  obtain ⟨B,_,le⟩ := Typed.generation red.target
  have facts : FormFacts S.R S.roles := .ofSemantic laws constants
  have same := TypeLe.id_eq facts le (Typed.isType proof .nil) .nil
  obtain ⟨base,left,right⟩ := TypeEq.id_injective facts same .nil
  have za := Equal.convType left base
  have zb := Equal.convType right base
  have ztyped := (Equal.typed (S := S) za .nil).1
  obtain ⟨u,hu,tA⟩ := Typed.isType (S := S) ztyped .nil
  exact ⟨.trans (.symm za) zb,
    .trans red.equal (.convEq (.reflCong za) (.idCong (.refl tA) hu za zb) hu)⟩

theorem closed_unique {A a b p q : Tm H 0}
    (tp : Typed S.R .nil p (.id A a b)) (tq : Typed S.R .nil q (.id A a b)) :
    Equal S.R .nil p q (.id A a b) :=
  .trans (endpoints laws constants pure tp).2 (.symm (endpoints laws constants pure tq).2)

/-- Closed existence detects judgmental equality under these hypotheses.
It is not a conversion rule in the context of an assumed identity. -/
theorem inhabited_iff {A a b : Tm H 0} :
    (∃ p, Typed S.R .nil p (.id A a b)) ↔ Equal S.R .nil a b A := by
  constructor
  · rintro ⟨p,hp⟩
    exact (endpoints laws constants pure hp).1
  · intro e
    have ta := (Equal.typed (S := S) e .nil).1
    obtain ⟨u,hu,ty⟩ := Typed.isType (S := S) ta .nil
    exact ⟨.refl a, .conv (.reflIntro ta) (.idCong (.refl ty) hu (.refl ta) e) hu⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ClosedIdentity
