module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.RecordedEquality

/-!
# A name with an argument

`Page.accepted_withEqualities_iff` asks that the names of the frame take no arguments. Here is a frame with a name `f`
that takes one, and with two names `x` and `y`. The page has no inferences at all. From the hypothesis `x == y` the laws
of equality derive `f(x) == f(y)` (`derived`). The inferences that a page can write with unknowns do not derive it
(`not_derived`): there is one for every operation of the page, but none for `f`. So the checker of proofs that show
their equalities does not accept this sequent (`not_accepted`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NamesWithArguments

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (Known)
open FamilyFormation (DerivesWith)

/-- No declared sorts. Terms are written over one sort parameter. -/
abbrev sorts : Sorts := fun _ => none

/-- No declared operations. -/
abbrev constructors : Schemes sorts Constructor := ⟨Empty, nofun⟩

/-- No declared judgments. -/
abbrev judgments : Schemes sorts Relation := ⟨Empty, nofun⟩

/-- The page without inferences. -/
def page : Page constructors judgments (claims sorts) where
  Site := Empty
  Parameters := nofun
  frame := nofun
  asks := nofun
  checks := nofun
  conclusion := nofun

/-- The names. -/
inductive Name where
  | f
  | x
  | y

/-- The sort. -/
abbrev a : Ty sorts Unit := .param ()

/-- `f` takes an argument, `x` and `y` do not. -/
abbrev frame : Frame (Constructor.signature (CollectionSplices.extend constructors) Unit) where
  Names := Name
  arity
    | .f => ([a], a)
    | .x => ([], a)
    | .y => ([], a)

abbrev signature := ParameterTerms (CollectionSplices.extend constructors) frame

/-- A name as an operation. -/
abbrev named (n : Name) : signature.Op (frame.arity n).2 := .inr (.mk n)

def x {Γ : List (Ty sorts Unit)} : Term signature Γ a := .op (named .x) .nil

def y {Γ : List (Ty sorts Unit)} : Term signature Γ a := .op (named .y) .nil

def f {Γ : List (Ty sorts Unit)} (t : Term signature Γ a) : Term signature Γ a :=
  .op (named .f) (.cons (bs := []) t .nil)

/-- `x == y` as a hypothesis, `f(x) == f(y)` as the conclusion. -/
def sequent : Query (table judgments (claims sorts)) frame := ⟨[], [tested (equal x y)], tested (equal (f x) (f y))⟩

/-- **The laws of equality derive it.** -/
theorem derived (C : GuardedPremises.Interpretation frame) :
    DerivesWith page.logic frame C (equality.instances judgments) sequent := by
  intro D closed laws
  have rules := (page.closed_logic frame C D).mp closed
  refine laws _ _ (.mk [tested (equal x y)] (.congr (named .f) (.cons (bs := []) x .nil) (.cons (bs := []) y .nil)))
    fun q mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  exact rules.hypothesis List.mem_cons_self

/-! ## Terms in which `x` and `y` are the same, except below `f` -/

mutual
/-- Put `y` for `x`, but not in an argument of `f`. -/
def merged : {Γ : List (Ty sorts Unit)} → {s : Ty sorts Unit} → Term signature Γ s → Term signature Γ s
  | _, _, .var v => .var v
  | _, _, .op (.inl o) ts => .op (.inl o) (mergedArgs ts)
  | _, _, .op (.inr (.mk Name.f)) ts => .op (named .f) ts
  | _, _, .op (.inr (.mk Name.x)) _ => y
  | _, _, .op (.inr (.mk Name.y)) ts => .op (named .y) ts

def mergedArgs : {Γ : List (Ty sorts Unit)} → {ps : List (List (Ty sorts Unit) × Ty sorts Unit)} →
    Args signature ps Γ → Args signature ps Γ
  | _, _, .nil => .nil
  | _, _, .cons t ts => .cons (merged t) (mergedArgs ts)
end

mutual
theorem merged_rename : {Γ Δ : List (Ty sorts Unit)} → {s : Ty sorts Unit} → (r : Ren signature Γ Δ) →
    (t : Term signature Γ s) → merged (rename r t) = rename r (merged t)
  | _, _, _, _, .var _ => rfl
  | _, _, _, r, .op (.inl o) ts => congrArg (Term.op (S := signature) (.inl o)) (mergedArgs_rename r ts)
  | _, _, _, _, .op (.inr (.mk Name.f)) _ => rfl
  | _, _, _, _, .op (.inr (.mk Name.x)) _ => rfl
  | _, _, _, _, .op (.inr (.mk Name.y)) _ => rfl

theorem mergedArgs_rename : {Γ Δ : List (Ty sorts Unit)} → {ps : List (List (Ty sorts Unit) × Ty sorts Unit)} →
    (r : Ren signature Γ Δ) → (ts : Args signature ps Γ) → mergedArgs (renameArgs r ts) = renameArgs r (mergedArgs ts)
  | _, _, _, _, .nil => rfl
  | _, _, _, r, .cons t ts => congrArg₂ Args.cons (merged_rename _ t) (mergedArgs_rename r ts)
end

/-- An argument together with its place. -/
abbrev Placed (Γ : List (Ty sorts Unit)) := (p : List (Ty sorts Unit) × Ty sorts Unit) × Term signature (p.1 ++ Γ) p.2

/-- Two arguments are the same. -/
def Agree {Γ : List (Ty sorts Unit)} : {ps : List (List (Ty sorts Unit) × Ty sorts Unit)} → Args signature ps Γ → Prop
  | _, .cons (bs := bs) (s := s) l (.cons (bs := bs') (s := s') r .nil) => (⟨(bs, s), l⟩ : Placed Γ) = ⟨(bs', s'), r⟩
  | _, _ => True

theorem agree_rename {Γ Δ : List (Ty sorts Unit)} (ρ : Ren signature Γ Δ) :
    {ps : List (List (Ty sorts Unit) × Ty sorts Unit)} → (xs : Args signature ps Γ) → Agree xs → Agree (renameArgs ρ xs)
  | _, .cons _ (.cons _ .nil), same =>
      congrArg (fun p : Placed Γ => (⟨p.1, rename (liftRen ρ p.1.1) p.2⟩ : Placed Δ)) same
  | _, .nil, _ => trivial
  | _, .cons _ .nil, _ => trivial
  | _, .cons _ (.cons _ (.cons _ _)), _ => trivial

/-- A claim `l == r` holds if both sides are the same once `x` and `y` are merged. Nothing is asked of other claims. -/
def Holds {Γ : List (Ty sorts Unit)} :
    JudgmentAt (arities (CollectionSplices.extend constructors) (table judgments (claims sorts)) Unit) frame Γ → Prop
  | ⟨⟨.inr (.holds .equation), _⟩, ts⟩ => Agree (mergedArgs ts)
  | _ => True

theorem holds_equal {Γ : List (Ty sorts Unit)} {s : Ty sorts Unit} (l r : Term signature Γ s) :
    Holds (tested (decl := judgments) (equal l r)) ↔ merged l = merged r :=
  ⟨fun same => eq_of_heq (Sigma.mk.inj (same : (⟨([], s), merged l⟩ : Placed Γ) = ⟨([], s), merged r⟩)).2,
    fun same => (congrArg (fun t => (⟨([], s), t⟩ : Placed Γ)) same :)⟩

theorem holds_renamed {Γ Δ : List (Ty sorts Unit)} (ρ : Ren signature Γ Δ) :
    ∀ j, Holds j → Holds (renamed (rs := table judgments (claims sorts)) ρ j)
  | ⟨⟨.inl e, _⟩, _⟩, _ => nomatch e
  | ⟨⟨.inr (.holds .equation), _⟩, ts⟩, same =>
      (congrArg Agree (mergedArgs_rename ρ ts)).mpr (agree_rename ρ _ same)
  | ⟨⟨.inr (.holds .step), _⟩, _⟩, _ => trivial
  | ⟨⟨.inr .path, _⟩, _⟩, _ => trivial
  | ⟨⟨.inr .apart, _⟩, _⟩, _ => trivial

theorem holds_weaken {Γ : List (Ty sorts Unit)} (bs : List (Ty sorts Unit)) (j) (holds : Holds (Γ := Γ) j) :
    Holds (j.weaken bs) :=
  (congrArg Holds (weaken_eq (rs := table judgments (claims sorts)) bs j)).mpr (holds_renamed _ j holds)

theorem merged_places {Γ : List (Ty sorts Unit)} : {ps : List (List (Ty sorts Unit) × Ty sorts Unit)} →
    (xs ys : Args signature ps Γ) →
      (∀ p ∈ places xs ys, Holds (tested (decl := judgments) p.2)) → mergedArgs xs = mergedArgs ys
  | _, .nil, .nil, _ => rfl
  | _, .cons _ xs, .cons _ ys, all => congrArg₂ Args.cons
      ((holds_equal _ _).mp (all _ List.mem_cons_self))
      (merged_places xs ys fun p mem => all p (List.mem_cons_of_mem _ mem))

/-- **The laws for the operations do not derive it.** -/
theorem not_derived (C : GuardedPremises.Interpretation frame) :
    ¬ DerivesWith page.logic frame C (operationEquality.instances judgments) sequent := by
  intro derived
  have result := derived (fun q => (∀ h ∈ q.hypotheses, Holds h) → Holds q.conclusion)
    ((page.closed_logic frame C _).mpr ⟨fun mem all => all _ mem, nofun⟩) (by
      rintro _ _ ⟨hs, law⟩ premises all
      rename_i Γ ps j
      have asked : ∀ p ∈ ps, Holds (tested (decl := judgments) p.2) := fun p mem =>
        premises _ (List.mem_map_of_mem mem) fun h inside => by
          obtain ⟨h, present, rfl⟩ := List.mem_map.mp inside
          exact holds_weaken p.1 h (all h present)
      cases law with
      | refl t => exact (holds_equal _ _).mpr rfl
      | symm l r => exact (holds_equal _ _).mpr ((holds_equal _ _).mp (asked _ List.mem_cons_self)).symm
      | trans l m r =>
          exact (holds_equal _ _).mpr (((holds_equal _ _).mp (asked _ List.mem_cons_self)).trans
            ((holds_equal _ _).mp (asked _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      | congr o xs ys =>
          exact (holds_equal _ _).mpr (congrArg (Term.op (S := signature) (.inl o)) (merged_places xs ys asked)))
    (fun h mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact (holds_equal _ _).mpr rfl)
  have same : f (Γ := []) x = f y := (holds_equal _ _).mp result
  cases same

/-! ## The checker -/

instance (s : page.Site) : DecidableEq (page.Parameters s) := nomatch s

instance (s : page.Site) : DecidableEq (page.frame s).Names := nomatch s

def spelling : page.Spelling where
  label := nofun
  names := nofun
  distinct := nofun
  read := nofun
  write := nofun
  read_write := nofun

/-- **The checker of proofs that show their equalities does not accept it.** So the condition on the names is needed. -/
theorem not_accepted (C : GuardedPremises.Interpretation frame)
    (C' : GuardedPremises.Interpretation (movedFrame (page.withEqualities.included (H := sorts) (name := "Proof") rfl
      (page.shownWithEqualities nofun) (page.spellingWithEqualities spelling)) frame)) :
    ¬ page.withEqualities.Accepted (name := "Proof") rfl (page.shownWithEqualities nofun)
      (page.spellingWithEqualities spelling) C' (noLaws _) (allProved sequent) := fun accepted =>
  not_derived C ((page.accepted_operations_iff rfl _ _ C' a sequent).mp accepted)

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NamesWithArguments
