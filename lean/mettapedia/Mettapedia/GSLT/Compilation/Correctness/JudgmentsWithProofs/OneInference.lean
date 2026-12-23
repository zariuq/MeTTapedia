module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Legible
public import Mettapedia.GSLT.Compilation.Correctness.StructuralEquality

/-!
# Two ways of writing proofs for one page

The page has one inference: for every `x : T` it concludes `holds(x)`, without a premise. Its proofs can be
written in many ways, and `Page.derives_iff` holds for each of them.

* `silent`: every proof is the constant `ok`. Then `ok` is a proof of `holds(a)` and also of `holds(b)`
  (`silent_holds`), so these proofs do not show what they have to show (`silent_does_not_show`). A page with
  such proofs says what is provable, and it is no checker.
* `spoken`: the proof of `holds(x)` is `rule(x)`. The unknown `x` is recorded, since no premise and no proof
  determines it, and a proof determines its statement (`spoken_shows`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.OneInference

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (Known)

/-- Two sorts without parameters. -/
def sorts : Sorts := fun name => if name = "T" ∨ name = "Proof" then some 0 else none

abbrev T (V : Type) : Ty sorts V := .con "T" [] (show sorts "T" = some 0 by decide)

def P : ProofSort sorts := ⟨"Proof", by decide⟩

/-- Two objects `a` and `b`, and two ways of writing a proof. -/
inductive Name
  | a | b | ok | rule
  deriving DecidableEq

def constructors : Schemes sorts Constructor where
  Site := Name
  entry
    | .a => ⟨[], .nil, ⟨"a", [], T _, []⟩⟩
    | .b => ⟨[], .nil, ⟨"b", [], T _, []⟩⟩
    | .ok => ⟨[], .nil, ⟨"ok", [], P.at _, []⟩⟩
    | .rule => ⟨[], .nil, ⟨"rule", [⟨"x", [], T _⟩], P.at _, []⟩⟩

/-- One judgment `holds(x)`. -/
def judgments : Schemes sorts Relation where
  Site := Unit
  entry _ := ⟨[], .nil, ⟨"holds", [⟨"x", [], T _⟩], []⟩⟩

def noTests : Schemes sorts Relation where
  Site := Empty
  entry := nofun

/-- The unknown `x`. -/
abbrev unknowns : Frame (Constructor.signature (CollectionSplices.extend constructors) Empty) where
  Names := Unit
  arity _ := ([], T _)

/-- `holds(x)`, for a term `x`. The judgment has no sort parameters, so `τ` has nothing to choose. -/
def given {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend constructors) V)} {Γ : List (Ty sorts V)}
    (τ : Parameter [] → Ty sorts V) (x : Term (ParameterTerms (CollectionSplices.extend constructors) B) Γ (T V)) :
    JudgmentAt (arities (CollectionSplices.extend constructors) judgments V) B Γ :=
  ⟨⟨(), τ⟩, .cons (bs := []) x .nil⟩

@[inherit_doc given]
abbrev holds {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend constructors) V)}
    {Γ : List (Ty sorts V)} (x : Term (ParameterTerms (CollectionSplices.extend constructors) B) Γ (T V)) :=
  given nofun x

/-- The page. -/
def page : Page constructors judgments noTests where
  Site := Unit
  Parameters _ := Empty
  frame _ := unknowns
  asks _ := []
  checks _ := []
  conclusion _ := plain (holds (atOwn unknowns ()))

instance (s : page.Site) : DecidableEq (page.Parameters s) := inferInstanceAs (DecidableEq Empty)
instance (s : page.Site) : DecidableEq (page.frame s).Names := inferInstanceAs (DecidableEq Unit)

/-- Nothing has to be recorded apart from what the page forces. -/
def nothing : ∀ s, Known (page.Parameters s) (page.frame s).Names := fun _ => ⟨[], []⟩

/-! ## Proofs that show their inference -/

/-- `rule(x)` for `holds(x)`. -/
def spoken : page.Operations P nothing where
  operation _ _ := ⟨.inl .rule, nofun⟩
  result _ _ := rfl
  shown _ := [.inl ()]
  arity _ _ := rfl
  distinct _ _ _ _ _ := rfl
  sorts _ _ u _ := nomatch u
  terms _ _ _ := List.mem_singleton.mpr rfl
  premises _ k := nomatch k

theorem spoken_shows (B : Frame (Constructor.signature (CollectionSplices.extend constructors) Empty)) :
    page.Shows nothing B spoken.proofs :=
  spoken.legible.shows B

/-! ## Proofs that say nothing -/

section Constants
variable {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend constructors) V)}
  {Γ : List (Ty sorts V)} (τ : Parameter [] → Ty sorts V)

/-- The constant proof. -/
def ok : Term (ParameterTerms (CollectionSplices.extend constructors) B) Γ (P.at V) :=
  .op (S := ParameterTerms (CollectionSplices.extend constructors) B)
    (.inl ⟨.declared (cs := CollectionSplices.extend constructors) ⟨.inl .ok, τ⟩, rfl⟩) .nil

/-- The object `a`. -/
def a : Term (ParameterTerms (CollectionSplices.extend constructors) B) Γ (T V) :=
  .op (S := ParameterTerms (CollectionSplices.extend constructors) B)
    (.inl ⟨.declared (cs := CollectionSplices.extend constructors) ⟨.inl .a, τ⟩, rfl⟩) .nil

/-- The object `b`. -/
def b : Term (ParameterTerms (CollectionSplices.extend constructors) B) Γ (T V) :=
  .op (S := ParameterTerms (CollectionSplices.extend constructors) B)
    (.inl ⟨.declared (cs := CollectionSplices.extend constructors) ⟨.inl .b, τ⟩, rfl⟩) .nil
end Constants

/-- `ok` for `holds(x)`. -/
def silent : page.Proofs P where
  answer _ := asked (ok nofun) (holds (atOwn (extended unknowns (page.proofs P ())) (.inl ())))
  forgets _ := rfl

variable {B : Frame (Constructor.signature (CollectionSplices.extend constructors) Empty)}
  {C : GuardedPremises.Interpretation B} {E : Laws noTests B}

/-- **The constant is a proof of `holds(x)` for every term `x`.** -/
theorem silent_holds (x : Term (ParameterTerms (CollectionSplices.extend constructors) B) [] (T Empty)) :
    page.Derivable silent B C E ⟨[], [], asked (ok nofun) (holds x)⟩ := by
  obtain ⟨closed, _⟩ := FamilyFormation.derivesWith_closed (page.checker silent) B C (E.instances (withProofs P judgments))
  have rules := (page.closed_checker B C silent _).mp closed
  have made := rules.rule () (Ω := []) nofun (fun _ => x) (fun k => nomatch k) [] (fun k => nomatch k)
    (fun c mem => nomatch mem)
  let σ : Empty → Ty sorts Empty := nofun
  let θ : page.Values B [] () σ := fun _ => x
  have read := read_atOwn (rs := table judgments noTests) (B := B) (extended unknowns (page.proofs P ())) σ
    (page.values (P := P) θ (fun k => nomatch k)) (.inl ())
  refine cast (congrArg (fun j => page.Derivable silent B C E ⟨[], [], j⟩) ?_) made
  refine (answer_read (rs := table (withProofs P judgments) noTests) _ _ _).trans ?_
  refine (read_asked σ (page.values (P := P) θ (fun k => nomatch k)) [] _ _).trans ?_
  have same : (Ty.subst σ ∘ nofun : Parameter [] → Ty sorts Empty) = nofun := funext nofun
  exact (congrArg (fun x => asked (ok (Ty.subst σ ∘ nofun)) (given (Ty.subst σ ∘ nofun) x)) read).trans
    (congrArg (fun τ => asked (ok τ) (given τ x)) same)

/-- **So these proofs do not show what they have to show**, whatever is recorded. -/
theorem silent_does_not_show (rest : ∀ s, Known (page.Parameters s) (page.frame s).Names) :
    ¬ page.Shows rest B silent := by
  intro shows
  have : DecidableEq B.Names := Classical.decEq _
  have : DecidableEq constructors.Site := inferInstanceAs (DecidableEq Name)
  have same := page.statement_unique (C := ⟨PremiseValues.canonical _, fun _ => .none⟩) (E := fun _ _ _ => False) shows .nil
    (silent_holds (a nofun)) (silent_holds (b nofun))
  cases same

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.OneInference
