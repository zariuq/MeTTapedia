module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedCheckers

/-!
# Without any sort the computed checker accepts more

`Page.accepted_iff` asks for some sort of the page. This page has none, and the theorem fails for it.

Its one inference is `Any[S] . x:S |- holds()`: if there is some `x` of some sort `S`, it concludes `holds()`. There is no
sort to choose for `S`, so `holds()` is not derivable (`not_derivable`). The vocabulary with proofs has the new sort
`Proof`, and with it the sort `Proof -> Proof` with the term `^x. x`. So the checker accepts a proof of `holds()`
(`accepted`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NoSorts

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open SuppliedJudgments (answer)
open RecordedProofs (Known)
open FamilyFormation (DerivesWith derivesWith_closed)

/-- No sorts at all. -/
def sorts : Sorts := fun _ => none

/-- A sort expression without parameters needs a declared sort. -/
theorem not_formed : ∀ s : SortExpr Empty, s.formed sorts (fun x => x.elim) = false
  | .param x => x.elim
  | .con _ _ => rfl
  | .arrow a _ => by rw [SortExpr.formed, not_formed a, Bool.false_and]
  | .multiBinder a => by rw [SortExpr.formed, not_formed a]
  | .collection _ a => by rw [SortExpr.formed, not_formed a]

theorem no_sort (s : Ty sorts Empty) : False := by
  obtain ⟨s, formed⟩ := s
  have names : (fun _ : Empty => true) = fun x => x.elim := funext nofun
  rw [names, not_formed s] at formed
  exact Bool.false_ne_true formed

/-- No operations. -/
def constructors : Schemes sorts Constructor := ⟨Empty, nofun⟩

/-- One judgment `holds()`. -/
def judgments : Schemes sorts Relation where
  Site := Unit
  entry _ := ⟨[], .nil, ⟨"holds", [], []⟩⟩

/-- `holds()`. The judgment has no sort parameters, so `τ` has nothing to choose. -/
def given {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend constructors) V)} {Γ : List (Ty sorts V)}
    (τ : Parameter [] → Ty sorts V) : JudgmentAt (arities (CollectionSplices.extend constructors) judgments V) B Γ :=
  ⟨⟨(), τ⟩, .nil⟩

/-- The page with the inference `Any[S] . x:S |- holds()`. -/
def page : Page constructors judgments (claims sorts) where
  Site := Unit
  Parameters _ := Unit
  frame _ := ⟨Unit, fun _ => ([], .param ())⟩
  asks _ := []
  checks _ := []
  conclusion _ := plain (given nofun)

instance (s : page.Site) : DecidableEq (page.Parameters s) := inferInstanceAs (DecidableEq Unit)
instance (s : page.Site) : DecidableEq (page.frame s).Names := inferInstanceAs (DecidableEq Unit)

def spelling : page.Spelling where
  label _ := "proof:Any"
  names _ := ["S"]
  distinct _ := by decide
  read _ _ := ()
  write _ _ := ⟨"S", List.mem_singleton_self _⟩
  read_write _ _ := rfl

/-- Nothing has to be recorded apart from what the page forces. -/
def nothing : ∀ s, Known (page.Parameters s) (page.frame s).Names := fun _ => ⟨[], []⟩

variable {B : Frame (Constructor.signature (CollectionSplices.extend constructors) Empty)}

/-- **`holds()` is not derivable**, since there is no sort for `S`. -/
theorem not_derivable (C : GuardedPremises.Interpretation B) :
    ¬ DerivesWith page.logic B C (equality.instances judgments) ⟨[], [], plain (given nofun)⟩ := by
  intro derived
  rcases derived (fun q => q.hypotheses ≠ [] ∨ ∃ e, q.conclusion.head.index = .inr e)
    ((page.closed_logic B C _).mpr ⟨fun mem => .inl (List.ne_nil_of_mem mem), fun _ _ σ _ _ _ _ => (no_sort (σ ())).elim⟩)
    (by rintro _ _ ⟨_, _⟩ _; exact .inr ⟨_, rfl⟩) with some | ⟨e, test⟩
  · exact some rfl
  · cases test

variable {name : String}

/-- **The checker accepts a proof of it**, with the sort `Proof -> Proof` for `S` and `^x. x` for `x`. -/
theorem accepted (fresh : sorts name = none)
    (C : GuardedPremises.Interpretation (movedFrame (page.included fresh nothing spelling) B)) :
    ∃ p, DerivesWith (page.computed fresh nothing spelling) (movedFrame (page.included fresh nothing spelling) B) C
      (Laws.instances (tests := weakened (extends_withSort fresh) (claims sorts)) equality _)
      ⟨[], [], asked p (page.declaredThere fresh nothing spelling (B := B) (Γ := []) (given nofun))⟩ := by
  refine ((page.enlarged fresh nothing spelling).derives_iff (page.writing fresh nothing spelling).proofs C _
    equality_stable [] _).mp ?_
  obtain ⟨closed, _⟩ := derivesWith_closed (page.enlarged fresh nothing spelling).logic
    (movedFrame (page.included fresh nothing spelling) B) C
    (Laws.instances (tests := weakened (extends_withSort fresh) (claims sorts)) equality _)
  have rules := ((page.enlarged fresh nothing spelling).closed_logic _ C _).mp closed
  let proofs := (Page.proofSort sorts name).at Empty
  have made := rules.rule () (Ω := []) (fun _ => proofs.arrow proofs) (fun _ => identity _ proofs) []
    (fun _ mem => nomatch mem) (fun _ mem => nomatch mem)
  let stated (τ : Parameter [] → Ty (withSort sorts name) Empty) :
      JudgmentAt (arities (CollectionSplices.extend (page.vocabulary fresh nothing spelling))
        (table (weakened (extends_withSort fresh) judgments) (weakened (extends_withSort fresh) (claims sorts))) Empty)
        (movedFrame (page.included fresh nothing spelling) B) [] := ⟨⟨.inl (), τ⟩, .nil⟩
  have same : ∀ τ τ', stated τ = stated τ' := fun _ _ => congrArg stated (funext nofun)
  exact cast (congrArg (fun j => DerivesWith _ _ C _ ⟨[], [], j⟩) (same _ _)) made

/-- **So the theorem needs some sort.** -/
theorem checker_accepts_more (fresh : sorts name = none) (C : GuardedPremises.Interpretation B)
    (C' : GuardedPremises.Interpretation (movedFrame (page.included fresh nothing spelling) B)) :
    ¬ (DerivesWith page.logic B C (equality.instances judgments) ⟨[], [], plain (given nofun)⟩ ↔
      ∃ p, DerivesWith (page.computed fresh nothing spelling) (movedFrame (page.included fresh nothing spelling) B) C'
        (Laws.instances (tests := weakened (extends_withSort fresh) (claims sorts)) equality _)
        ⟨[], [], asked p (page.declaredThere fresh nothing spelling (B := B) (Γ := []) (given nofun))⟩) :=
  fun same => not_derivable C (same.mpr (accepted fresh C'))

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NoSorts
