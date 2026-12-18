module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionOccurrences

/-!
# Typed submission of a scoped source proof at a receiving program
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Judgments.Meaning (Assign Leaf slots)
open Patterns.Closed (Proposal Checked CheckedList Sorted entered issue_checked)
open CoreReduction (telescopeDepth)

namespace Arrow

variable {P Q : Stage} (f : Arrow P Q) {Γ : List TypeExpr}

theorem depth (A : TypeExpr) : telescopeDepth (f.sort A) = telescopeDepth A := by
  induction A with
  | arrow A B _ ih =>
    cases A <;> simp only [sort,mapTypeExpr,telescopeDepth] at ih ⊢ <;> omega
  | _ => rfl

theorem typed {a : Assign Pattern} {b : String × TypeExpr} (known : Sorted P.program Γ a b) :
    Sorted Q.program (Γ.map f.sort) (assignment f.symbols a) (b.1,f.sort b.2) := by
  obtain ⟨x,seen,typed⟩ := known
  refine ⟨f.term x,?_,?_⟩
  · simp only [assignment,seen,Option.map_some,f.depth]
    rfl
  · dsimp only
    rw [f.depth]
    have moved := f.base.syntaxMap.terms.typed typed
    rw [abstracted] at moved
    exact moved

theorem enters (Γ : List TypeExpr) (l : Leaf) :
    entered (Γ.map f.sort) (leaf f.symbols l) = (entered Γ l).map f.sort := by
  simp only [entered,leaf,mapTypeContext,List.map_append,List.map_map]
  rfl

/-- Sortedness also moves for every supplied body over its own
telescope, including bodies in the branches of a local assumption. -/
theorem typed_tree (n : Nat) {c : P.receipt}
    (valid : Checked P.program .empty Γ c) :
    Checked Q.program .empty (Γ.map f.sort) (f.forward n c) := by
  refine Checked.rec
    (motive_1 := fun Γ c _ => Checked Q.program .empty (Γ.map f.sort) (f.forward n c))
    (motive_2 := fun Γ cs ls _ => CheckedList Q.program .empty (Γ.map f.sort)
      (cs.map (f.forward n)) (ls.map (leaf f.symbols))) ?_ ?_ ?_ ?_ valid
  · intro Γ i
    rw [forward]
    exact .localAt _
  · intro Γ i a k cs r atI sorted _ later
    erw [forward]
    refine .rule (f.rule atI) ?_ ?_
    · intro formal member
      obtain ⟨b,known,rfl⟩ := List.mem_map.mp member
      exact f.typed (sorted b known)
    · rw [premises]
      exact later
  · intro Γ
    exact .nil
  · intro Γ c cs l ls _ _ first rest
    refine .cons ?_ rest
    rw [f.enters]
    exact first

def submit (Γ : List TypeExpr) (q : P.goal) (script : Proposal) (k n : Nat) :
    Option Q.receipt := do
  guard ((show Nat from q.vars) = Γ.length)
  let c ← Patterns.Closed.issue P.program .empty k Γ script
  if f.check q c n then some (f.forward n c) else none

theorem submitted {q : P.goal} {script : Proposal} {k n : Nat} {e : Q.receipt}
    (ok : f.submit Γ q script k n = some e) :
    q.vars = Γ.length ∧ ∃ c, Patterns.Closed.issue P.program .empty k Γ script = some c ∧
      e = f.forward n c ∧ Checked P.program .empty Γ c ∧
      Checked Q.program .empty (Γ.map f.sort) e ∧
      P.replay c q ∧ Q.replay e (f.goal q) ∧ f.enabled c := by
  unfold submit at ok
  obtain ⟨_,width,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,made,seen⟩ := Option.bind_eq_some_iff.mp done
  unfold guard at width
  split at width <;> try contradiction
  split at seen <;> try contradiction
  rename_i checked
  cases seen
  have original := issue_checked made
  obtain ⟨accepted,mapped⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨by assumption,c,made,rfl,original,f.typed_tree n original,accepted,mapped,
    f.necessary accepted mapped⟩

#print axioms typed_tree
#print axioms submitted

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
