module

public import Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck
public import Mettapedia.GSLT.Compilation.EvaluationPortSelection
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring

/-! # A persistent store of directional first-order equations

The fixed declaration table maps source rule ordinals to distinct live
occurrences. An occurrence stores the two patterns as inert syntax. Reading
the occurrence checks those patterns against the declaration, including when
several occurrences have identical contents.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation
open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open Control.AuthoredEvaluation (Machine attempt)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
local instance : DecidableEq Tree := fun a b => decidable_of_iff _ (Mettapedia.Algorithms.Compression.FramedTree.encode_injective.eq_iff (a := a) (b := b))
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication (Store)
open EvaluationMetagraphValues (tree term_tree term?)

def stored (lhs rhs : Pattern) := tree (.apply "=" [lhs,rhs])

def read? (atom : Tree) : Option (Pattern × Pattern) := do
  let .apply "=" [lhs,rhs] ← term? atom | none
  return (lhs,rhs)

@[simp] theorem read_stored (lhs rhs : Pattern) : read? (stored lhs rhs) = some (lhs,rhs) := by
  simp [read?,stored,term_tree,pure]

structure Snapshot (O : Type) (l : LanguageDef.Source) where
  occurrence : Fin l.rewrites.length → O
  unique : Function.Injective occurrence

def Snapshot.Held {O : Type} [DecidableEq O] {l : LanguageDef.Source} (snap : Snapshot O l) (st : Store O) : Prop :=
  ∀ i, snap.occurrence i ∈ st.live ∧ st.label (snap.occurrence i) = stored l.rewrites[i].left l.rewrites[i].right

def designated {O : Type} [DecidableEq O] {l : LanguageDef.Source} (snap : Snapshot O l) (st : Store O)
    (i : Fin l.rewrites.length) : Option (Pattern × Pattern) := do
  if snap.occurrence i ∉ st.live then none else
    let body := st.label (snap.occurrence i)
    let pair ← read? body
    if stored pair.1 pair.2 = body ∧ pair = (l.rewrites[i].left,l.rewrites[i].right) then some pair else none

theorem designated_iff {O : Type} [DecidableEq O] {l : LanguageDef.Source} (snap : Snapshot O l) (st : Store O)
    (i : Fin l.rewrites.length) (a b : Pattern) :
    designated snap st i = some (a,b) ↔ snap.occurrence i ∈ st.live ∧
      st.label (snap.occurrence i) = stored a b ∧ (a,b) = (l.rewrites[i].left,l.rewrites[i].right) := by
  constructor
  · intro found
    unfold designated at found
    split at found
    · contradiction
    · rename_i live
      dsimp only at found
      cases parsed : read? (st.label (snap.occurrence i)) with
      | none => simp [parsed] at found
      | some pair =>
        rw [parsed] at found
        change (if stored pair.1 pair.2 = st.label (snap.occurrence i) ∧ pair = (l.rewrites[i].left,l.rewrites[i].right) then some pair else none) = some (a,b) at found
        split at found
        · rename_i checked
          cases Option.some.inj found
          exact ⟨by simpa using live,checked.1.symm,checked.2⟩
        · contradiction
  · rintro ⟨live,body,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp eq
    simp [designated,live,body]

def instances (lhs rhs data : Pattern) : List (Bindings × Pattern) :=
  (matchPattern lhs data).map (fun b => (b,applyBindings b rhs))

theorem attempts_exact {m : Machine} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : Engine.RelationEnv) (i : Fin m.language.rewrites.length) (data : Pattern) :
    attempt env m.language data i =
      (instances m.language.rewrites[i].left m.language.rewrites[i].right data).map
        (fun pair => (Witness.rule i pair.1 [],pair.2)) := by
  let r := m.language.rewrites[i]
  have present : r ∈ m.language.rewrites := List.getElem_mem i.isLt
  obtain ⟨quiet,none,left⟩ := ordinary.direct r present
  obtain ⟨_,_,right⟩ := fo r present
  simp only [attempt,List.getElem?_eq_getElem i.isLt]
  change ((matchRule r data).flatMap (fun b => (premisesAtUsing env m.language (fun _ => []) (captureSites r) b r.premises).filterMap
    (fun entry => (ruleReduct? r entry.2).map fun out => (Witness.rule i b entry.1,out)))) =
      (instances r.left r.right data).map _
  rw [matchRule_eq_matchPattern (leftByCapture_of_binderFree none left)]
  simp [instances,quiet,premisesAtUsing,ruleReduct?_of_undeclared none (keepsCaptures_of_premiseFree quiet left),
    applyBindingsScoped_zero_of_binderFree _ _ _ right.binderFree,List.map_map,Function.comp_def]

  generalize matchPattern r.left data = bs
  induction bs with
  | nil => rfl
  | cons h t ih => simp [ih]

#print axioms designated_iff
#print axioms attempts_exact
end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
