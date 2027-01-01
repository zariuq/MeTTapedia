module

public import Mettapedia.GSLT.Compilation.SharedPortEvaluation
public import Mettapedia.GSLT.Compilation.IndexedQueryWitnesses
public import Batteries.Tactic.OpenPrivate
import all Mettapedia.GSLT.Control.QueryOccurrences

/-! # Fact identities in a shared node's answer table

An observer may ask which stored fact occurrences supplied an answer.
Absolute fact ordinals are kept with the rule witness. Reordering an
unrelated table is allowed when all consulted numbered relation rows
remain equal. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings matchPattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness stepsAt)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.QueryOccurrences (Fact Call Evidence choices derive provider)
open Control.AuthoredEvaluation (Machine)
open IndexedQueryWitnesses (frontier Supported alternatives)
open EvaluationMetagraphValues (tree term_tree term?)
open private choices_zip pick from Mettapedia.GSLT.Control.QueryOccurrences

def numbered (facts : List Fact) (name : String) := facts.zipIdx.filter fun row => row.1.1 == name

private theorem choices_numbered (facts : List Fact) (q : Call) (b : Bindings) :
    choices q b 0 facts = (numbered facts q.1).flatMap (pick q b) := by
  rw [choices_zip]
  unfold numbered
  generalize facts.zipIdx = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases key : x.1.1 = q.1
    · simp [key,ih]
    · simp [key,pick,ih]

private theorem evidence_numbered {old new_ : List Fact} (qs : List Call) (b : Bindings)
    (same : ∀ q ∈ qs, numbered old q.1 = numbered new_ q.1) : derive old qs b = derive new_ qs b := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih =>
    simp only [derive,choices_numbered,same q List.mem_cons_self]
    apply List.flatMap_congr
    rintro ⟨i,next⟩ _
    rw [ih next (fun a mem => same a (List.mem_cons_of_mem _ mem))]

def relationsAt (l : LanguageDef.Source) (calls : Nat → List Call) (s : Pattern) : List String :=
  (List.range l.rewrites.length).flatMap fun i => match l.rewrites[i]? with
    | none => []
    | some r => if (matchPattern r.left s).isEmpty then [] else (calls i).map Prod.fst

theorem numbered_replay {old new_ : List Fact} (l : LanguageDef.Source) (calls : Nat → List Call) (s : Pattern)
    (same : ∀ n ∈ relationsAt l calls s, numbered old n = numbered new_ n) :
    frontier old l calls s = frontier new_ l calls s := by
  unfold IndexedQueryWitnesses.frontier
  apply List.flatMap_congr
  intro i listed
  cases h : l.rewrites[i]? with
  | none => rfl
  | some r =>
    apply congrArg (List.map _)
    unfold alternatives
    apply List.flatMap_congr
    intro b matched
    apply congrArg (List.map _)
    apply evidence_numbered
    intro q found
    apply same
    apply List.mem_flatMap.mpr
    refine ⟨i,listed,?_⟩
    have nonempty : (matchPattern r.left s).isEmpty = false := List.isEmpty_eq_false_iff.mpr (fun empty => List.not_mem_nil (empty ▸ matched))
    simp only [h,nonempty,Bool.false_eq_true,ite_false]
    exact List.mem_map.mpr ⟨q,found,rfl⟩

/-- Test the numbered relation slices once each. Absolute ordinals are a
part of this observation, including when two rows have equal values. -/
def numberedCheck (old new_ : List Fact) (l : LanguageDef.Source) (calls : Nat → List Call) (s : Pattern) : Bool :=
  (relationsAt l calls s).eraseDups.all fun name => numbered old name == numbered new_ name

theorem numberedCheck_sound {old new_ : List Fact} (l : LanguageDef.Source) (calls : Nat → List Call) (s : Pattern)
    (accepted : numberedCheck old new_ l calls s = true) : frontier old l calls s = frontier new_ l calls s :=
  numbered_replay l calls s (fun n mem => beq_iff_eq.mp (List.all_eq_true.mp accepted n (List.mem_eraseDups.mpr mem)))

abbrev FactWitness := List Nat × Witness

def indexedCandidates (facts : List Fact) (l : LanguageDef.Source) (calls : Nat → List Call) (value : Tree) :
    List (FactWitness × Pattern) :=
  match term? value with
  | none => []
  | some s => (frontier facts l calls s).map fun (ids,w,t) => ((ids,w),t)

/-- Transfer a populated indexed entry to a new fact snapshot on the
same heap. A refusal leaves the caller free to run the ordinary miss. -/
def Memo.reuseNumbered? {l : LanguageDef.Source} {calls : Nat → List Call} {vs : List Tree}
    (old new_ : List Fact) (prior : Memo (indexedCandidates old l calls) vs)
    (now : Memo (indexedCandidates new_ l calls) vs) (i : Nat) :
    Option (Memo (indexedCandidates new_ l calls) vs) :=
  match found : prior.entries[i]?, at_ : vs[i]? with
  | some rows,some t =>
    match decode : term? t with
    | none => none
    | some s =>
      if agreement : numberedCheck old new_ l calls s = true then
        some (now.insert i t at_ rows (by
          obtain ⟨v,read,valid⟩ := prior.valid i rows found
          obtain rfl := Option.some.inj (read.symm.trans at_)
          rw [valid]
          simp only [indexedCandidates,decode,numberedCheck_sound l calls s agreement]))
      else none
  | _,_ => none

private theorem erase_replacements (root : Tree) (p : Path) (xs : List (FactWitness × Pattern)) :
    (replaceResults root p xs).map (fun (h,t) => (h.2,t)) =
      replaceResults root p (xs.map fun (h,t) => (h.2,t)) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨⟨ids,w⟩,s⟩ := e
    unfold replaceResults at ih ⊢
    cases get : replace? root p (tree s) <;> simp [get,ih]

theorem indexed_atPort {O : Type} [DecidableEq O] (m : Machine) (facts : List Fact) (calls : Nat → List Call)
    (accepted : ∀ i r, m.language.rewrites[i]? = some r → Supported r (calls i)) (w : World O)
    (o : O) (s : Pattern) (p : Path) (root : w.sees o = some (tree s))
    (c : Memo (indexedCandidates facts m.language calls) w.values) :
    (atPortUsing m w o p c).1.map (fun (w,v) => (w.2,v)) = edits m (provider facts) (tree s) p := by
  cases pick_ : selected m.spec.declaration s with
  | none => simp [atPortUsing,root,term_tree,pick_,edits]
  | some chosen =>
    obtain ⟨q,r⟩ := chosen
    by_cases same : q = p
    · subst q
      obtain ⟨_,_,_,out,_⟩ := selected_entry m w o s r p c root pick_
      rw [out,erase_replacements]
      simp only [indexedCandidates,term_tree,List.map_map,edits,pick_,ite_true]
      exact congrArg (replaceResults _ _) (IndexedQueryWitnesses.frontier_exact facts m.language calls accepted r 0)
    · simp [atPortUsing,root,term_tree,pick_,edits,same]

end Mettapedia.GSLT.Compilation.PositionedEvaluation
