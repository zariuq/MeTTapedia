module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JointScopes
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership

/-!
# Components of a judgment family

A predicate using a collection as a value belongs to the collection
signature with every predicate it calls. Other judgments can import
these predicates through their shared sorts. A telescope can be read
in ordinary sorts only when none of its field types depends on an
earlier field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentComponents

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextualOperationDeclarations (Argument)
open JudgmentTelescopes (Section Header Rule)
open JointDeclarations (Result ComponentAt)
open LbnfDecode (Decode node)
open InductiveSyntax (Term)

def asType (bound : List String) : Term → Decode TypeExpr
  | .name x =>
    if x ∈ bound then throw s!"dependent occurrence of {x} in a collection signature"
    else return .base x
  | .arrow a b => return .arrow (← asType bound a) (← asType bound b)
  | _ => throw "an indexed family needs its declared telescope"

theorem restores {bound t a} (seen : asType bound t = .ok a) :
    JudgmentTelescopes.simple a = .ok t := by
  induction t generalizing a with
  | name x =>
    unfold asType at seen
    split at seen
    · contradiction
    · obtain rfl := Except.ok.inj seen
      rfl
  | arrow x y left right =>
    rw [asType] at seen
    obtain ⟨_,first,tail⟩ := SortReadback.bind_ok seen
    obtain ⟨_,second,eq⟩ := SortReadback.bind_ok tail
    obtain rfl := Except.ok.inj eq
    rw [JudgmentTelescopes.simple,left first,right second]
    rfl
  | _ => contradiction

def slots : List String → List Argument → Decode (List TypeExpr)
  | _,[] => .ok []
  | bound,x :: xs => do
    unless x.locals.isEmpty do throw s!"{x.name} has local indices"
    if x.name != "" && x.name ∈ bound then throw s!"duplicate declaration of {x.name}"
    return (← asType bound x.result) :: (← slots (x.name :: bound) xs)

theorem slots_restore {bound xs ts} (ok : slots bound xs = .ok ts) :
    ts.mapM JudgmentTelescopes.simple = .ok (xs.map Argument.result) ∧
      ts.length = xs.length ∧ ∀ x ∈ xs, x.locals = [] := by
  induction xs generalizing ts bound with
  | nil => cases ok; exact ⟨rfl,rfl,by simp⟩
  | cons x xs ih =>
    cases h : x.locals with
    | cons => simp [slots,h] at ok; contradiction
    | nil =>
      simp only [slots,h,List.isEmpty_nil,ite_true] at ok
      split at ok
      · contradiction
      obtain ⟨a,first,tail⟩ := SortReadback.bind_ok ok
      obtain ⟨rest,later,eq⟩ := SortReadback.bind_ok tail
      obtain rfl := Except.ok.inj eq
      obtain ⟨back,count,locals⟩ := ih later
      refine ⟨?_,by simp [count],by simpa [h] using locals⟩
      rw [List.mapM_cons,restores first,back]
      rfl

def declaration (h : Header) : Decode Judgments.Declaration := do
  let inputs ← slots [] h.inputs
  let outputs ← slots (h.inputs.map (·.name)) h.outputs
  return ⟨h.name,inputs,outputs,h.observation⟩

def clause (r : Rule) : Decode Judgments.Inference := do
  unless r.localSorts.isEmpty do throw "a dependent sort requires its declaration telescope"
  let types ← slots [] r.arguments
  return ⟨r.name,(r.arguments.map Argument.name).zip types,r.premises,r.conclusion⟩

theorem clause_scope {r i} (seen : clause r = .ok i) :
    i.name = r.name ∧ i.context.map Prod.fst = r.arguments.map Argument.name ∧
      (i.context.map Prod.snd).mapM JudgmentTelescopes.simple = .ok (r.arguments.map Argument.result) ∧
      i.premises = r.premises ∧ i.conclusion = r.conclusion := by
  unfold clause at seen
  split at seen <;> try contradiction
  obtain ⟨ts,hs,eq⟩ := SortReadback.bind_ok seen
  obtain rfl := Except.ok.inj eq
  obtain ⟨back,len,_⟩ := slots_restore hs
  have eqs : (r.arguments.map Argument.name).length = ts.length := by simp [len]
  refine ⟨rfl,List.map_fst_zip eqs.le,?_,rfl,rfl⟩
  change (((r.arguments.map Argument.name).zip ts).map Prod.snd).mapM _ = _
  rw [List.map_snd_zip eqs.ge,back]

abbrev Names := List String

def calls : Judgments.Premise → Names
  | .call c => [c.head]
  | .fresh _ _ ps => ps.flatMap calls
  | .assuming c ps => c.head :: ps.flatMap calls
  | .proving .. => []

def heads (r : Rule) := r.conclusion.head :: r.premises.flatMap calls

def hasCollection : Pattern → Bool
  | .collection .. => true
  | .apply _ xs => xs.any hasCollection
  | .lambda _ t | .multiLambda _ _ t => hasCollection t
  | .subst t u => hasCollection t || hasCollection u
  | .bvar _ | .fvar _ => false

def uses : Judgments.Premise → Bool
  | .call c => c.args.any hasCollection
  | .fresh _ _ ps => ps.any uses
  | .assuming c ps => c.args.any hasCollection || ps.any uses
  | .proving _ _ _ a b => hasCollection a || hasCollection b

def seed (r : Rule) := r.conclusion.args.any hasCollection || r.premises.any uses

def grow (rules : List Rule) (known : Names) : Names :=
  (known ++ rules.flatMap fun r =>
    if known.contains r.conclusion.head then heads r else []).eraseDups

def Closed (native : Names) (rules : List Rule) :=
  ∀ r ∈ rules, r.conclusion.head ∈ native → ∀ h ∈ r.premises.flatMap calls, h ∈ native

instance (native : Names) (rules : List Rule) : Decidable (Closed native rules) := by
  unfold Closed
  infer_instance

/-- Each iteration consumes at least one unresolved occurrence of a
predicate. The search stops when the set is closed under calls. -/
def unseen (rules : List Rule) (known : Names) : Finset String :=
  (rules.flatMap heads).toFinset \ known.toFinset

theorem grow_iff (rules : List Rule) (known : Names) (x : String) :
    x ∈ grow rules known ↔ x ∈ known ∨
      ∃ r ∈ rules, x ∈ heads r ∧ r.conclusion.head ∈ known := by
  simp only [grow,List.mem_eraseDups,List.mem_append,List.mem_flatMap]
  apply or_congr_right
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  split <;> simp_all

theorem progress {rules : List Rule} {known : Names} (unfinished : ¬ Closed known rules) :
    (unseen rules (grow rules known)).card < (unseen rules known).card := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    simp only [unseen,Finset.mem_sdiff,List.mem_toFinset] at hx ⊢
    exact ⟨hx.1,fun seen => hx.2 ((grow_iff ..).mpr (.inl seen))⟩
  · unfold Closed at unfinished
    push Not at unfinished
    obtain ⟨r,present,another,x,body,missing⟩ := unfinished
    have occ : x ∈ heads r := List.mem_cons_of_mem _ body
    have member : x ∈ unseen rules known :=
      Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,present,occ⟩),
        fun yes => missing (List.mem_toFinset.mp yes)⟩
    intro inclusion
    exact (Finset.mem_sdiff.mp (inclusion member)).2 (List.mem_toFinset.mpr
      ((grow_iff ..).mpr (.inr ⟨r,present,occ,another⟩)))

def close (rules : List Rule) (known : Names) : Names :=
  if _ready : Closed known rules then known else close rules (grow rules known)
termination_by (unseen rules known).card
decreasing_by exact progress _ready

def initial (rules : List Rule) := ((rules.filter seed).map (·.conclusion.head)).eraseDups

def connected (rules : List Rule) : Names := close rules (initial rules)

theorem together (rules : List Rule) (known : Names) :
    Closed (close rules known) rules ∧ known ⊆ close rules known := by
  induction known using close.induct rules with
  | case1 known ready => rw [close,dite_eq_left ready]; exact ⟨ready,by simp⟩
  | case2 known no ih =>
    rw [close,dite_eq_right no]
    exact ⟨ih.1,fun _ h => ih.2 ((grow_iff ..).mpr (.inl h))⟩

theorem minimal {rules : List Rule} {names : Names} (safe : Closed names rules)
    (covers : initial rules ⊆ names) : connected rules ⊆ names := by
  unfold connected
  generalize initial rules = start at covers ⊢
  induction start using close.induct rules with
  | case1 start ready => rw [close,dite_eq_left ready]; exact covers
  | case2 start no ih =>
    rw [close,dite_eq_right no]
    apply ih
    intro x h
    rcases (grow_iff ..).mp h with seen | ⟨r,rr,occ,previous⟩
    · exact covers seen
    rcases List.mem_cons.mp occ with rfl | m
    · exact covers previous
    · exact safe r rr (covers previous) x m

/-- Only the signatures of external premises are imported.
The clauses stay at the sites where they were introduced. -/
def imports (native : Names) (rules : List Rule) :=
  ((rules.filter fun r => !native.contains r.conclusion.head).flatMap
    (fun r => r.premises.flatMap calls)).filter native.contains

theorem imported_iff {native : Names} {rules : List Rule} {h : String} :
    h ∈ imports native rules ↔ h ∈ native ∧
      ∃ r ∈ rules, r.conclusion.head ∉ native ∧ h ∈ r.premises.flatMap calls := by
  simp [imports,and_assoc,and_comm,and_left_comm]

def other (native borrowed : Names) : Section → Section
  | .judgments js => .judgments (js.filter fun h => !native.contains h.name || borrowed.contains h.name)
  | .inferences rs => .inferences (rs.filter fun r => !native.contains r.conclusion.head)
  | .objects b => .objects b

def rest (native : Names) (all : Result) : Result :=
  let shared := imports native (JudgmentTelescopes.inferences all.sections)
  {all with components := all.components.map fun c => {c with body := c.body.map (other native shared)}}

theorem indexed_order (native : Names) (all : Result) :
    JudgmentTelescopes.inferences (rest native all).sections =
      (JudgmentTelescopes.inferences all.sections).filter fun r => !native.contains r.conclusion.head := by
  let shared := imports native (JudgmentTelescopes.inferences all.sections)
  have each (xs : List Section) : JudgmentTelescopes.inferences (xs.map (other native shared)) =
      (JudgmentTelescopes.inferences xs).filter fun r => !native.contains r.conclusion.head := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [other,JudgmentTelescopes.inferences,ih]
  have order : (rest native all).sections = all.sections.map (other native shared) := by
    simp [rest,shared,Result.sections,List.map_flatMap,List.flatMap_map]
  rw [order,each]

theorem selected_calls {native : Names} {rules : List Rule} (closed : Closed native rules)
    {r : Rule} (member : r ∈ rules) {q : String} (used : q ∈ r.premises.flatMap calls) :
    q ∈ native ↔ r.conclusion.head ∈ native ∨ q ∈ imports native rules := by
  rw [imported_iff]
  constructor
  · intro h
    by_cases localHead : r.conclusion.head ∈ native
    · exact .inl localHead
    · exact .inr ⟨h,r,member,localHead,used⟩
  · rintro (here | ⟨here,_⟩)
    · exact closed r member here q used
    · exact here

def includeBlock (native : Names) : Section → Decode Judgments.Blocks
  | .objects _ => .ok {}
  | .judgments js => return {declarations := ← (js.filter (fun j => native.contains j.name)).mapM declaration}
  | .inferences rs => return {inferences := ← (rs.filter (fun r => native.contains r.conclusion.head)).mapM clause}

/-- Keep the original offsets of proof blocks among the object
declarations. Only the indexed blocks are absent from this projection. -/
def positions (native : Names) (bs : List Atom) : Decode (List (Owned.Placement Judgments.Blocks)) := do
  let mut count := 0
  let mut result := #[]
  for raw in bs do
    if (← JointDeclarations.role raw) = .inference then
      let statements ← includeBlock native (← JudgmentTelescopes.sectionOf raw)
      result := result.push (Owned.Placement.mk count statements)
    else count := count + 1
  return result.toList

def source (native : Names) (tree : Atom) (doc : Document) : Decode (Owned.Source Judgments.Blocks) := do
  let src ← ParametricAssembly.decompose tree
  let annotations ← src.blocks.mapM fun (name,blocks) => do
    return (name,← positions native blocks)
  return ⟨doc,annotations⟩

#print axioms together
#print axioms minimal
#print axioms clause_scope
#print axioms indexed_order
#print axioms selected_calls

end Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentComponents
