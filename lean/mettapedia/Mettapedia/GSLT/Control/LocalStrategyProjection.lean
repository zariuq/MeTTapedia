module

public import Mettapedia.GSLT.Control.AuthoredFocusSemantics

/-! # Defaults and the sequential projection of local evaluation words -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy
open Mettapedia.OSLF.MeTTaIL.Syntax
open AuthoredEvaluation (Order)
open AuthoredEvaluation.Named (parameters ValuePatterns resolveOrders)
abbrev Word := List (Item String String)

structure Declaration where
  key : String
  rows : List (String × Word)
  values : Option ValuePatterns := none
  deriving Repr

-- A slot is selected when a constructor pattern occurs at this ordinary
-- child of any instance of the parent in any rule's left side.
def tested (head : String) (slot : Nat) (t : Pattern) : Bool :=
  match t with
  | .apply c xs =>
    (c == head && xs[slot]?.any (fun child => match child with | .apply .. => true | _ => false)) ||
      xs.attach.any (fun x => tested head slot x.val)
  | .lambda _ body | .multiLambda _ _ body => tested head slot body
  | .subst a b => tested head slot a || tested head slot b
  | .collection _ xs _ => xs.attach.any (fun x => tested head slot x.val)
  | _ => false
termination_by sizeOf t
decreasing_by all_goals first | decreasing_trivial | (have := List.sizeOf_lt_of_mem x.property; simp_wf; omega)

def names (ps : List TermParam) (pick : Nat → Bool) : Word :=
  (List.finRange ps.length).filterMap fun i => if pick i.val then some (.field (ps.get i).bodyName) else none

/-- Immediate ordinary fields tested by a constructor pattern in a written
rewrite left side, in the order of the signature. -/
def demandedFields (l : LanguageDef.Source) (g : GrammarRule) : Word :=
  (List.finRange g.params.length).filterMap fun slot =>
    match g.params[slot.val] with
    | .simple field _ =>
      if l.rewrites.any (fun r => tested g.label slot.val r.left) then some (.field field) else none
    | _ => none

theorem mem_demandedFields_iff (l : LanguageDef.Source) (g : GrammarRule) (field : String) :
    (.field field : Item String String) ∈ demandedFields l g ↔
      ∃ slot : Fin g.params.length, ∃ ty, g.params[slot.val] = .simple field ty ∧
        ∃ r ∈ l.rewrites, tested g.label slot.val r.left = true := by
  unfold demandedFields
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨slot,_,read⟩
    cases shape : g.params[slot.val] with
    | simple name ty =>
      by_cases inspected : l.rewrites.any (fun r => tested g.label slot.val r.left) = true
      · have same : name = field := by simpa [shape,inspected] using read
        subst field
        exact ⟨slot,ty,shape,List.any_eq_true.mp inspected⟩
      · simp [shape,inspected] at read
    | abstractionNamed => simp [shape] at read
    | multiAbstractionNamed => simp [shape] at read
  · rintro ⟨slot,ty,shape,r,mem,inspected⟩
    refine ⟨slot,by simp,?_⟩
    have testedHere : ∃ rule ∈ l.rewrites, tested g.label slot.val rule.left = true :=
      ⟨r,mem,inspected⟩
    simp [shape,testedHere]

def fallbackWord (l : LanguageDef.Source) (g : GrammarRule) (items : List FallbackItem) : Word :=
  let visits := demandedFields l g
  items.flatMap fun item => match item with
    | .root => [.root]
    | .demanded false => visits
    | .demanded true => visits.flatMap fun visit => [visit, .root]

/-- Fill missing constructor words. An explicitly empty word still takes
precedence over the fallback. Without a fallback, use the existing resolver. -/
def expandFallback (l : LanguageDef.Source) (rows : NamedRows)
    (fallback : Option (List FallbackItem)) : NamedRows :=
  match fallback with
  | none => rows
  | some items =>
    rows ++ l.terms.filterMap fun g =>
      if (rows.lookup g.label).isNone then some (g.label, fallbackWord l g items) else none

theorem expandFallback_lookup_written (l : LanguageDef.Source) (rows : NamedRows)
    (fallback : Option (List FallbackItem)) {head : String} {word : Word}
    (written : rows.lookup head = some word) :
    (expandFallback l rows fallback).lookup head = some word := by
  cases fallback <;> simp [expandFallback, List.lookup_append, written]

theorem expandFallback_lookup_missing (l : LanguageDef.Source) (rows : NamedRows)
    (items : List FallbackItem) (head : String) (missing : rows.lookup head = none) :
    (expandFallback l rows (some items)).lookup head =
      (l.terms.find? fun g => head == g.label).map (fun g => fallbackWord l g items) := by
  let emit := fun g : GrammarRule =>
    if (rows.lookup g.label).isNone then some (g.label, fallbackWord l g items) else none
  have checked (terms : List GrammarRule) :
      (terms.filterMap emit).lookup head =
        (terms.find? fun g => head == g.label).map (fun g => fallbackWord l g items) := by
    induction terms with
    | nil => rfl
    | cons g rest ih =>
      by_cases named : head = g.label
      · subst head
        simp [emit,missing]
      · have different : (head == g.label) = false := by simp [named]
        cases h : rows.lookup g.label with
        | none => simpa [emit,h,different,List.lookup_cons] using ih
        | some _ => simpa [emit,h,different] using ih
  simpa [expandFallback,List.lookup_append,missing,emit] using checked l.terms

def defaultWord (l : LanguageDef.Source) (d : Declaration) (g : GrammarRule) : Word :=
  let marks := d.values.bind (fun rows => (rows.lookup g.label))
  let pick := match marks with
    | some row => fun i => row[i]? == some true
    | none => fun i => l.rewrites.any (fun r => tested g.label i r.left)
  names g.params pick ++ [.root]

def explain (l : LanguageDef.Source) (d : Declaration) := l.terms.map fun g =>
  (g.label,(d.rows.lookup g.label).getD (defaultWord l d g))

def namedSlot (ps : List TermParam) (field : String) : Option (Fin ps.length) :=
  match (List.finRange ps.length).filter (fun i => (ps.get i).bodyName == field) with
  | [i] => some i
  | _ => none


/-- A list of ordinary field visits ending in its only root attempt. -/
inductive Sequential : Word → List String → Prop where
  | root : Sequential [.root] []
  | field {f word fs} (tail : Sequential word fs) : Sequential (.field f none :: word) (f :: fs)

def sequence (who head : String) : Word → Except String (List String)
  | [.root] => .ok []
  | .field f none :: rest => (List.cons f) <$> sequence who head rest
  | .root :: _ => .error s!"{who}: {head} has a root attempt before its last instruction"
  | .guarded g f _ :: _ => .error s!"{who}: {head}.{f} tests the evaluated field {head}.{g.field}"
  | .field f (some mode) :: _ => .error s!"{who}: {head}.{f} uses subsidiary {mode}"
  | [] => .error s!"{who}: {head} ends without a root attempt"

theorem sequence_iff (who head : String) (word : Word) (fs : List String) :
    sequence who head word = .ok fs ↔ Sequential word fs := by
  constructor
  · intro read
    induction word generalizing fs with
    | nil => cases read
    | cons hd tl ih =>
      cases hd with
      | root =>
        cases tl with
        | nil => cases read; exact .root
        | cons => cases read
      | guarded => cases read
      | field f k =>
        cases k with
        | some => cases read
        | none =>
          cases s : sequence who head tl with
          | error => simp [sequence,s,Functor.map,Except.map] at read
          | ok ns =>
            have eq : f :: ns = fs := by simpa [sequence,s] using read
            exact eq ▸ Sequential.field (ih _ s)
  · intro valid
    induction valid with
    | root => rfl
    | field _ ih => simp [sequence,ih]

def known (l : LanguageDef.Source) (head : String) := (l.terms.filter (fun g => g.label == head)).length = 1
instance (l : LanguageDef.Source) (head : String) : Decidable (known l head) := by unfold known; infer_instance

/-- A constructor-headed rule can apply only at that head. Other patterns
need a more precise disjointness check before a root attempt can be erased. -/
def candidateAt (head : String) (r : RewriteRule) : Bool :=
  match r.left with | .apply c _ => c == head | _ => true

def dataHead (d : Declaration) (c : String) := d.values.any fun vs => (vs.lookup c).isSome

def returnOnly (d : Declaration) (r : String × Word) := dataHead d r.1 && !r.2.contains .root

def checkedWord (d : Declaration) (r : String × Word) : Word :=
  if returnOnly d r then r.2 ++ [.root] else r.2

def rootConflict (l : LanguageDef.Source) (d : Declaration) (r : String × Word) : Option RewriteRule :=
  if dataHead d r.1 && r.2.contains .root then l.rewrites.find? (candidateAt r.1) else none

def projectRow (l : LanguageDef.Source) (d : Declaration) (r : String × Word) : Except String (String × List String) := do
  let fs ← sequence (l.name ++ "." ++ d.key) r.1 (checkedWord d r)
  if let some rule := rootConflict l d r then
    throw s!"{l.name}.{d.key}: root at value {r.1} may fire {rule.name}; requires the local-word machine"
  return (r.1,fs)

/-- A terminal return at a data head admits a sequence of visits with no
root attempt. Erasing a written attempt needs disjoint source rule heads. -/
def Spells (l : LanguageDef.Source) (d : Declaration) (r : String × Word) (s : String × List String) :=
  r.1 = s.1 ∧ Sequential (checkedWord d r) s.2 ∧
  (dataHead d r.1 = true → (.root : Item String String) ∈ r.2 → ∀ rule ∈ l.rewrites, candidateAt r.1 rule = false)

private theorem conflict_free (l : LanguageDef.Source) (d : Declaration) (r : String × Word) :
    rootConflict l d r = none ↔
      (dataHead d r.1 = true → (.root : Item String String) ∈ r.2 → ∀ rule ∈ l.rewrites, candidateAt r.1 rule = false) := by
  by_cases h : dataHead d r.1 = true <;> by_cases k : (.root : Item String String) ∈ r.2 <;>
    simp [rootConflict,h,k,List.find?_eq_none]

private theorem projectRow_iff (l : LanguageDef.Source) (d : Declaration) (r : String × Word) (s : String × List String) :
    projectRow l d r = .ok s ↔ Spells l d r s := by
  rcases s with ⟨head,fs⟩
  simp only [projectRow,Spells,← sequence_iff (who := l.name ++ "." ++ d.key) (head := r.1),← conflict_free]
  cases sequence (l.name ++ "." ++ d.key) r.1 (checkedWord d r) <;> cases rootConflict l d r <;>
    simp [bind,Except.bind,pure,Except.pure,eq_comm]

def Projects (l : LanguageDef.Source) (d : Declaration) (rs : List (String × List String)) :=
  (d.rows.map Prod.fst).Nodup ∧ (∀ r ∈ d.rows, known l r.1) ∧ d.values.isSome = true ∧
  List.Forall₂ (Spells l d) (explain l d) rs

def projectRows (l : LanguageDef.Source) (d : Declaration) : Except String (List (String × List String)) :=
  if !(d.rows.map Prod.fst).Nodup then .error s!"{l.name}.{d.key}: a constructor has two local strategies"
  else match d.rows.find? (fun row => !decide (known l row.1)) with
    | some row => .error s!"{l.name}.{d.key}: missing or ambiguous constructor {row.1}"
    | none => if d.values.isSome then (explain l d).mapM (projectRow l d)
              else .error s!"{l.name}.{d.key}: normal-form completion needs the local-word machine"

theorem projectRows_iff (l : LanguageDef.Source) (d : Declaration) (rs : List (String × List String)) :
    projectRows l d = .ok rs ↔ Projects l d rs := by
  unfold projectRows Projects
  by_cases distinct : (d.rows.map Prod.fst).Nodup
  · simp only [distinct,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,true_and]
    cases found : d.rows.find? (fun row => !decide (known l row.1)) with
    | some row =>
      have bad : ¬known l row.1 := by simpa using List.find?_some found
      simp only [reduceCtorEq,false_iff]
      exact fun h => bad (h.1 row (List.mem_of_find?_eq_some found))
    | none =>
      have good : ∀ r ∈ d.rows, known l r.1 := by simpa [List.find?_eq_none] using found
      cases v : d.values.isSome with
      | false => simp
      | true =>
        have law := AuthoredEvaluation.Named.traversal_iff (projectRow l d)
          (Spells l d) (projectRow_iff l d) (explain l d) rs
        exact ⟨fun h => ⟨good,rfl,law.mp h⟩,fun h => law.mpr h.2.2⟩
  · simp [distinct]

end Mettapedia.GSLT.Control.LocalStrategy
