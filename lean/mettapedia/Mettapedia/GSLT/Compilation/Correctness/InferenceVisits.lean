module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleOrigins
public import Mettapedia.GSLT.Compilation.Correctness.MovementChoices
public import Mettapedia.GSLT.Compilation.Correctness.CollectionNotation
public import Mettapedia.GSLT.Compilation.Correctness.SortEvidence

/-!
# Every formation of an inference at its authored ordinal

The selected application fixes the vocabulary and the original order
of inference declarations. At each use, resolve collection operands
from the entry's notation and form the resulting inference in the
selected vocabulary. A visit names both the active inference and its
original owner, even for a repeated label.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.InferenceVisits

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open ModuleGrammar.Proofs (Assembly Location)
open ModuleGrammar.Movements (alternativesAt Reading)
open ParametricDecode (Declarations heads)
open FamilyFormation (Site)
open Judgments (Inference)

section Scope

variable (l : LanguageDef.Source)

private theorem fields {xs ys : List Pattern}
    (seen : ys ∈ CollectionViews.terms (JudgmentViews.views l) xs) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa [CollectionViews.terms] using seen
  | cons x xs ih =>
    rw [CollectionViews.terms] at seen
    simp only [bind,pure,List.mem_flatMap,List.mem_singleton] at seen
    obtain ⟨_,_,_,tail,rfl⟩ := seen
    exact congrArg Nat.succ (ih tail)

theorem call {x y : Judgments.Call} (seen : y ∈ JudgmentViews.call l x) :
    y.head = x.head ∧ y.args.length = x.args.length := by
  obtain ⟨_,args,rfl⟩ := List.mem_map.mp seen
  exact ⟨rfl,fields l args⟩

private theorem sequence {α β : Type} {v : α → List α} (shape : α → β)
    {xs ys : List α} (seen : ys ∈ xs.mapM v)
    (keep : ∀ x ∈ xs, ∀ {y}, y ∈ v x → shape y = shape x) :
    ys.map shape = xs.map shape := by
  induction xs generalizing ys with
  | nil => simpa using seen
  | cons x xs ih =>
    rw [List.mapM_cons] at seen
    simp only [bind,pure,List.mem_flatMap,List.mem_singleton] at seen
    obtain ⟨_,first,_,rest,rfl⟩ := seen
    exact congrArg₂ List.cons (keep _ List.mem_cons_self first)
      (ih rest fun z mem => keep z (List.mem_cons_of_mem _ mem))

theorem premise_scope {p q : Judgments.Premise} (seen : q ∈ JudgmentViews.premise l p) :
    Change.scope q = Change.scope p := by
  induction p using JudgmentViews.premise.induct generalizing q <;> rw [JudgmentViews.premise] at seen
  case case1 c =>
    obtain ⟨_,used,rfl⟩ := List.mem_map.mp seen
    obtain ⟨head,len⟩ := call l used
    simp [Change.scope,head,len]
  case case2 x a body ih =>
    obtain ⟨_,subs,rfl⟩ := List.mem_map.mp seen
    simp only [Change.scope,sequence Change.scope subs (fun z hz => ih z hz)]
  case case3 h body ih =>
    obtain ⟨_,used,next⟩ := List.mem_flatMap.mp seen
    obtain ⟨_,subs,rfl⟩ := List.mem_map.mp next
    obtain ⟨head,len⟩ := call l used
    simp only [Change.scope,head,len,sequence Change.scope subs (fun z hz => ih z hz)]
  case case4 =>
    obtain ⟨_,_,next⟩ := List.mem_flatMap.mp seen
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp next
    simp [Change.scope]

theorem signature {x y : Inference} (seen : y ∈ JudgmentViews.alternatives l x) :
    ModuleGrammar.Proofs.signature y = ModuleGrammar.Proofs.signature x ∧
      y.context = x.context ∧ y.conclusion.head = x.conclusion.head ∧
      y.conclusion.args.length = x.conclusion.args.length := by
  obtain ⟨ps,ordered,next⟩ := List.mem_flatMap.mp seen
  obtain ⟨_,used,rfl⟩ := List.mem_map.mp next
  exact ⟨by simp [ModuleGrammar.Proofs.signature,
    sequence Change.scope ordered (fun _ _ => premise_scope l)],rfl,call l used⟩

end Scope

variable (s : Assembly)

abbrev base := s.typed.context.signature
abbrev Position := FamilyFormation.Position (base s)
abbrev Declaration := ModuleGrammar.Movements.Declaration s.typed.context

/-- The result category of a judgment argument selects an operation
among those visible at this inference's introduction. The execution
grammar still contains every operation in the assembled module. -/
def notationAt (owner : Location) : LanguageDef.Source :=
  let labels := CollectionViews.labelsFor s.entry.value owner.carriers
  {s.entry.language with terms := s.entry.language.terms.map (CollectionViews.display labels)}

structure Row (i : Position s) where
  origin : Location
  statement : Inference
  candidate : Inference
  scheme : Declaration s
  owned : s.origins[i.val]? = some origin
  written : s.inferences[i.val]? = some statement
  resolved : candidate ∈ JudgmentViews.alternatives (notationAt s origin) statement
  read : JudgmentFormation.inference _ candidate = .ok scheme

theorem Row.checked {s : Assembly} {i : Position s} (r : Row s i) :
    Reading (notationAt s r.origin) s.typed.context (.inference r.statement) r.scheme :=
  ⟨r.candidate,r.resolved,r.read⟩

variable (i : Position s)

def proposal (owner : Location) (r : Inference)
    (original : s.origins[i.val]? = some owner) (source : s.inferences[i.val]? = some r)
    (v : {a // a ∈ JudgmentFormation.options (notationAt s owner) (base s) r}) :
    Option (Row s i) :=
  match read : JudgmentFormation.inference (heads s.typed.context.families) v.val with
  | .error _ => none
  | .ok scheme =>
    some ⟨owner,r,v.val,scheme,original,source,(JudgmentFormation.options_iff ..).mp v.property,read⟩

def rows : List (Row s i) :=
  match original : s.origins[i.val]?, source : s.inferences[i.val]? with
  | some owner,some r =>
    (JudgmentFormation.options (notationAt s owner) (base s) r).attach.filterMap
      (proposal s i owner r original source)
  | _,_ => []

theorem listed_row (r : Row s i) : r ∈ rows s i := by
  unfold rows
  split
  · rename_i owner source x y
    obtain rfl := Option.some.inj (x.symm.trans r.owned)
    obtain rfl := Option.some.inj (y.symm.trans r.written)
    have seen := (JudgmentFormation.options_iff _ (base s) ..).mpr r.resolved
    refine List.mem_filterMap.mpr ⟨⟨r.candidate,seen⟩,List.mem_attach ..,?_⟩
    unfold proposal
    split <;> rename_i eq
    · rw [r.read] at eq
      contradiction
    · obtain rfl := Except.ok.inj (eq.symm.trans r.read)
      rfl
  · rename_i missing
    exact (missing _ _ r.owned r.written).elim

theorem alternatives {owner statement} (original : s.origins[i.val]? = some owner)
    (source : s.inferences[i.val]? = some statement) (scheme : Declaration s) (n : Nat) :
    scheme ∈ (rows s i).map Row.scheme ↔
      scheme ∈ alternativesAt (notationAt s owner) s.typed.context n (.inference statement) := by
  constructor
  · intro h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    obtain rfl := Option.some.inj (source.symm.trans r.written)
    obtain rfl := Option.some.inj (original.symm.trans r.owned)
    obtain ⟨k,fromK⟩ := ModuleGrammar.Movements.listed_from _ _ r.checked
    exact fromK k le_rfl
  · intro h
    obtain ⟨a,seen,read⟩ := ModuleGrammar.Movements.listed _ _ h
    let row : Row s i := ⟨owner,statement,a,scheme,original,source,seen,read⟩
    exact List.mem_map.mpr ⟨row,listed_row s i row,rfl⟩

abbrev Choice := Σ i, Row s i

def table : List (Choice s) :=
  (List.finRange (base s).rules.length).flatMap fun i => (rows s i).map (Sigma.mk i)

def install (r : Row s i) : Declarations (heads s.typed.context.families) :=
  {base s with rules := (base s).rules.set i.val r.scheme}

def position (r : Row s i) : FamilyFormation.Position (install s i r) :=
  ⟨i.val,by simp [install]⟩

theorem same_slot (r : Row s i) : (install s i r).rules.get (position s i r) = r.scheme := by
  simp [install,position]

structure Visit where
  row : Row s i
  site : Site (install s i row)
  index : site.position = position s i row

def accept (r : Row s i) (site : Site (install s i r)) : Option (Visit s i) :=
  if atSite : site.position = position s i r then some ⟨r,site,atSite⟩ else none

def atLevel (n : Nat) :=
  (rows s i).flatMap fun r =>
    (SortEnumeration.sites s.typed.context.families (install s i r) (position s i r) n).filterMap
      (accept s i r)

variable {s i}

namespace Visit

variable (v : Visit s i)

abbrev rule := (install s i v.row).rules.get v.site.position
abbrev origin := v.row.origin

def replay := SortEvidence.replayRule (install s i v.row) v.rule v.site.arguments

theorem actual : v.rule = v.row.scheme := by
  rw [rule,v.index,same_slot]

theorem formed :
    FamilyFormation.Formed (install s i v.row) v.site.position v.site.arguments v.site.body :=
  (FamilyFormation.validate_iff ..).mp v.site.checked

theorem eventually : ∃ k, ∀ n ≥ k, v ∈ atLevel s i n := by
  obtain ⟨k,ready⟩ := SortEnumeration.issued s.typed.context.families (install s i v.row) v.site
  rw [v.index] at ready
  refine ⟨k,fun n le => List.mem_flatMap.mpr ⟨_,listed_row s i v.row,
    List.mem_filterMap.mpr ⟨v.site,ready n le,?_⟩⟩⟩
  rw [accept,dite_eq_left v.index]

end Visit

open ModuleGrammar

theorem Row.original (r : Row s i) :
    Proofs.signature r.statement = Proofs.signature r.origin.inference := by
  have same := congrArg (fun xs => xs[i.val]?) (Proofs.scopes s)
  simp only [List.getElem?_map,r.owned,r.written,Option.map_some,Option.some.injEq] at same
  exact same

theorem Row.owner (r : Row s i) :
    ∃ item ∈ s.family.items, item.origin = r.origin.address ∧ item.body.owner = r.origin.owner ∧
      r.origin.inference ∈ item.body.original.inferences := by
  obtain ⟨item,mem,here⟩ := List.mem_flatMap.mp (List.mem_of_getElem? r.owned)
  obtain ⟨a,found,eq⟩ := List.mem_map.mp here
  refine ⟨item,mem,?_⟩
  rw [← eq]
  exact ⟨rfl,rfl,found⟩

/-- Scope includes nested local hypotheses and ordered subgoals. Sorts
come from the active application, whose parameters can have been renamed. -/
theorem Visit.authored (v : Visit s i) :
    let a := v.row.candidate
    JudgmentFormation.inference _ a = .ok v.rule ∧
      Proofs.signature a = Proofs.signature v.origin.inference ∧
      a.context = v.row.statement.context ∧
      a.conclusion.head = v.row.statement.conclusion.head ∧
      a.conclusion.args.length = v.row.statement.conclusion.args.length := by
  obtain ⟨same,rest⟩ := signature _ v.row.resolved
  exact ⟨v.row.read.trans (congrArg Except.ok v.actual.symm),same.trans v.row.original,rest⟩

theorem Visit.ordinal (v : Visit s i) {docs : Files Proofs.Authored}
    (selected : Proofs.Selected docs s) :
    v.site.position.val = i.val ∧
    v.rule.body.label = ((base s).rules.get i).body.label ∧
    v.rule.body.label = v.origin.inference.name := by
  have atIndex := congrArg (fun xs => xs[i.val]?) (Proofs.source_sites selected)
  have inside : i.val < s.typed.context.signature.rules.length := i.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem inside,
    v.row.owned,Option.map_some,Option.some.injEq] at atIndex
  have same : v.rule.body.label = v.origin.inference.name := by
    rw [v.actual]
    exact (Movements.reading_name _ _ v.row.checked).trans (congrArg Prod.fst v.row.original)
  exact ⟨congrArg Fin.val v.index,same.trans atIndex.symm,same⟩

theorem unchanged (r : Row s i) (j : Nat) (other : j ≠ i.val) :
    (install s i r).rules[j]? = (base s).rules[j]? :=
  List.getElem?_set_ne (Ne.symm other)

def complete (s : Assembly) (n : Nat) :=
  (List.finRange (base s).rules.length).all fun i => !(atLevel s i n).isEmpty

theorem complete_iff {n} : complete s n ↔ ∀ i, ∃ v, v ∈ atLevel s i n := by
  simp [complete,List.all_eq_true]
  exact ⟨fun h i => List.exists_mem_of_ne_nil _ (h i),
    fun h i => let ⟨_,m⟩ := h i; List.ne_nil_of_mem m⟩

theorem cofinal :
    (∀ i, Nonempty (Visit s i)) ↔ ∃ k, ∀ n ≥ k, complete s n := by
  constructor
  · intro h
    let v := fun i => Classical.choice (h i)
    obtain ⟨k,ready⟩ := SortEnumeration.together
      (xs := List.finRange (base s).rules.length) (P := fun i n => v i ∈ atLevel s i n)
      (fun i _ => (v i).eventually)
    exact ⟨k,fun n le => complete_iff.mpr fun i => ⟨v i,ready n le i (List.mem_finRange i)⟩⟩
  · rintro ⟨k,full⟩ i
    exact ⟨(complete_iff.mp (full k le_rfl) i).choose⟩

#print axioms alternatives
#print axioms Visit.ordinal
#print axioms Visit.authored
#print axioms Visit.eventually
#print axioms cofinal

end Mettapedia.GSLT.Compilation.Correctness.InferenceVisits
