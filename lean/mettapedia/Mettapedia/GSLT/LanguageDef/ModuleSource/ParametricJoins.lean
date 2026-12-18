module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricEquality
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricExports
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortReadback
public import Mettapedia.Data.List.FirstOccurrence

/-!
# Shared declarations and their order at a module join

An application carries the entries of its immediate parents. Its exports
rename exactly those declarations and the ones it has introduced itself.
Global sort occurrences can be supplied by another arm of a join. The
sort parameters of a scheme are bound by its own telescope.

An occurrence is named by its application and position in that application.
A shared application keeps its origin along both routes through a diamond.
A rule name is display data; two independent rules may use the same name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource

namespace ParametricDeclarations
open Parametric
open ParametricDecode (Context Family Declarations Judgment Hypothesis Rule heads)
open ParametricImports (link vocabulary labels checkNames)
open LbnfDecode (Decode)

/-- Check each declaration in the enlarged signature and transport the
entire inherited part along the underlying inclusion. -/
def extend (base : Context) (b : Block) : Decode Context := do
  let fs := vocabulary [base] b.sorts
  if ok : (labels fs).Nodup then
    let H := heads fs
    let terms ← b.constructors.mapM (check H constructor)
    let forms ← b.judgments.mapM (check H judgment)
    let rules ← b.rules.mapM (check H rule)
    checkNames (link [base] b.sorts ok ⟨terms,forms,rules⟩)
  else
    throw "two declarations introduce the same sort"

end ParametricDeclarations

namespace ParametricJoins

open Parametric
open ParametricDecode (Context Family Declarations Judgment Hypothesis Rule heads)
open ParametricImports (moveJudgment moveRule)
open ParametricDeclarations (Written)
open SortReadback (quoteScheme)
open LbnfDecode (Decode)
variable {H : Sorts}

def block (fs : List Family) (d : Declarations H) : ParametricDeclarations.Block where
  sorts := fs
  constructors := d.constructors.map (quoteScheme Constructor.map)
  judgments := d.judgments.map (quoteScheme moveJudgment)
  rules := d.rules.map (quoteScheme moveRule)

def contents (c : Context) := block c.families c.signature

def append (a b : ParametricDeclarations.Block) : ParametricDeclarations.Block :=
  ⟨a.sorts ++ b.sorts,a.constructors ++ b.constructors,
   a.judgments ++ b.judgments,a.rules ++ b.rules⟩

def nil : ParametricDeclarations.Block := ⟨[],[],[],[]⟩

def relabel {F : Type → Type} (ρ : String → String)
    (action : ∀ {A B}, (A → B) → (F A → F B)) (s : Written F) : Written F :=
  ⟨s.names,s.distinct,action (SortExpr.renameHeads ρ) s.body⟩

def relabelRule (old target : String) (s : Written Rule) : Written Rule :=
  let written := relabel (renameName old target) moveRule s
  let spec := if old ∈ s.names then s.body.bindings else s.body.bindings.map fun sp =>
    { sp with dependencies := sp.dependencies.map fun e => (e.1, e.2.map (renameType old target)) }
  {written with body := {written.body with bindings := spec}}

def rename (old target : String) (b : ParametricDeclarations.Block) : ParametricDeclarations.Block :=
  let ρ := renameName old target
  {sorts := b.sorts.map (ParametricExports.family ρ)
   constructors := b.constructors.map (relabel ρ Constructor.map)
   judgments := b.judgments.map (relabel ρ moveJudgment)
   rules := b.rules.map (relabelRule old target)}

/-- A sort may be exported by name, or renamed from a declaration
already in the active extension. The latter requires an actual origin. -/
def publish (b : ParametricDeclarations.Block) (e : Export) : Decode ParametricDeclarations.Block :=
  match e.renamed with
  | none =>
    if (heads b.sorts e.sort).isSome then .ok b
    else .ok (append b ⟨[⟨.plain e.sort,[]⟩],[],[],[]⟩)
  | some target =>
    if (heads b.sorts e.sort).isSome then .ok (rename e.sort target b)
    else .error s!"undeclared exported sort {e.sort}"

structure Origin where
  application : Nat
  position : Nat
  imported : Bool
  deriving DecidableEq, Repr

abbrev Column (L A : Type) := List (ModuleAlgebra.Entry Origin L A)

structure Scope where
  sorts : Column String Family := []
  constructors : Column String (Written Constructor) := []
  judgments : Column String (Written Judgment) := []
  rules : Column Origin (Written Rule) := []

def Scope.spelling (s : Scope) : ParametricDeclarations.Block :=
  ⟨s.sorts.map (·.body),s.constructors.map (·.body),s.judgments.map (·.body),
    s.rules.map (·.body)⟩

namespace Vocabulary

variable {V : Type}

mutual
/-- Parameters have already been separated from global occurrences
by the reader. A parameter named Integer cannot add a token sort. -/
def uses : SortExpr V → List String
  | .param _ => []
  | .con c ts => c :: arguments ts
  | .arrow a b => uses a ++ uses b
  | .multiBinder a | .collection _ a => uses a
termination_by structural t => t

def arguments : List (SortExpr V) → List String
  | [] => []
  | x :: xs => uses x ++ arguments xs
termination_by structural ts => ts
end

def result (s : Written Constructor) : Option String :=
  match s.body.result with
  | .con c [] => some c
  | _ => none

def references (s : Written Constructor) : List String :=
  s.body.fields.flatMap (fun f => (f.binders.flatMap fun p => uses p.2) ++ uses f.body) ++
    uses s.body.result

def complete (b : ParametricDeclarations.Block) : List Family :=
  let added := SortVocabulary.additions (ParametricImports.labels b.sorts)
    (b.constructors.filterMap result) [] (b.constructors.flatMap references)
  b.sorts ++ added.map fun t => ⟨t,[]⟩

theorem available {b : ParametricDeclarations.Block} {s : Written Constructor}
    (inside : s ∈ b.constructors) {x : String} (used : x ∈ references s) :
    x ∈ ParametricImports.labels (complete b) ↔
      x ∈ ParametricImports.labels b.sorts ∨
      (∃ t ∈ b.constructors, result t = some x) ∨ x ∈ tokenCategories := by
  have seen : x ∈ b.constructors.flatMap references := List.mem_flatMap.mpr ⟨s,inside,used⟩
  have law := SortVocabulary.available (ParametricImports.labels b.sorts)
    (b.constructors.filterMap result) [] _ seen
  simpa only [complete,ParametricImports.labels,List.map_append,List.map_map,Function.comp_def,
    List.mem_filterMap,List.not_mem_nil,false_or] using law

#print axioms available
end Vocabulary

/-- An imported body has already received its binding fields in its
original theory. A newly supplied body takes them from the joined
vocabulary, including any operators supplied by a sibling. -/
def Scope.reading (s : Scope) : ParametricDeclarations.Block :=
  let slots := ParametricDeclarations.fieldCounts s.spelling
  {s.spelling with
    sorts := Vocabulary.complete s.spelling
    rules := s.rules.map fun row =>
      if row.origin.imported then row.body else ParametricDeclarations.reading slots row.body}

/-- Exports preserve occurrence order. The new positions are exactly
those beyond the inherited prefix of each class of declarations. -/
def assign {A L : Type} (i : Nat) (imported : Bool) (label : Origin → A → L)
    (prior : Column L A) (items : List A) : Column L A :=
  items.mapIdx fun j item =>
    let origin := (prior[j]?.map (·.origin)).getD ⟨i,j - prior.length,imported⟩
    ⟨origin,label origin item,item⟩

def issue (i : Nat) (imported : Bool) (s : Scope) (b : ParametricDeclarations.Block) : Scope :=
  ⟨assign i imported (fun _ x => x.head.name) s.sorts b.sorts,
   assign i imported (fun _ x => x.body.label) s.constructors b.constructors,
   assign i imported (fun _ x => x.body.form.label) s.judgments b.judgments,
   assign i imported (fun o _ => o) s.rules b.rules⟩

theorem at_origin {A L : Type} (i : Nat) (imported : Bool) (label : Origin → A → L)
    (prior : Column L A) (items : List A) (j : Fin items.length) :
    (assign i imported label prior items)[j.val]?.map (·.origin) =
      some ((prior[j.val]?.map (·.origin)).getD ⟨i,j.val - prior.length,imported⟩) := by
  simp [assign]

theorem bodies {A L : Type} (i : Nat) (imported : Bool) (label : Origin → A → L)
    (prior : Column L A) (items : List A) :
    (assign i imported label prior items).map (·.body) = items := by
  ext j
  simp [assign,List.getElem?_mapIdx]

@[simp] theorem spelling_issue (i : Nat) (imported : Bool) (s : Scope) (b : ParametricDeclarations.Block) :
    (issue i imported s b).spelling = b := by
  simp [issue,Scope.spelling,bodies]

def union {L A : Type} [DecidableEq L] [DecidableEq A] (l r : Column L A) : Decode (Column L A) :=
  match ModuleAlgebra.orderedJoin? l r with
  | some xs => .ok xs
  | none => .error "incompatible declarations at a theory join"

def join (l r : Scope) : Decode Scope := do
  return ⟨← union l.sorts r.sorts,← union l.constructors r.constructors,
    ← union l.judgments r.judgments, ← union l.rules r.rules⟩

private theorem inserted {A : Type} [DecidableEq A] (compatible : A → A → Bool)
    (x : A) (xs ys : List A) (h : List.insertCompatible? compatible x xs = some ys) :
    ys = if x ∈ xs then xs else xs ++ [x] := by
  induction xs generalizing ys with
  | nil => simp [List.insertCompatible?] at h; simp [h]
  | cons y ys ih =>
    rw [List.insertCompatible?] at h
    split at h
    · rename_i eq; simp [eq,← Option.some.inj h]
    · rename_i ne
      split at h
      · obtain ⟨zs,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ih _ ok]
        split <;> simp_all
      · contradiction

private theorem kept {A : Type} [DecidableEq A] (compatible : A → A → Bool)
    (xs ys result : List A) (h : List.unionCompatible? compatible xs ys = some result) :
    result = ys.foldl (fun seen x => if x ∈ seen then seen else seen ++ [x]) xs := by
  induction ys generalizing xs with
  | nil => exact (Option.some.inj h).symm
  | cons y ys ih =>
    obtain ⟨zs,ok,rest⟩ := Option.bind_eq_some_iff.mp h
    rw [ih _ rest,inserted _ _ _ _ ok,List.foldl_cons]

theorem union_iff {L A : Type} [DecidableEq L] [DecidableEq A] (l r out : Column L A) :
    union l r = .ok out ↔ ModuleAlgebra.Valid (l.toFinset ∪ r.toFinset) ∧
      out = (l ++ r).eraseDups := by
  rw [← ModuleAlgebra.orderedJoin_isSome_iff]
  unfold union
  cases h : ModuleAlgebra.orderedJoin? l r with
  | none => simp
  | some xs =>
    have first := kept ModuleAlgebra.entryCompatible [] (l ++ r) xs h
    have eq : xs = (l ++ r).eraseDups :=
      first.trans (List.FirstOccurrence.foldl_eq_eraseDups_append [] (l ++ r))
    simp [eq,eq_comm]

def Compatible (l r : Scope) : Prop :=
  ModuleAlgebra.Valid (l.sorts.toFinset ∪ r.sorts.toFinset) ∧
  ModuleAlgebra.Valid (l.constructors.toFinset ∪ r.constructors.toFinset) ∧
  ModuleAlgebra.Valid (l.judgments.toFinset ∪ r.judgments.toFinset) ∧
  ModuleAlgebra.Valid (l.rules.toFinset ∪ r.rules.toFinset)

def combine (l r : Scope) : Scope :=
  ⟨(l.sorts ++ r.sorts).eraseDups, (l.constructors ++ r.constructors).eraseDups,
    (l.judgments ++ r.judgments).eraseDups, (l.rules ++ r.rules).eraseDups⟩

theorem join_iff (l r out : Scope) :
    join l r = .ok out ↔ Compatible l r ∧ out = combine l r := by
  constructor
  · intro ok
    unfold join at ok
    obtain ⟨s,hs,ok⟩ := SortReadback.bind_ok ok
    obtain ⟨c,hc,ok⟩ := SortReadback.bind_ok ok
    obtain ⟨j,hj,ok⟩ := SortReadback.bind_ok ok
    obtain ⟨a,ha,ok⟩ := SortReadback.bind_ok ok
    obtain rfl := Except.ok.inj ok
    obtain ⟨h₁,rfl⟩ := (union_iff ..).mp hs
    obtain ⟨h₂,rfl⟩ := (union_iff ..).mp hc
    obtain ⟨h₃,rfl⟩ := (union_iff ..).mp hj
    obtain ⟨h₄,rfl⟩ := (union_iff ..).mp ha
    exact ⟨⟨h₁,h₂,h₃,h₄⟩,rfl⟩
  · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,rfl⟩
    rw [join,(union_iff _ _ _).mpr ⟨h₁,rfl⟩,(union_iff _ _ _).mpr ⟨h₂,rfl⟩,
      (union_iff _ _ _).mpr ⟨h₃,rfl⟩,(union_iff _ _ _).mpr ⟨h₄,rfl⟩]
    rfl

/-- Source identity of a named inference within its own application.
A closed import can already contain identically spelled rules from
several instances, so its ordered positions are authoritative. -/
inductive RuleLabel where
  | rewrite (owner : Nat) (name : String)
  | equation (owner : Nat) (name : String)
  | inference (owner : Nat) (name : String)
  | supplied (origin : Origin)
  deriving DecidableEq

abbrev RuleEntry := ModuleAlgebra.Entry Origin Origin (Written Rule)

def ruleLabel (x : RuleEntry) : RuleLabel :=
  if x.origin.imported then .supplied x.origin else
  match x.body.body.goal with
  | .rewriting .. => .rewrite x.origin.application x.body.body.label
  | .equation .. => .equation x.origin.application x.body.body.label
  | .judgment .. => .inference x.origin.application x.body.body.label

def Agrees (s : Scope) : Prop :=
  ∀ x ∈ s.rules, ∀ y ∈ s.rules, ruleLabel x = ruleLabel y → x.body = y.body

instance (s : Scope) : Decidable (Agrees s) := by unfold Agrees; infer_instance

/-- Only the first occurrence of an identical declaration is kept.
The positions recorded at all later declarations remain unchanged. -/
def distinct (s : Scope) : Scope :=
  let keys := s.rules.map ruleLabel
  {s with rules := (s.rules.zipIdx.filter fun (x,i) => keys.idxOf (ruleLabel x) == i).map Prod.fst}

theorem distinct_mem {s : Scope} {x : RuleEntry} :
    x ∈ (distinct s).rules ↔ s.rules[(s.rules.map ruleLabel).idxOf (ruleLabel x)]? = some x := by
  simp only [distinct,List.mem_map,List.mem_filter,Prod.exists,List.mk_mem_zipIdx_iff_getElem?,
    beq_iff_eq]
  constructor
  · rintro ⟨item,i,⟨present,rfl⟩,rfl⟩; exact present
  · intro h; exact ⟨x,_,⟨h,rfl⟩,rfl⟩

theorem distinct_order (s : Scope) : (distinct s).rules.Sublist s.rules := by
  let keys := s.rules.map ruleLabel
  have kept := (List.filter_sublist (p := fun p : RuleEntry × Nat =>
    keys.idxOf (ruleLabel p.1) == p.2) (l := s.rules.zipIdx)).map Prod.fst
  rw [List.zipIdx_map_fst] at kept
  exact kept

theorem Agrees.covered {s : Scope} (h : Agrees s) {x : RuleEntry} (here : x ∈ s.rules) :
    ∃ y ∈ (distinct s).rules, ruleLabel y = ruleLabel x ∧ y.body = x.body := by
  have entry := List.getElem?_idxOf (List.mem_map_of_mem (f := ruleLabel) here)
  rw [List.getElem?_map] at entry
  obtain ⟨y,inside,same⟩ := Option.map_eq_some_iff.mp entry
  exact ⟨y,distinct_mem.mpr (by rw [same,inside]),same,h _ (List.mem_of_getElem? inside) _ here same⟩

def identify (s : Scope) : Decode Scope :=
  if Agrees s then .ok (distinct s) else .error "conflicting declarations of the same rule"

#print axioms distinct_order
#print axioms Agrees.covered

#print axioms at_origin
#print axioms spelling_issue
#print axioms join_iff

end ParametricJoins
end Mettapedia.GSLT.LanguageDef.ModuleSource
