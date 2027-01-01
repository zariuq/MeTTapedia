module

public import Mettapedia.GSLT.Compilation.Correctness.MovementChoices

/-!
# Simultaneous choices at the source positions

Each statement has a list of possible readings. An address consists of
one index per statement, so a client can change one reading without
building the Cartesian product. The declarative characterization uses
only the source vocabulary, the admissible choices of readings and
formation in the resulting signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource.Movements (Movement Section)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern TypeExpr)
open ParametricDecode (Rule Context heads)
open JudgmentViews (views)
open CollectionViews (term)
open SortEnumeration (choices sorts)


variable {A : Type}

def pick : List (List A) → List Nat → Option (List A)
  | [],[] => some []
  | xs :: xss,i :: is => do return (← xs[i]?) :: (← pick xss is)
  | _,_ => none

theorem pick_iff (xss : List (List A)) (xs : List A) :
    (∃ indices, pick xss indices = some xs) ↔ List.Forall₂ (· ∈ ·) xs xss := by
  induction xss generalizing xs with
  | nil =>
    constructor
    · rintro ⟨_ | ⟨_,_⟩,ok⟩
      · cases ok
        exact .nil
      · contradiction
    · intro h
      cases h
      exact ⟨[],rfl⟩
  | cons ys yss ih =>
    constructor
    · rintro ⟨_ | ⟨i,is⟩,ok⟩
      · contradiction
      simp only [pick,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨x,seen,rest,found,rfl⟩ := ok
      exact .cons (List.mem_of_getElem? seen) ((ih _).mp ⟨is,found⟩)
    · intro h
      cases h with
      | cons head tail =>
        obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp head
        obtain ⟨is,there⟩ := (ih _).mpr tail
        exact ⟨i :: is,by simp [pick,here,there]⟩

theorem admissible_from (c : Context) (ok : FamilyFormation.Admissible c.signature) :
    ∃ n, ∀ k ≥ n, SortEnumeration.complete c.families c.signature k := by
  let d := c.signature
  let seen := fun i n =>
    ∃ s ∈ SortEnumeration.sites c.families d i n, s.position = i
  have every (i : FamilyFormation.Position d) :
      ∃ n, ∀ k ≥ n, seen i k := by
    obtain ⟨s,rfl⟩ := (FamilyFormation.admissible_iff _).mp ok i
    obtain ⟨n,issued⟩ := SortEnumeration.issued c.families d s
    exact ⟨n,fun k le => ⟨s,issued k le,rfl⟩⟩
  obtain ⟨n,h⟩ := SortEnumeration.together (P := seen) (xs := List.finRange d.rules.length)
    (fun i _ => every i)
  exact ⟨n,fun k le => List.all_eq_true.mpr (fun i mem =>
    List.any_eq_true.mpr (by
      obtain ⟨s,atLevel,eq⟩ := h k le i mem
      exact ⟨s,atLevel,decide_eq_true eq⟩))⟩

/-- Selection of a module application and its declaration vocabulary is
shared by every subsequent interpretation of the ambiguous clauses. -/
structure Prepared (docs : Files Authored) where
  entry : Entry
  family : Owned.Family Section
  vocabulary : Context
  application : Entry.choose (modules docs) .nominal = some entry
  selected : Owned.select docs.library docs.main entry.value = .ok family
  declared : Movements.vocabulary entry.language family.contents = .ok vocabulary

def collect (docs : Files Authored) : LbnfDecode.Decode (Prepared docs) := do
  match chosen : Entry.choose (modules docs) .nominal with
  | none => throw "theory application failed"
  | some e =>
    match selected : Owned.select docs.library docs.main e.value with
    | .error msg => throw msg
    | .ok f =>
      match declared : vocabulary e.language f.contents with
      | .error msg => throw msg
      | .ok c => return ⟨e,f,c,chosen,selected,declared⟩

/-- Clause selection sees the interpreted language, its declarations
and the derived sort vocabulary. A receiver chooses what to retain
when the entire chosen signature has been admitted. -/
structure Selection (Result : Type) where
  language : LanguageDef.Source
  family : Owned.Family Section
  vocabulary : Context
  receive : (c : Context) → FamilyFormation.Admissible c.signature → Result

namespace Selection

variable {A : Type} (p : Selection A)

abbrev Clause := Declaration p.vocabulary
abbrev statements := p.family.contents.flatMap contents

def menu (n : Nat) : List (List p.Clause) :=
  p.statements.map (alternativesAt p.language p.vocabulary n)

def Readings (xs : List p.Clause) :=
  List.Forall₂ (Reading p.language p.vocabulary) p.statements xs

def context (xs : List p.Clause) : Context :=
  ⟨p.vocabulary.families,{p.vocabulary.signature with rules := xs}⟩

theorem contains {n} {indices : List Nat} {xs : List p.Clause}
    (h : pick (p.menu n) indices = some xs) : p.Readings xs := by
  have read := (pick_iff _ _).mp ⟨_,h⟩
  clear h
  unfold Readings
  unfold menu at read
  generalize p.statements = ss at *
  induction ss generalizing xs with
  | nil =>
    simp only [List.map_nil] at read
    cases read
    exact .nil
  | cons s ss ih =>
    simp only [List.map_cons] at read
    cases read with
    | cons h t => exact .cons (listed _ _ h) (ih t)

theorem simultaneous {xs : List p.Clause} (valid : p.Readings xs) :
    ∃ n, ∀ k ≥ n, ∃ indices, pick (p.menu k) indices = some xs := by
  simp only [pick_iff,menu]
  unfold Readings at valid
  generalize p.statements = ss at valid ⊢
  induction valid with
  | nil => exact ⟨0,fun _ _ => .nil⟩
  | cons h _ ih =>
    obtain ⟨a,hs⟩ := listed_from _ _ h
    obtain ⟨b,rest⟩ := ih
    exact ⟨max a b,fun k le => .cons (hs k (le_trans (le_max_left ..) le))
      (rest k (le_trans (le_max_right ..) le))⟩

def issue (n : Nat) (indices : List Nat) : Option A := do
  let rs ← pick (p.menu n) indices
  let c := p.context rs
  if ok : SortEnumeration.complete c.families c.signature n then
    some (p.receive c ((SortEnumeration.admissible_iff ..).mpr ⟨n,ok⟩))
  else none

def Presents (s : A) :=
  ∃ (rs : List p.Clause) (valid : FamilyFormation.Admissible (p.context rs).signature),
    p.Readings rs ∧ s = p.receive (p.context rs) valid

theorem sound {s : A} {n i} (accepted : p.issue n i = some s) : p.Presents s := by
  simp only [issue,bind,Option.bind_eq_some_iff] at accepted
  obtain ⟨rs,chosen,ok⟩ := accepted
  split at ok
  · rename_i formed
    exact ⟨rs,_,p.contains chosen,(Option.some.inj ok).symm⟩
  · contradiction

theorem complete {s : A} (valid : p.Presents s) :
    ∃ n, ∀ k ≥ n, ∃ i, p.issue k i = some s := by
  obtain ⟨rs,formed,read,rfl⟩ := valid
  obtain ⟨a,h⟩ := p.simultaneous read
  obtain ⟨b,t⟩ := admissible_from (p.context rs) formed
  refine ⟨max a b,fun k le => ?_⟩
  obtain ⟨i,chosen⟩ := h k (le_trans (le_max_left ..) le)
  exact ⟨i,by simp [issue,chosen,t k (le_trans (le_max_right ..) le)]⟩

theorem issued_iff (s : A) :
    (∃ n i, p.issue n i = some s) ↔ p.Presents s := by
  constructor
  · rintro ⟨n,i,yes⟩
    exact p.sound yes
  · intro valid
    obtain ⟨n,h⟩ := p.complete valid
    exact ⟨n,h n le_rfl⟩

/-- The inspection mode requests a single fully checked reading.
Its proposals use the same positions and are checked as a group
before they can be used. -/
def first (n : Nat) : Option A := do
  let addresses ← (p.menu n).mapM fun rs =>
    rs.findIdx? fun r =>
      let c := p.context [r]
      SortEnumeration.complete c.families c.signature n
  p.issue n addresses

theorem first_issued {n} {s : A} (found : p.first n = some s) : p.Presents s := by
  obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp found
  exact p.sound accepted

theorem statement_names {rs : List p.Clause} (valid : p.Readings rs) :
    rs.map (·.body.label) = p.statements.map Statement.name := by
  unfold Readings at valid
  generalize p.statements = ss at valid ⊢
  induction valid with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons (reading_name _ _ h) ih

end Selection

namespace Prepared

variable {docs : Files Authored} (p : Prepared docs)

def selection : Selection Assembly :=
  ⟨p.entry.language,p.family,p.vocabulary,fun c valid => ⟨p.entry,p.family,c,valid⟩⟩

abbrev Clause := p.selection.Clause
abbrev statements := p.selection.statements
abbrev menu := p.selection.menu
abbrev Readings := p.selection.Readings
abbrev context := p.selection.context
abbrev issue := p.selection.issue
abbrev Presents := p.selection.Presents
abbrev first := p.selection.first

theorem contains {n} {indices : List Nat} {xs : List p.Clause}
    (h : pick (p.menu n) indices = some xs) : p.Readings xs :=
  p.selection.contains h

theorem simultaneous {xs : List p.Clause} (valid : p.Readings xs) :
    ∃ n, ∀ k ≥ n, ∃ indices, pick (p.menu k) indices = some xs :=
  p.selection.simultaneous valid

theorem sound {s : Assembly} {n i} (accepted : p.issue n i = some s) : p.Presents s :=
  p.selection.sound accepted

theorem complete {s : Assembly} (valid : p.Presents s) :
    ∃ n, ∀ k ≥ n, ∃ i, p.issue k i = some s :=
  p.selection.complete valid

theorem issued_iff (s : Assembly) :
    (∃ n i, p.issue n i = some s) ↔ p.Presents s :=
  p.selection.issued_iff s

theorem first_issued {n} {s : Assembly} (found : p.first n = some s) : p.Presents s :=
  p.selection.first_issued found

theorem labels {s : Assembly} (valid : p.Presents s) :
    s.typed.signature.rules.map (·.body.label) = s.origins.map (·.declaration.name) := by
  obtain ⟨rs,formed,read,rfl⟩ := valid
  have same := p.selection.statement_names read
  refine same.trans ?_
  simp only [selection,Selection.statements,Assembly.origins,Owned.Family.contents,List.flatMap_map,List.map_flatMap]
  apply congrArg (fun f => p.family.items.flatMap f)
  exact funext carried

theorem projected {s : Assembly} (valid : p.Presents s) :
    Entry.choose (modules docs) .nominal = some s.entry ∧
    Owned.apply docs.library docs.main = .ok s.family ∧ s.family.objects = s.entry.value := by
  obtain ⟨_,_,_,rfl⟩ := valid
  exact ⟨p.application,(Owned.selected_iff ..).mp p.selected⟩

theorem site {s : Assembly} (received : p.Presents s) (i : Fin s.origins.length) :
    ∃ k : FamilyFormation.Site s.typed.signature, k.position.val = i.val ∧
      (s.typed.signature.rules.get k.position).body.label = (s.origins.get i).declaration.name := by
  have indexed := p.labels received
  have length := congrArg List.length indexed
  simp only [List.length_map] at length
  let j : FamilyFormation.Position s.typed.signature := ⟨i.val,by rw [length]; exact i.isLt⟩
  obtain ⟨k,position⟩ := (FamilyFormation.admissible_iff _).mp s.admitted j
  refine ⟨k,by rw [position],?_⟩
  rw [position]
  have atIndex := congrArg (fun xs => xs[i.val]?) indexed
  have inside : i.val < s.typed.signature.rules.length := j.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem inside,Option.map_some,Option.some.injEq] at atIndex
  exact atIndex

end Prepared

def select (docs : Files Authored) (n : Nat) : LbnfDecode.Decode Assembly := do
  let p ← collect docs
  let some s := p.first n | throw s!"no checked reading was found at level {n}"
  return s

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements.Prepared.issued_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements.Prepared.labels
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements.Prepared.site
