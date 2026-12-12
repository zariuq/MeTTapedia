module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsMeaning
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Choosing inputs of scoped inference calls

A position can serve as an input if each formal it needs is available
from an earlier answer or a supplied position of the enclosing judgment.
Each requirement is a disjunction of possible suppliers. Starting with
the declared inputs, repeatedly drop positions with an unmet requirement.
One pass can expose new dependencies through another judgment.

The result is the greatest stable subset for this syntactic criterion.
It proposes a way to ask for a derivation. It makes no claim that a
particular higher-order match is invertible or that search terminates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.InputPositions

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (Leaf slots)
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (bindNames)

abbrev Port := String × Nat

structure Need where
  input : Port
  suppliers : List Port
deriving Repr, DecidableEq

def Supported (ns : List Need) (available : List Port) (x : Port) : Prop :=
  ∀ c ∈ ns, c.input = x → ∃ p ∈ c.suppliers, p ∈ available

def Stable (ns : List Need) (available : List Port) : Prop :=
  ∀ x ∈ available, Supported ns available x

def keep (ns : List Need) (available : List Port) (x : Port) :=
  ns.all fun c => c.input != x || c.suppliers.any (· ∈ available)

theorem keep_iff (ns : List Need) (available : List Port) (x : Port) :
    keep ns available x = true ↔ Supported ns available x := by
  simp [keep, Supported, imp_iff_not_or]

def prune (ns : List Need) (available : List Port) :=
  available.filter (keep ns available)

theorem shrinks (ns : List Need) (available : List Port)
    (changed : prune ns available ≠ available) : (prune ns available).length < available.length := by
  refine lt_of_le_of_ne (List.length_filter_le _ _) ?_
  intro h
  exact changed (List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp h))

def solve (ns : List Need) (available : List Port) : List Port :=
  if _h : prune ns available = available then available
  else solve ns (prune ns available)
termination_by available.length
decreasing_by exact shrinks ns available _h

theorem survives {ns : List Need} {smaller available : List Port}
    (stable : Stable ns smaller) (inside : smaller ⊆ available) :
    smaller ⊆ prune ns available := by
  intro x mem
  refine List.mem_filter.mpr ⟨inside mem,(keep_iff ..).mpr ?_⟩
  intro c hc applies
  obtain ⟨p,hp,seen⟩ := stable x mem c hc applies
  exact ⟨p,hp,inside seen⟩

theorem greatest (ns : List Need) (available : List Port) :
    solve ns available ⊆ available ∧ Stable ns (solve ns available) ∧
    ∀ other ⊆ available, Stable ns other → other ⊆ solve ns available := by
  induction available using solve.induct ns with
  | case1 xs same =>
    rw [solve, dite_eq_left same]
    refine ⟨List.Subset.refl _,?_,fun _ h _ => h⟩
    intro x h
    have mem : x ∈ prune ns xs := same.symm ▸ h
    exact (keep_iff ..).mp (List.mem_filter.mp mem).2
  | case2 xs changed ih =>
    rw [solve, dite_eq_right changed]
    exact ⟨fun _ h => (List.mem_filter.mp (ih.1 h)).1,ih.2.1,fun _ h stable =>
      ih.2.2 _ (survives stable h) stable⟩

/-- A port occurrence and the formals used at that position. -/
abbrev Field := Port × List String

/-- Resolve a named lambda before collecting dependencies. A variable
bound inside an argument cannot be supplied by another judgment. -/
def fields (c : Call) (scope : List String) : List Field :=
  c.args.zipIdx.map fun (p,i) =>
    ((c.head,i),(bindNames [] p).freeFvarNames.filter (· ∉ scope))

def suppliers (head : List Field) (v : String) : List Port :=
  head.filterMap fun (p,xs) => if v ∈ xs then some p else none

def requirements (head : List Field) (bound : List String) (slot : Field) : List Need :=
  (slot.2.filter (· ∉ bound)).map fun x => ⟨slot.1,suppliers head x⟩

def uses (l : Leaf) := fields l.call (l.scope.map Prod.fst)

def collect (head : List Field) (bound : List String) : List Leaf → List Need
  | [] => []
  | l :: ls => (uses l).flatMap (requirements head bound) ++
      collect head ((uses l).flatMap Prod.snd ++ bound) ls

def constraints (r : Inference) := collect (fields r.conclusion []) [] (slots r)

def provided (head : List Field) (inputs : List Port) (x : String) : Prop :=
  ∃ field ∈ head, x ∈ field.2 ∧ field.1 ∈ inputs

/-- At the time of a call every needed formal has a supplier in the
conclusion or has occurred in a preceding answer. -/
def Ready (head : List Field) (inputs : List Port) (bound : List String) : List Leaf → Prop
  | [] => True
  | l :: ls =>
    (∀ field ∈ uses l, field.1 ∈ inputs →
      ∀ x ∈ field.2, x ∈ bound ∨ provided head inputs x) ∧
    Ready head inputs ((uses l).flatMap Prod.snd ++ bound) ls

theorem provided_iff (head : List Field) (inputs : List Port) (x : String) :
    provided head inputs x ↔ ∃ p ∈ suppliers head x, p ∈ inputs := by
  constructor
  · rintro ⟨⟨p,xs⟩,mem,here,live⟩
    exact ⟨p,List.mem_filterMap.mpr ⟨(p,xs),mem,ite_eq_left here⟩,live⟩
  · rintro ⟨p,mem,live⟩
    obtain ⟨⟨q,xs⟩,inHead,h⟩ := List.mem_filterMap.mp mem
    change (if x ∈ xs then some q else none) = some p at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨_,inHead,by assumption,live⟩
    · contradiction

theorem stable_iff (ns : List Need) (inputs : List Port) :
    Stable ns inputs ↔ ∀ c ∈ ns, c.input ∈ inputs → ∃ p ∈ c.suppliers, p ∈ inputs :=
  ⟨fun h c m on => h _ on c m rfl, fun h _ on c m e => h c m (e.symm ▸ on)⟩

theorem collect_iff (head : List Field) (inputs : List Port) (ls : List Leaf) (bound : List String) :
    Stable (collect head bound ls) inputs ↔ Ready head inputs bound ls := by
  induction ls generalizing bound with
  | nil => simp [collect,stable_iff,Ready]
  | cons l ls ih =>
    rw [collect,stable_iff,List.forall_mem_append,Ready,← ih,stable_iff]
    refine and_congr_left fun _ => ?_
    constructor
    · intro h field mem on x found
      by_cases before : x ∈ bound
      · exact .inl before
      apply Or.inr
      rw [provided_iff]
      exact h ⟨field.1,suppliers head x⟩ (List.mem_flatMap.mpr ⟨field,mem,List.mem_map.mpr
        ⟨x,List.mem_filter.mpr ⟨found,by simpa using before⟩,rfl⟩⟩) on
    · intro h c mem on
      obtain ⟨field,m,inside⟩ := List.mem_flatMap.mp mem
      obtain ⟨x,found,rfl⟩ := List.mem_map.mp inside
      obtain ⟨seen,after⟩ := List.mem_filter.mp found
      exact (provided_iff head inputs x).mp
        ((h field m on x seen).resolve_left (by simpa using after))

def Usable (rules : List Inference) (inputs : List Port) :=
  ∀ r ∈ rules, Ready (fields r.conclusion []) inputs [] (slots r)

theorem usable_iff (rules : List Inference) (inputs : List Port) :
    Usable rules inputs ↔ Stable (rules.flatMap constraints) inputs := by
  simp only [Usable,← collect_iff,stable_iff,constraints,List.forall_mem_flatMap]

def declared (ds : List Declaration) : List Port :=
  ds.flatMap fun d => (List.range d.inputs.length).map (d.name, ·)

def infer (ds : List Declaration) (rules : List Inference) :=
  solve (rules.flatMap constraints) (declared ds)

theorem infer_greatest (ds : List Declaration) (rules : List Inference) :
    infer ds rules ⊆ declared ds ∧ Usable rules (infer ds rules) ∧
      ∀ inputs ⊆ declared ds, Usable rules inputs → inputs ⊆ infer ds rules := by
  simp only [usable_iff]
  exact greatest _ _

#print axioms infer_greatest

/-- Adding rules on an unchanged signature may make an old input
unavailable. The maximal set cannot acquire new positions. -/
theorem antitone (ds : List Declaration) {earlier later : List Inference} (grows : earlier ⊆ later) :
    infer ds later ⊆ infer ds earlier := by
  obtain ⟨le,ok,_⟩ := infer_greatest ds later
  exact (infer_greatest ds earlier).2.2 _ le (fun r mem => ok r (grows mem))

/-- When some directions are fixed by a provider, existence of a
usable projection keeping those inputs is checked at the greatest one. -/
theorem fixed_iff (ds : List Declaration) (rules : List Inference) (fixed : List Port) :
    fixed ⊆ infer ds rules ↔
      ∃ inputs ⊆ declared ds, fixed ⊆ inputs ∧ Usable rules inputs := by
  obtain ⟨le,ok,maximal⟩ := infer_greatest ds rules
  constructor
  · intro keeps
    exact ⟨_,le,keeps,ok⟩
  · rintro ⟨xs,inside,keeps,valid⟩ _ h
    exact maximal xs inside valid (keeps h)

namespace Examples

def point := TypeExpr.base "Point"
def relation : Declaration := ⟨"R",[point,point],[],.ordinary⟩
def edge (x y : String) : Premise := .call ⟨"R",[.fvar x,.fvar y]⟩
def compose (first second : Premise) : Inference :=
  ⟨"Compose",[("x",point),("y",point),("z",point)],[first,second],
    ⟨"R",[.fvar "x",.fvar "z"]⟩⟩
def forward := compose (edge "x" "y") (edge "y" "z")
def backward := compose (edge "y" "z") (edge "x" "y")

def abstraction (name arg : String) : Call :=
  ⟨"R",[.lambda (some name) (.apply "app" [.fvar "f", .fvar arg])]⟩

theorem scope :
    fields (abstraction "x" "x") [] = fields (abstraction "y" "y") [] ∧
    fields (abstraction "x" "x") [] ≠ fields (abstraction "y" "x") [] := by
  decide +kernel

theorem directions :
    infer [relation] [forward] = [("R",0)] ∧ infer [relation] [backward] = [("R",1)] ∧
    infer [relation] [forward,backward] = [] := by decide +kernel

/-- An empty intersection means that no single nonempty selection
satisfies both dependency orders. It says nothing about provability. -/
theorem no_common_input (xs : List Port) (inside : xs ⊆ declared [relation])
    (valid : Usable [forward,backward] xs) : xs = [] := by
  have none := (infer_greatest [relation] [forward,backward]).2.2 xs inside valid
  rw [directions.2.2] at none
  exact List.eq_nil_of_subset_nil none

end Examples

#print axioms antitone
#print axioms fixed_iff
#print axioms Examples.no_common_input

end Mettapedia.GSLT.Compilation.Correctness.InputPositions
