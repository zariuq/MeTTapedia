module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
public import Mettapedia.GSLT.Compilation.Correctness.HypothesisSubstitution

/-!
# Composition of extensions over a common signature

An authored position can contribute many checked formations. An extension
selects the whole family at each of its positions. A join takes the union
of the selected positions. This permits shared origins and leaves repeated
declarations at distinct positions available.

The proof below acts on sequents in their actual parameter frames.
Changing the caller's parameters transports the entire local context.
A new family of rules is conservative on an old set of conclusions if
old conclusions depend only on old premises and each new rule concludes
outside that set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyExtensions

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations arities)
open HypotheticalJudgments (Sequent JudgmentAt HypotheticalPresentation)


open Mettapedia.OSLF.Binding (Signature MetaArity)

section Rules

variable {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
  (G : HypotheticalPresentation arity) {B C : Frame S}

/-- Every source site is a rule of the restriction precisely at the
chosen positions. This works even for an infinite family of instances. -/
def restrict (P : G.Site → Prop) : HypotheticalPresentation arity where
  Site := {i // P i}
  rule i := G.rule i.val

abbrev Answers (s : Sequent arity B) :=
  (G.sequents.firings (fun q (_ : Unit) => Sequent.encode q)).calls.leastModel s ()

theorem answers_iff (s : Sequent arity B) : Answers G s ↔ G.Derives s :=
  G.transform_iff_derives (fun q (_ : Unit) => q) (fun q => ⟨q,(),rfl⟩) s ()

theorem forget {P : G.Site → Prop} {s : Sequent arity B}
    (d : (restrict G P).Derives s) : G.Derives s := by
  induction d with
  | hypothesis assumed => exact .hypothesis assumed
  | rule i θ hs _ ih => exact .rule i.val θ hs ih

theorem include_sites {P Q : G.Site → Prop} (subset : ∀ i, P i → Q i)
    {s : Sequent arity B} (d : (restrict G P).Derives s) : (restrict G Q).Derives s := by
  induction d with
  | hypothesis assumed => exact .hypothesis assumed
  | rule i θ hs _ ih => exact .rule (G := restrict G Q) ⟨i.val,subset i.val i.property⟩ θ hs ih

theorem cover {P : G.Site → Prop} (all : ∀ i, P i) {s : Sequent arity B} :
    (restrict G P).Derives s ↔ G.Derives s := by
  refine ⟨forget G,fun h => ?_⟩
  induction h with
  | hypothesis assumed => exact .hypothesis assumed
  | rule i θ hs _ ih => exact .rule (G := restrict G P) ⟨i,all i⟩ θ hs ih

/-- To be conservative on a collection of heads, all rules producing
one of them must be available already, with every premise still in the
collection. The surrounding hypotheses may mention other heads. -/
theorem conservative (P : G.Site → Prop) (old : Head → Prop)
    (already : ∀ i, old (G.rule i).conclusion.head → P i)
    (closed : ∀ i, old (G.rule i).conclusion.head →
      ∀ p ∈ (G.rule i).premises, old p.judgment.head)
    {s : Sequent arity B} (visible : old s.conclusion.head) :
    Answers (restrict G P) s ↔ Answers G s := by
  rw [answers_iff,answers_iff]
  refine ⟨forget G,fun h => ?_⟩
  induction h with
  | hypothesis assumed => exact .hypothesis assumed
  | rule i θ hs _ ih =>
    exact .rule (G := restrict G P) ⟨i,already i visible⟩ θ hs (fun p hp => ih p hp (closed i visible p hp))

/-- The extension operation and the substitution are independent. An
answer may be moved and weakened in the same step. -/
theorem extend {P Q : G.Site → Prop} (subset : ∀ i, P i → Q i)
    {s : Sequent arity B} (answer : Answers (restrict G P) s)
    (σ : Assignment B.arity C.arity) (new : List (JudgmentAt arity C s.context))
    (supplied : (restrict G Q).Supports new (s.instantiate σ).hypotheses) :
    Answers (restrict G Q) (B := C) ⟨s.context,new,s.conclusion.instantiate σ⟩ := by
  have included := include_sites G subset ((answers_iff _ _).mp answer)
  exact (answers_iff _ _).mpr
    ((restrict G Q).apply_open_derivation included σ new supplied)

end Rules


section Transfer

open HypotheticalJudgments (HypotheticalInference)

variable {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
  {G H : HypotheticalPresentation arity} {B : Frame S}

private theorem application {r : HypotheticalInference arity} (mem : ∃ j, H.rule j = r)
    (θ : Assignment r.frame.arity B.arity)
    (hs : List (JudgmentAt arity B r.context))
    (children : ∀ p ∈ r.premises, H.Derives (p.sequent θ hs)) :
    H.Derives ⟨r.context,hs,r.conclusion.instantiate θ⟩ := by
  obtain ⟨j,rfl⟩ := mem
  exact .rule j θ hs children

theorem transport (includeRule : ∀ i, ∃ j, H.rule j = G.rule i)
    {s : Sequent arity B} (h : Answers G s) : Answers H s := by
  apply (answers_iff H _).mpr
  replace h := (answers_iff G _).mp h
  induction h with
  | hypothesis assumed => exact .hypothesis assumed
  | rule i θ hs _ ih => exact application (includeRule i) θ hs ih

end Transfer

section Family

open FamilyFormation (validate_iff)
open FamilyFormation.Sequents (program)
open HypotheticalJudgments (HypotheticalInference)
open ParametricDecode (Rule)

variable {H : Sorts} {V : Type} (d : Declarations H)

abbrev layer (xs : List (Scheme H Rule)) : Declarations H := {d with rules := xs}

abbrev rules (xs : List (Scheme H Rule)) (V : Type) :
    HypotheticalPresentation (arities d V) :=
  (program (layer d xs)).instances V

/-- All solutions checked at one source declaration. This speaks only
about the rule and its signature, before choosing a position for it. -/
def Reading (r : Scheme H Rule) (result : HypotheticalInference (arities d V)) : Prop :=
  ∃ ts, ∃ (b : ParametricSource.Components (ParametricSource.atSorts d r.body ts))
    (σ : Parameter r.names → Ty H V),
    (∃ p, SortInference.constraints d r.body = .ok p ∧ FamilyFormation.Solved p ts) ∧
    ParametricSource.reconstruct d r.body ts = .ok (ParametricSource.claims _ b) ∧
    SortInstantiation.hypothetical σ (ParametricSource.inference _ b) = result

def Emits (xs : List (Scheme H Rule)) (i : Fin xs.length)
    (r : HypotheticalInference (arities d V)) : Prop :=
  ∃ s : (rules d xs V).Site, s.1.position = i ∧ (rules d xs V).rule s = r

/-- All formation choices, including nonprincipal ones, use the same
source position when the declaration is included in another library. -/
theorem emits_iff (xs : List (Scheme H Rule)) (i : Fin xs.length)
    (r : HypotheticalInference (arities d V)) :
    Emits d xs i r ↔ Reading d (xs.get i) r := by
  constructor
  · rintro ⟨⟨⟨j,ts,b,check⟩,σ⟩,eq,result⟩
    change j = i at eq
    subst j
    have formed := (validate_iff _ _ _ _).mp check
    exact ⟨ts,b,σ,formed.sorts,formed.terms,result⟩
  · rintro ⟨ts,b,σ,solved,read,result⟩
    have check := (validate_iff (layer d xs) i ts (ParametricSource.claims _ b)).mpr ⟨solved,read⟩
    exact ⟨⟨⟨i,ts,b,check⟩,σ⟩,rfl,result⟩

/-- A position-wise embedding covers precisely the checked instances
from the chosen positions of the receiving declaration. -/
theorem window {xs ys : List (Scheme H Rule)} (f : Fin xs.length → Fin ys.length)
    (same : ∀ i, ys.get (f i) = xs.get i)
    {B : Frame (objects d V)} (s : Sequent (arities d V) B) :
    Answers (rules d xs V) s ↔ Answers
      (restrict (rules d ys V) (fun u => ∃ i, f i = u.1.position)) s := by
  have move (i : Fin xs.length) (r : HypotheticalInference (arities d V)) :
      Emits d xs i r ↔ Emits d ys (f i) r := by
    rw [emits_iff,emits_iff,same]
  constructor
  · apply transport
    intro k
    obtain ⟨u,hu,eq⟩ := (move k.1.position _).mp ⟨k,rfl,rfl⟩
    exact ⟨⟨u,_,hu.symm⟩,eq⟩
  · apply transport
    rintro ⟨u,i,hi⟩
    obtain ⟨k,_,eq⟩ := (move i _).mpr ⟨u,hi.symm,rfl⟩
    exact ⟨k,eq⟩

theorem inclusion {xs ys : List (Scheme H Rule)} (f : Fin xs.length → Fin ys.length)
    (same : ∀ i, ys.get (f i) = xs.get i)
    {B : Frame (objects d V)} {s : Sequent (arities d V) B}
    (h : Answers (rules d xs V) s) :
    Answers (rules d ys V) s := by
  have restricted := (window d f same s).mp h
  exact (answers_iff _ _).mpr (forget _ ((answers_iff _ _).mp restricted))


def Forms (r : Scheme H Rule) : Prop :=
  ∃ ts, ∃ b : ParametricSource.RuleBody (ParametricSource.atSorts d r.body ts),
    (∃ p, SortInference.constraints d r.body = .ok p ∧ FamilyFormation.Solved p ts) ∧
    ParametricSource.reconstruct d r.body ts = .ok b

theorem admissible_iff (xs : List (Scheme H Rule)) :
    FamilyFormation.Admissible (layer d xs) ↔ ∀ r ∈ xs, Forms d r := by
  constructor
  · intro all r hr
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    obtain ⟨ts,b,formed⟩ := all i
    exact ⟨ts,b,formed.sorts,formed.terms⟩
  · intro all i
    obtain ⟨ts,b,solved,read⟩ := all _ (List.get_mem xs i)
    exact ⟨ts,b,solved,read⟩

/-- No additional sort solution can appear merely from adding or
permuting sibling rules. -/
theorem admissible_join (xs ys : List (Scheme H Rule)) :
    FamilyFormation.Admissible (layer d (xs ++ ys)) ↔
      FamilyFormation.Admissible (layer d xs) ∧ FamilyFormation.Admissible (layer d ys) := by
  simp only [admissible_iff,List.mem_append,or_imp,forall_and]

def first (xs ys : List (Scheme H Rule)) (i : Fin xs.length) : Fin (xs ++ ys).length :=
  ⟨i.val,by simp; omega⟩

def second (xs ys : List (Scheme H Rule)) (i : Fin ys.length) : Fin (xs ++ ys).length :=
  ⟨xs.length + i.val,by simp⟩

theorem first_get (xs ys : List (Scheme H Rule)) (i : Fin xs.length) :
    (xs ++ ys).get (first xs ys i) = xs.get i :=
  List.getElem_append_left i.isLt

theorem second_get (xs ys : List (Scheme H Rule)) (i : Fin ys.length) :
    (xs ++ ys).get (second xs ys i) = ys.get i := by
  simp only [List.get_eq_getElem,second]
  rw [List.getElem_append_right (by omega)]
  simp

/-- A proof may be specialized and weakened as its library is included.
The sort substitution at each use of a declaration can differ. -/
theorem join (xs ys : List (Scheme H Rule)) {B C : Frame (objects d V)}
    {s : Sequent (arities d V) B} (σ : Assignment B.arity C.arity)
    (new : List (JudgmentAt (arities d V) C s.context))
    (keep : ∀ j ∈ s.hypotheses, j.instantiate σ ∈ new)
    (h : FamilyFormation.Sequents.Derives (layer d xs) B s ∨ FamilyFormation.Sequents.Derives (layer d ys) B s) :
    Answers (rules d (xs ++ ys) V) (B := C)
      ⟨s.context,new,s.conclusion.instantiate σ⟩ := by
  have proof : Answers (rules d (xs ++ ys) V) s := by
    rcases h with left | right
    · exact inclusion d (first xs ys) (first_get xs ys)
        ((FamilyFormation.Sequents.transform_iff (d := layer d xs) B s).mpr left)
    · exact inclusion d (second xs ys) (second_get xs ys)
        ((FamilyFormation.Sequents.transform_iff (d := layer d ys) B s).mpr right)
  let G := rules d (xs ++ ys) V
  have lifted := G.derives_instantiate ((answers_iff G _).mp proof) σ
  apply (answers_iff G _).mpr
  apply G.derives_of_included_hypotheses lifted
  intro j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
  exact keep k hk

/-- The conservative-extension test is on source declarations and
all of their valid formations. Newly opened hypotheses are still
local to each premise. -/
theorem conservative_join (xs ys : List (Scheme H Rule))
    (old : Occurrence (relations d) V → Prop)
    (closed : ∀ r ∈ xs, ∀ t, Reading d r t → old t.conclusion.head →
      ∀ p ∈ t.premises, old p.judgment.head)
    (fresh : ∀ r ∈ ys, ∀ t, Reading d r t → ¬ old t.conclusion.head)
    {B : Frame (objects d V)} (s : Sequent (arities d V) B) (visible : old s.conclusion.head) :
    Answers (rules d (xs ++ ys) V) s ↔ FamilyFormation.Sequents.Derives (layer d xs) B s := by
  refine Iff.trans ?_ (FamilyFormation.Sequents.transform_iff (d := layer d xs) B s)
  refine Iff.trans ?_ (window d (first xs ys) (first_get xs ys) s).symm
  let G := rules d (xs ++ ys) V
  have read (k : G.Site) : Reading d ((xs ++ ys).get k.1.position) (G.rule k) :=
    (emits_iff d _ _ _).mp ⟨k,rfl,rfl⟩
  have early (k : G.Site) (seen : old (G.rule k).conclusion.head) :
      k.1.position.val < xs.length := by
    by_contra hl
    have later : (xs ++ ys).get k.1.position ∈ ys := by
      rw [List.get_eq_getElem,List.getElem_append_right (by omega)]
      exact List.getElem_mem _
    exact fresh _ later _ (read k) seen
  symm
  apply conservative G _ _ _ _ visible
  · intro k seen
    exact ⟨⟨k.1.position.val,early k seen⟩,rfl⟩
  · intro k seen
    have earlier : (xs ++ ys).get k.1.position ∈ xs := by
      rw [List.get_eq_getElem,List.getElem_append_left (early k seen)]
      exact List.getElem_mem _
    exact closed _ earlier _ (read k) seen

section Parts

variable {I : Type*} [Nonempty I] (parts : I → List (Scheme H Rule))
    {allRules : List (Scheme H Rule)} {B : Frame (objects d V)}

private theorem from_member {xs : List (Scheme H Rule)}
    {r : Scheme H Rule} (member : r ∈ xs)
    {t : HypotheticalInference (arities d V)} (read : Reading d r t) :
    ∃ k, (rules d xs V).rule k = t := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
  obtain ⟨k,_,eq⟩ := (emits_iff d xs i t).mpr read
  exact ⟨k,eq⟩

private theorem contained {xs ys : List (Scheme H Rule)}
    (inc : xs ⊆ ys) {s : Sequent (arities d V) B}
    (proof : FamilyFormation.Sequents.Derives (layer d xs) B s) :
    Answers (rules d ys V) s := by
  apply transport (G := rules d xs V) _
    ((FamilyFormation.Sequents.transform_iff (d := layer d xs) B s).mpr proof)
  intro k
  exact from_member d (inc (List.get_mem xs k.1.position))
    ((emits_iff d xs _ _).mp ⟨k,rfl,rfl⟩)

/-- An exact criterion on individual declaration readings. Each premise
may be supplied by a different component, beneath its own binders and
local hypotheses. Every such application must have an answer somewhere
for assembly to introduce no new answers. -/
theorem parts_iff
    (union : ∀ r, r ∈ allRules ↔ ∃ i, r ∈ parts i) :
    (∀ s : Sequent (arities d V) B, Answers (rules d allRules V) s ↔
      ∃ i, FamilyFormation.Sequents.Derives (layer d (parts i)) B s) ↔
    ∀ r ∈ allRules, ∀ t : HypotheticalInference (arities d V), Reading d r t →
      ∀ (θ : Assignment t.frame.arity B.arity)
        (hs : List (JudgmentAt (arities d V) B t.context)),
      (∀ p ∈ t.premises, ∃ i,
        FamilyFormation.Sequents.Derives (layer d (parts i)) B (p.sequent θ hs)) →
      ∃ i, FamilyFormation.Sequents.Derives (layer d (parts i)) B
        ⟨t.context,hs,t.conclusion.instantiate θ⟩ := by
  constructor
  · intro same r member t reading θ hs children
    refine (same ⟨t.context,hs,t.conclusion.instantiate θ⟩).mp
      ((answers_iff _ _).mpr (application (from_member d member reading) θ hs ?_))
    exact fun p m => (answers_iff _ _).mp ((same (p.sequent θ hs)).mpr (children p m))
  · intro closed s
    constructor
    · intro answer
      replace answer := (answers_iff _ _).mp answer
      induction answer with
      | hypothesis given =>
        obtain ⟨i⟩ := ‹Nonempty I›
        exact ⟨i,.hypothesis given⟩
      | rule site θ hs _ ih =>
        exact closed _ (List.get_mem _ site.1.position) _
          ((emits_iff d _ _ _).mp ⟨site,rfl,rfl⟩) θ hs ih
    · rintro ⟨i,proof⟩
      exact contained d (xs := parts i) (fun r m => (union r).mpr ⟨i,m⟩) proof

/-- A structural sufficient condition. Each instance has a home for
its conclusion. Every home contains all clauses introducing its own
judgments, and is closed under their premise heads. -/
theorem independent
    (union : ∀ r, r ∈ allRules ↔ ∃ i, r ∈ parts i)
    (visible : I → Occurrence (relations d) V → Prop)
    (owns : ∀ i r, r ∈ parts i → ∀ t : HypotheticalInference (arities d V),
      Reading d r t → visible i t.conclusion.head)
    (locality : ∀ i r, r ∈ allRules → ∀ t : HypotheticalInference (arities d V),
      Reading d r t → visible i t.conclusion.head →
      r ∈ parts i ∧ ∀ p ∈ t.premises, visible i p.judgment.head)
    (s : Sequent (arities d V) B) :
    Answers (rules d allRules V) s ↔ ∃ i, FamilyFormation.Sequents.Derives (layer d (parts i)) B s := by
  have inside (i : I) (y : Sequent (arities d V) B)
      (proof : (rules d allRules V).Derives y) (seen : visible i y.conclusion.head) :
      (rules d (parts i) V).Derives y := by
    induction proof with
    | hypothesis given => exact .hypothesis given
    | rule site θ hs _ ih =>
      have read := (emits_iff d allRules site.1.position _).mp ⟨site,rfl,rfl⟩
      obtain ⟨mem,children⟩ := locality i _ (List.get_mem _ _) _ read seen
      exact application (from_member d mem read) θ hs (fun p m => ih p m (children p m))
  constructor
  · intro yes
    have proof := (answers_iff _ _).mp yes
    cases proof with
    | hypothesis given =>
      obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨i,.hypothesis given⟩
    | rule site θ hs given =>
      obtain ⟨i,m⟩ := (union _).mp (List.get_mem allRules site.1.position)
      have read := (emits_iff d allRules site.1.position _).mp ⟨site,rfl,rfl⟩
      exact ⟨i,(FamilyFormation.Sequents.instances_iff (d := layer d (parts i)) (B := B)).mp
        (inside i _ (.rule site θ hs given) (owns i _ m _ read))⟩
  · rintro ⟨i,proof⟩
    exact contained d (xs := parts i) (fun r m => (union r).mpr ⟨i,m⟩) proof

#print axioms parts_iff
#print axioms independent

end Parts

end Family
end Mettapedia.GSLT.Compilation.Correctness.FamilyExtensions
