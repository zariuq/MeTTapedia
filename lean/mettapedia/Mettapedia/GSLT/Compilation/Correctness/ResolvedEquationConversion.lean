module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations
public import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch
public import Mettapedia.GSLT.Compilation.Correctness.ConditionalSupply

/-! # Conditional conversion with local declaration choices

Each finite table contains checked applications of the given declaration
schemes. One scheme can occur several times with different constructors
or sort arguments. The ordinary conditional compiler reads that table.
An application cites its selected equation and matcher, and its premise
ports are those of the scoped execution of that matcher.

To search the union, every finite stage gets successively more work.
The induction on conditional conversion is the existing induction for
language extensions. This is coverage by formed declarations. A typing
judgment on the values of an instance is a separate observation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ScopedEquationExecution (Orientation)
open Engine (RelationEnv)
open Control.FairOccurrenceEnumeration (Enumerates)
open ConversionReads (Ports Firing)
open ConditionalGrowth (Extension)

variable {notationLanguage l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}

/-- The equality used in a guard can be any current layer. Every
returned assignment comes with a trace of its relation reads and child
conversions in the original order. -/
theorem Visit.ports_iff (v : Visit notationLanguage R) (env : RelationEnv) (lang : LanguageDef.Source)
    (T : EquationClosure.Theory) (side : Orientation) (depth : Nat) (s t : Pattern) :
    EquationClosure.Instance .schematic env lang T v.law side depth s t ↔
      ∃ p, Nonempty (Firing lang depth s t (v.compiled.atSide side) p) ∧ p.available env lang T := by
  rw [← ConditionalExecution.fires_iff, v.atSide]
  exact ConversionReads.fires_iff

/-- A disabled matcher has no port trace. The tests in any trace
are checked against the demands at that orientation of the same law. -/
theorem Visit.guards_of_firing (v : Visit notationLanguage R) {lang depth s t side p}
    (fire : Firing lang depth s t (v.compiled.atSide side) p) :
    ∃ tests, EquationFormation.tests (v.compiled.atSide side) = some tests ∧
      tests.length = v.law.premises.length ∧ List.Forall₂
        (fun test goal => EquationFormation.aligned [] test goal = true) tests (v.direction side).demands := by
  suffices ∃ tests, EquationFormation.tests (v.compiled.atSide side) = some tests by
    obtain ⟨tests,h⟩ := this
    exact ⟨tests,h,v.guards side h⟩
  generalize v.compiled.atSide side = reading at fire ⊢
  cases fire <;> exact ⟨_,rfl⟩

structure Tables (notationLanguage : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l) where
  equations : List (Visit notationLanguage R)
  rewrites : List (ResolvedCollections.Visit notationLanguage R)

namespace Tables

variable (B : Tables notationLanguage R)

def language : LanguageDef.Source :=
  {l with equations := B.equations.map Visit.law, rewrites := B.rewrites.map (·.result.source)}

def stage (env : RelationEnv) : FilteredExecution.Stage := ⟨B.language,env,.equational⟩

def visit (i : Fin B.language.equations.length) : Visit notationLanguage R :=
  B.equations.get ⟨i.val,by simpa [language] using i.isLt⟩

theorem equation_at (i : Fin B.language.equations.length) :
    B.language.equations.get i = (B.visit i).law := by
  rw [List.get_eq_getElem]
  simp [language,visit]

/-- Both sides of the instruction at this index came from the same
typed choice, including when two rows have identical bodies. -/
theorem law_at (env : RelationEnv) (i : Fin B.language.equations.length) :
    (ConditionalClosure.compile .schematic env B.language).laws[i.val]? =
      some (B.visit i).compiled := by
  rw [ConditionalClosure.compile,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  exact congrArg (fun q => some (EquationFirings.declareWith .schematic q)) (B.equation_at i)

theorem visit_at (i : Fin B.language.equations.length) : B.equations[i.val]? = some (B.visit i) :=
  List.getElem?_eq_getElem _

def Included (D : Tables notationLanguage R) :=
  B.equations ⊆ D.equations ∧ B.rewrites ⊆ D.rewrites

private theorem indices {α : Type} {xs ys : List α} (inside : xs ⊆ ys) :
    ∃ f : Nat → Nat, ∀ i x, xs[i]? = some x → ys[f i]? = some x := by
  have one (i : Nat) : ∃ j : Nat, ∀ x, xs[i]? = some x → ys[j]? = some x := by
    cases read : xs[i]? with
    | none => exact ⟨0,fun _ e => by contradiction⟩
    | some x =>
      obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp (inside (List.mem_of_getElem? read))
      exact ⟨j,fun _ e => Option.some.inj e ▸ h⟩
  exact Classical.skolem.mp one

variable {B} {D : Tables notationLanguage R}

/-- The inclusion reindexes raw premise calls by their entire visit.
In particular it cannot replace a row by a different reading of the
same authored declaration. -/
theorem Included.extension (h : B.Included D) (env : RelationEnv) :
    ∃ f : Extension (B.stage env) (D.stage env),
      ∀ i v, B.rewrites[i]? = some v → D.rewrites[f.index i]? = some v := by
  obtain ⟨f,keep⟩ := indices h.2
  refine ⟨⟨List.Subset.refl _,List.map_subset _ h.1,f,?_,fun _ _ => List.Subset.refl _,id⟩,keep⟩
  intro i r found
  simp only [stage,language,List.getElem?_map] at found ⊢
  obtain ⟨v,seen,rfl⟩ := Option.map_eq_some_iff.mp found
  rw [keep i _ seen]
  rfl

theorem Included.conversion (h : B.Included D) (env : RelationEnv) :
    EquationClosure.Below (equivalentSetoid env B.language) (equivalentSetoid env D.language) := by
  obtain ⟨f,_⟩ := h.extension env
  exact f.conversion

def join (B D : Tables notationLanguage R) : Tables notationLanguage R :=
  ⟨B.equations ++ D.equations,B.rewrites ++ D.rewrites⟩

theorem left (B D : Tables notationLanguage R) : B.Included (B.join D) :=
  ⟨fun _ h => List.mem_append_left _ h,fun _ h => List.mem_append_left _ h⟩

theorem right (B D : Tables notationLanguage R) : D.Included (B.join D) :=
  ⟨fun _ h => List.mem_append_right _ h,fun _ h => List.mem_append_right _ h⟩

variable (B) (env : RelationEnv) (depth : Nat) (s : Pattern)

def readings (n : Nat) : List (Visit notationLanguage R × Orientation × Pattern) :=
  B.equations.flatMap fun v =>
    [Orientation.forward,.reverse].flatMap fun side =>
      (ConditionalSearch.outputs (RelationReads.image env B.language) [s]
        (ConditionalSearch.representatives [s] env B.language) n depth s (v.compiled.atSide side)).map
          (fun t => (v,side,t))

def Uses (answer : Visit notationLanguage R × Orientation × Pattern) : Prop :=
  answer.1 ∈ B.equations ∧ EquationClosure.Instance .schematic env B.language
    (equivalentSetoid env B.language) answer.1.law answer.2.1 depth s answer.2.2

theorem readings_exact : Enumerates (B.readings env depth s) (B.Uses env depth s) := by
  have each (v : Visit notationLanguage R) (side : Orientation) :=
    ConditionalSearch.outputs_exact (ConditionalSearch.representatives_exact [s] env B.language)
      (RelationReads.image env B.language) [s] depth s (v.compiled.atSide side)
  constructor
  · intro n result present
    obtain ⟨v,member,arms⟩ := List.mem_flatMap.mp present
    obtain ⟨side,_,targets⟩ := List.mem_flatMap.mp arms
    obtain ⟨t,hit,rfl⟩ := List.mem_map.mp targets
    refine ⟨member,?_⟩
    have fired := (each v side).sound n t hit
    rw [v.atSide] at fired
    exact (ConditionalExecution.fires_iff _ env B.language .schematic _ _ _ _ _).mp fired
  · rintro ⟨v,side,t⟩ ⟨member,hit⟩
    have fired := (ConditionalExecution.fires_iff (equivalentSetoid env B.language) env B.language
      .schematic v.law side depth s t).mpr hit
    rw [← v.atSide] at fired
    obtain ⟨n,later⟩ := (each v side).complete t fired
    refine ⟨n,fun m le => List.mem_flatMap.mpr ⟨v,member,List.mem_flatMap.mpr
      ⟨side,by cases side <;> simp,List.mem_map.mpr ⟨t,later m le,rfl⟩⟩⟩⟩

end Tables

variable (notationLanguage R)

def level (n : Nat) : Tables notationLanguage R :=
  ⟨table notationLanguage R n,ResolvedCollections.table notationLanguage R n⟩

theorem sufficient (B : Tables notationLanguage R) :
    ∃ k, ∀ n ≥ k, B.Included (level notationLanguage R n) := by
  obtain ⟨i,laws⟩ := all_visits notationLanguage R B.equations
  obtain ⟨j,rules⟩ := ResolvedCollections.all_visits notationLanguage R B.rewrites
  refine ⟨max i j,fun n le => ⟨laws n ((Nat.le_max_left _ _).trans le),?_⟩⟩
  intro v member
  exact List.mem_flatMap.mpr ⟨_,List.mem_finRange _,rules n ((Nat.le_max_right _ _).trans le) v member⟩

/-- Keeping the earlier finite tables available avoids any assumption
that two executions enumerate their answers in the same order. -/
def search {A : Type} (tryAt : Tables notationLanguage R → Nat → List A) (n : Nat) :=
  (List.range (n+1)).flatMap fun k => tryAt (level notationLanguage R k) n

theorem search_exact {A : Type} {tryAt : Tables notationLanguage R → Nat → List A}
    {P : Tables notationLanguage R → A → Prop} (local_ : ∀ B, Enumerates (tryAt B) (P B))
    (carry : ∀ {B D}, B.Included D → ∀ {a}, P B a → P D a) :
    Enumerates (search notationLanguage R tryAt) (fun a => ∃ B, P B a) := by
  constructor
  · intro n a seen
    obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp seen
    exact ⟨_,(local_ _).sound n a hit⟩
  · rintro a ⟨B,h⟩
    obtain ⟨k,all⟩ := sufficient notationLanguage R B
    obtain ⟨n,later⟩ := (local_ _).complete a (carry (all k le_rfl) h)
    exact ⟨max k n,fun m le => List.mem_flatMap.mpr ⟨k,List.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_max_left _ _).trans le)),later _ ((Nat.le_max_right _ _).trans le)⟩⟩

variable (env : RelationEnv) (depth : Nat) (s : Pattern)

/-- Every returned record identifies the visit, matcher and output.
An orientation can be read even when the other matcher is disabled. -/
def answers := search notationLanguage R (fun B => B.readings env depth s)

theorem answers_exact : Enumerates (answers notationLanguage R env depth s)
    (fun a => ∃ B : Tables notationLanguage R, B.Uses env depth s a) := by
  apply search_exact notationLanguage R (fun B => B.readings_exact env depth s)
  intro B D inside a used
  obtain ⟨f,_⟩ := inside.extension env
  exact ⟨inside.1 used.1,f.law f.conversion used.2⟩

theorem answers_iff (o : Offer notationLanguage R) (side : Orientation) (t : Pattern) :
    (∃ n v, (v,side,t) ∈ answers notationLanguage R env depth s n ∧ v.offer = o) ↔
      ∃ (B : Tables notationLanguage R) (v : Visit notationLanguage R), v ∈ B.equations ∧
        accept notationLanguage R o = some v ∧
        ∃ p, Nonempty (Firing B.language depth s t (v.compiled.atSide side) p) ∧
          p.available env B.language (equivalentSetoid env B.language) := by
  have exact_ := answers_exact notationLanguage R env depth s
  constructor
  · rintro ⟨n,v,hit,origin⟩
    obtain ⟨B,here,used⟩ := exact_.sound n (v,side,t) hit
    exact ⟨B,v,here,(accept_iff ..).mpr origin,(v.ports_iff ..).mp used⟩
  · rintro ⟨B,v,here,selected,used⟩
    obtain ⟨n,later⟩ := exact_.complete (v,side,t) ⟨B,here,(v.ports_iff ..).mpr used⟩
    exact ⟨n,v,later n le_rfl,(accept_iff ..).mp selected⟩

/-- Contextual conversion uses the same conditional closures, structural
equations and both directions of travel as each checked finite table. -/
def representatives :=
  search notationLanguage R (fun B n => ConditionalSearch.representatives [s] env B.language n s)

theorem representatives_exact : Enumerates (representatives notationLanguage R env s)
    (fun t => ∃ B : Tables notationLanguage R, (equivalentSetoid env B.language).r s t) := by
  apply search_exact notationLanguage R (fun B => ConditionalSearch.representatives_exact [s] env B.language s)
  intro B D inside t eq
  exact inside.conversion env _ _ eq

theorem conversion_iff (t : Pattern) :
    (∃ n, t ∈ representatives notationLanguage R env s n) ↔
      ∃ B : Tables notationLanguage R,
        ConditionalExecution.conversion (ConditionalClosure.compile .schematic env B.language) s t := by
  have found := representatives_exact notationLanguage R env s
  constructor
  · rintro ⟨n,here⟩
    obtain ⟨B,valid⟩ := found.sound n _ here
    exact ⟨B,(ConditionalExecution.conversion_iff env B.language _ s t).mpr valid⟩
  · rintro ⟨B,valid⟩
    obtain ⟨n,later⟩ := found.complete t ⟨B,(ConditionalExecution.conversion_iff _ _ _ _ _).mp valid⟩
    exact ⟨n,later n le_rfl⟩

/-! ## Conditional equality across all choices -/

open EquationClosure (Below Theory generate)

/-- The union is directed by placing the two lists side by side.
In particular, two different readings at the same ordinal can both
be used in the proof of a single equality. -/
@[instance_reducible] def equality : Theory where
  r x y := ∃ B : Tables notationLanguage R, (equivalentSetoid env B.language).r x y
  iseqv := by
    constructor
    · exact fun x => ⟨⟨[],[]⟩,(equivalentSetoid _ _).iseqv.refl x⟩
    · rintro a b ⟨B,h⟩
      exact ⟨B,(equivalentSetoid env B.language).iseqv.symm h⟩
    · rintro a b c ⟨B,h⟩ ⟨D,k⟩
      exact ⟨B.join D,(equivalentSetoid env (B.join D).language).iseqv.trans
        ((B.left D).conversion env _ _ h) ((B.right D).conversion env _ _ k)⟩

private theorem support (B : Tables notationLanguage R) (pairs : List (Pattern × Pattern))
    (seen : ∀ p ∈ pairs, (equality notationLanguage R env).r p.1 p.2) :
    ∃ D : Tables notationLanguage R, B.Included D ∧
      ∀ p ∈ pairs, (equivalentSetoid env D.language).r p.1 p.2 := by
  induction pairs with
  | nil => exact ⟨B,⟨List.Subset.refl _,List.Subset.refl _⟩,by simp⟩
  | cons p rest ih =>
    obtain ⟨C,here⟩ := seen p List.mem_cons_self
    obtain ⟨D,kept,more⟩ := ih (fun q h => seen q (List.mem_cons_of_mem _ h))
    have old := D.left C
    refine ⟨D.join C,⟨fun _ h => old.1 (kept.1 h),fun _ h => old.2 (kept.2 h)⟩,?_⟩
    intro q h
    rcases List.mem_cons.mp h with rfl | m
    · exact (D.right C).conversion env _ _ here
    · exact old.conversion env _ _ (more _ m)

/-- The judgments read by a single orientation may have been proved
with other local choices. They all fit in one finite extension. -/
theorem instance_iff (v : Visit notationLanguage R) (side : Orientation) (t : Pattern) :
    (∃ n, (v,side,t) ∈ answers notationLanguage R env depth s n) ↔
      ∃ B : Tables notationLanguage R, v ∈ B.equations ∧
        EquationClosure.Instance .schematic env B.language (equality notationLanguage R env)
          v.law side depth s t := by
  have found := answers_exact notationLanguage R env depth s
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨B,inside,used⟩ := found.sound n _ h
    exact ⟨B,inside,(EquationClosure.instance_reads .schematic env B.language used).weaken
      (fun _ _ proof => ⟨B,proof⟩)⟩
  · rintro ⟨B,inside,used⟩
    obtain ⟨pairs,seen,again⟩ := EquationClosure.instance_reads .schematic env B.language used
    obtain ⟨D,kept,available⟩ := support notationLanguage R env B pairs seen
    obtain ⟨f,_⟩ := kept.extension env
    obtain ⟨n,later⟩ := found.complete (v,side,t) ⟨D,kept.1 inside,
      f.law (fun _ _ h => h) (again _ available)⟩
    exact ⟨n,later n le_rfl⟩

/-- Closure permits a condition to use any established conversion,
including one which first became available in a different table. -/
theorem closed (B : Tables notationLanguage R) :
    Below (generate .schematic env B.language (equality notationLanguage R env))
      (equality notationLanguage R env) := by
  intro x y h
  obtain ⟨pairs,seen,again⟩ := EquationClosure.generated_reads .schematic env B.language h
  obtain ⟨D,kept,available⟩ := support notationLanguage R env B pairs seen
  obtain ⟨f,_⟩ := kept.extension env
  refine ⟨D,?_⟩
  rw [← equivalent_fixed]
  refine Relation.EqvGen.mono ?_ _ _ (again (equivalentSetoid env D.language) available)
  intro x y edge
  cases edge with
  | apply c arg =>
    rcases arg with h | ⟨law,declared,side,d,used⟩
    · exact .apply c (.inl (f.structural h))
    · exact .apply c (.inr ⟨law,f.laws declared,side,d,f.law (fun _ _ e => e) used⟩)

theorem fixed_iff (t : Pattern) :
    (equality notationLanguage R env).r s t ↔ ∃ B : Tables notationLanguage R,
      (generate .schematic env B.language (equality notationLanguage R env)).r s t := by
  constructor
  · rintro ⟨B,h⟩
    have below : Below (equivalentSetoid env B.language) (equality notationLanguage R env) :=
      fun _ _ e => ⟨B,e⟩
    refine ⟨B,EquationClosure.mono .schematic env B.language below s t ?_⟩
    rwa [equivalent_fixed]
  · rintro ⟨B,h⟩
    exact closed notationLanguage R env B _ _ h

/-- A single successful matcher suffices for travel in both directions
under every context, even when the reverse matcher is disabled. -/
theorem reciprocal {v : Visit notationLanguage R} {side t n}
    (used : (v,side,t) ∈ answers notationLanguage R env depth s n)
    (c : DerivedContexts.OneHoleContext) :
    ∃ k, ∀ m ≥ k, c.fill t ∈ representatives notationLanguage R env (c.fill s) m ∧
      c.fill s ∈ representatives notationLanguage R env (c.fill t) m := by
  obtain ⟨B,member,ok⟩ := (instance_iff notationLanguage R env depth s v side t).mp ⟨n,used⟩
  have seen : (equality notationLanguage R env).r (c.fill s) (c.fill t) :=
    closed notationLanguage R env B _ _ (.rel _ _ (.apply c
      (.inr ⟨v.law,List.mem_map_of_mem member,side,depth,ok⟩)))
  obtain ⟨i,go⟩ := (representatives_exact notationLanguage R env _).complete _ seen
  obtain ⟨j,back⟩ := (representatives_exact notationLanguage R env _).complete _
    ((equality notationLanguage R env).iseqv.symm seen)
  exact ⟨max i j,fun m le =>
    ⟨go m ((Nat.le_max_left _ _).trans le),back m ((Nat.le_max_right _ _).trans le)⟩⟩

/-- The search computes exactly the least equivalence closed under
the existing conditional generator for every finite choice of sites. -/
theorem least_iff (t : Pattern) :
    (∃ n, t ∈ representatives notationLanguage R env s n) ↔
      ∀ T : Theory, (∀ B : Tables notationLanguage R, Below (generate .schematic env B.language T) T) →
        T.r s t := by
  have found := representatives_exact notationLanguage R env s
  constructor
  · rintro ⟨n,here⟩ T stable
    obtain ⟨B,valid⟩ := found.sound n _ here
    exact equivalent_least env B.language (stable B) s t valid
  · intro valid
    obtain ⟨n,later⟩ := found.complete t (valid _ (closed notationLanguage R env))
    exact ⟨n,later n le_rfl⟩

#print axioms Tables.law_at
#print axioms answers_iff
#print axioms representatives_exact
#print axioms conversion_iff
#print axioms instance_iff
#print axioms fixed_iff
#print axioms reciprocal
#print axioms least_iff

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations
