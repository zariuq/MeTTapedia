module

public import Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives
public import Mettapedia.GSLT.Core.OperationalColimitGraphs

/-!
# Paths and inferences at a shared receiving stage

A language map can supply both a translation of terms preserving
reachability and an interpretation of inference rules by derivations.
These observations can live on different signatures. The stages and
the routes witnessing a family of answers must be shared.

A proof in the image is positive evidence there. Only suitable maps
admit reflection back to the original stages.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram Represents)
open Control.ListedStageRoutes (StageArrow listed)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open IndexedOperational IndexedOperational.OperationalColimits

universe v

variable {C : Type v} [Category.{0} C]
    (terms : C ⥤ IndExecution.Language) (rules : C ⥤ IndCompilation.Stage)
    {n : Nat} (Y : IndDiagram C) (t : Fin n → Y.I)

abbrev paths := Y.F ⋙ terms ⋙ IndExecution.compile
abbrev judgments := mapDiagram rules Y

inductive Question (terms : C ⥤ IndExecution.Language) (rules : C ⥤ IndCompilation.Stage)
    (Y : IndDiagram C) (t : Fin n → Y.I) where
  | between (i j : Fin n) (x y : Pattern)
  | claim (i : Fin n) (x : IndCompilation.Address (judgments rules Y) (t i))

namespace Question

variable {terms rules Y t}

def Holds : Question terms rules Y t → Prop
  | .between i j x y =>
    Reduction (paths terms Y) (inject (paths terms Y) (t i) x) (inject (paths terms Y) (t j) y)
  | .claim i x => IndCompilation.Derivable (judgments rules Y) (t i) x

def Seen (q : Question terms rules Y t) (k : Y.I) (u : ∀ i, t i ⟶ k) : Prop :=
  match q with
  | .between i j x y =>
    ((paths terms Y).obj k).theory.Step
      (((paths terms Y).map (u i)).mapTerm x) (((paths terms Y).map (u j)).mapTerm y)
  | .claim i x => IndCompilation.Witness ((judgments rules Y).F.obj k)
      (((judgments rules Y).F.map (u i)).map x)

theorem later {q : Question terms rules Y t} {k l} (u : ∀ i, t i ⟶ k) (p : k ⟶ l)
    (h : q.Seen k u) : q.Seen l (fun i => u i ≫ p) := by
  cases q with
  | between i j x y =>
    simp only [Seen]
    erw [(paths terms Y).map_comp (u i) p,(paths terms Y).map_comp (u j) p]
    exact ((paths terms Y).map p).mapStep h
  | claim i x =>
    simp only [Seen]
    erw [(judgments rules Y).F.map_comp (u i) p]
    let stage := (judgments rules Y).F
    let proof := ((IndCompilation.witness_iff _ _).mp h)
    have valid := (IndCompilation.holds_iff_calls _ _ _).mpr proof
    have result := (IndCompilation.compile.map (stage.map p)).holds valid
    exact (IndCompilation.witness_iff _ _).mpr
      ((IndCompilation.holds_iff_calls _ _ _).mp result)

theorem iff_local (q : Question terms rules Y t) : q.Holds ↔ ∃ k u, q.Seen k u := by
  cases q with
  | between i j x y =>
    constructor
    · intro h
      let place : Bool ⊕ Fin n → Y.I :=
        Sum.elim (fun v => if v then t i else t j) t
      let value : ∀ v, ((paths terms Y).obj (place v)).theory.Term :=
        Sum.elim (fun v => if v then x else y) (fun _ => .fvar "")
      let first : Unit → Bool ⊕ Fin n := fun _ => .inl true
      let last : Unit → Bool ⊕ Fin n := fun _ => .inl false
      obtain ⟨k,leg,ok⟩ := (simultaneous (paths terms Y) place value first last
        (fun _ => .contraction)).mp (fun _ => h)
      exact ⟨k,fun i => leg _ ⟨Sum.inr i,rfl⟩,ok ()⟩
    · rintro ⟨k,u,ok⟩
      simp only [Holds]
      erw [inject_along (paths terms Y) (u i), inject_along (paths terms Y) (u j)]
      exact (inclusion (paths terms Y) k).mapStep ok
  | claim i x =>
    apply (IndCompilation.derivable_iff_witness (judgments rules Y) (t i) x).trans
    constructor
    · rintro ⟨j,p,h⟩
      obtain ⟨k,u,w,same⟩ := extend_leg t (i := i) p
      refine ⟨k,u,?_⟩
      simp only [Seen]
      erw [← same,(judgments rules Y).F.map_comp p w]
      have valid := (IndCompilation.holds_iff_calls _ _ _).mpr
        ((IndCompilation.witness_iff _ _).mp h)
      have result := (IndCompilation.compile.map ((judgments rules Y).F.map w)).holds valid
      exact (IndCompilation.witness_iff _ _).mpr
        ((IndCompilation.holds_iff_calls _ _ _).mp result)
    · rintro ⟨k,u,h⟩
      exact ⟨k,u i,h⟩


variable {m : Nat} {X : IndDiagram C} {s : Fin m → X.I}
  (target : Fin m → Fin n) (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (target i)))

/-- The receiving sequent uses its interpreted request and value,
while a path uses the operator interpretation on both endpoints. -/
def image : Question terms rules X s → Question terms rules Y t
  | .between i j x y =>
    .between (target i) (target j) ((terms.map (a i)).mapTerm x) ((terms.map (a j)).mapTerm y)
  | .claim i x => .claim (target i) ((rules.map (a i)).map x)

theorem carry {f : X.value ⟶ Y.value} (rep : ∀ i, Represents f (s i) (t (target i)) (a i))
    {q : Question terms rules X s} (h : q.Holds) : (q.image target a).Holds := by
  cases q with
  | between i j x y =>
    have step := (transport (terms ⋙ IndExecution.compile) f).mapStep h
    erw [transport_inject (terms ⋙ IndExecution.compile) (rep i) x,
      transport_inject (terms ⋙ IndExecution.compile) (rep j) y] at step
    exact step
  | claim i x =>
    have ans := (IndCompilation.answer_iff_derivable _ _ _).mpr h
    exact (IndCompilation.answer_iff_derivable _ _ _).mp
      (IndCompilation.map_answer ((rep i).map rules) ans)


/-- Distinguish changes of presentation from arbitrary extensions.
Only here does the map give an equivalence of the observations. -/
theorem iso_iff {e : X.value ≅ Y.value}
    (rep : ∀ i, Represents e.hom (s i) (t (target i)) (a i))
    (q : Question terms rules X s) : q.Holds ↔ (q.image target a).Holds := by
  cases q with
  | between i j x y =>
    have exactness := step_iff_iso (terms ⋙ IndExecution.compile) e
      (inject (paths terms X) (s i) x) (inject (paths terms X) (s j) y)
    erw [transport_inject (terms ⋙ IndExecution.compile) (rep i) x,
      transport_inject (terms ⋙ IndExecution.compile) (rep j) y] at exactness
    exact exactness
  | claim i x =>
    apply (IndCompilation.answer_iff_derivable _ _ _).symm.trans
    exact (IndCompilation.iso_answer_iff (e := IndDiagram.mapHomIso rules e)
      ((rep i).map rules) x).symm.trans (IndCompilation.answer_iff_derivable _ _ _)

theorem reindex_iff {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ Y.I) [p.Final] (slots : Fin n → J) (q : Question terms rules (Y.reindex p) slots) :
    q.Holds ↔ (q.image (X := Y.reindex p) (s := slots) (Y := Y)
      (t := p.obj ∘ slots) id (fun _ => 𝟙 _)).Holds :=
  iso_iff (terms := terms) (rules := rules) (X := Y.reindex p) (s := slots) (Y := Y)
    (t := p.obj ∘ slots) (e := Y.reindexIso p) id (fun _ => 𝟙 _)
    (fun i => Y.reindex_rep p (slots i)) q

/-- Compose at the representative's object. The first map's chosen
common stage need not appear in the domain of the second finite test. -/
theorem image_comp {Z : IndDiagram C} {l : Nat} {r : Fin l → Z.I}
    (later : Fin n → Fin l) (b : ∀ i, Y.F.obj (t i) ⟶ Z.F.obj (r (later i)))
    (q : Question terms rules X s) :
    (q.image target a).image later b =
      q.image (later ∘ target) (fun i => a i ≫ b (target i)) := by
  cases q with
  | between i j x y =>
    simp only [image]
    erw [terms.map_comp,terms.map_comp]
    rfl
  | claim i x =>
    simp only [image]
    erw [rules.map_comp]
    rfl

variable [DecidableEq Y.I] (edges : List (Σ i j : Fin m, s i ⟶ s j))
  (links : List (Σ i j : Fin n, t i ⟶ t j)) (supplier : Listing X Y)
  {arrows : Nat → Option (StageArrow Y.I)}
  (generates : ∀ {i j : Y.I} (g : i ⟶ j), (listed arrows).multiplicativeClosure g)
  {f : X.value ⟶ Y.value} (rep : ∀ i, Represents f (s i) (t (target i)) (a i))
  (offered : ∀ i, ∃ q, ⟨t (target i),a i⟩ ∈ supplier (s i) q)
  {E : Type*} [Finite E] (questions : E → Question terms rules X s)

include generates rep offered in
/-- Each observation in a finite family holds at the image if and only
if one listed trial admits a simultaneous proof of the whole family.
The individual inference witnesses retain the target's ordered rule
traces, and one source reduction can be mapped to a path. -/
theorem together_iff :
    (∀ e, ((questions e).image target a).Holds) ↔
      ∃ rank k u, Trial s t edges links target a supplier arrows rank k u ∧
        ∀ e, ((questions e).image target a).Seen k u := by
  refine Iff.trans (forall_congr' fun e => iff_local ((questions e).image target a)) ?_
  exact family_iff s t edges links target a supplier generates rep offered
    (fun e => ((questions e).image target a).Seen) (fun _ => later)

include generates rep offered in
theorem transport_family (valid : ∀ e, (questions e).Holds) :
    ∃ rank k u, Trial s t edges links target a supplier arrows rank k u ∧
      ∀ e, ((questions e).image target a).Seen k u := by
  exact (together_iff target a edges links supplier generates rep offered questions).mp
    (fun e => carry target a rep (valid e))


end Question

end Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives
