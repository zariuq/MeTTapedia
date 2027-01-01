module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagLabels
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Narrow

/-!
# Exposing a selected reaction below a limited number of names

Narrow the names unused by the selected parts onto the remainder.
The products cannot acquire a use of any of those names. The very
same remainder can therefore be put back after the reaction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open CanonicalBags (FreeIn)
open ReferenceStep (Witness StepValid)
open ScopedBags.Frames (bag)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
  (DerivedInstance derivedInstance_equivalent EquationEquiv)
open ContextualStep (engineBasePremises)

variable {language : LanguageDef.Source} {b : Block} {env : RelationEnv}
    {s t : Pattern} {count limit : ℕ} {ps extra : List Pattern} {hidden : List ℕ}

/-- Hide all the indices outside a supporting list. This works even if
the supplied list mentions other indices or repeats one of them. -/
theorem Fits.hide (h : Fits limit ps) (count : ℕ) :
    ∃ hidden : List ℕ, hidden.Nodup ∧ (∀ i ∈ hidden, i < count) ∧
      (∀ p ∈ ps, ∀ i ∈ hidden, ¬ FreeIn i p) ∧ (outsideOf count hidden).length ≤ limit := by
  obtain ⟨keys,le,used⟩ := h
  refine ⟨outsideOf count keys,List.nodup_range.filter _,fun _ m => (mem_outsideOf.mp m).1,
    fun p m i h free => (mem_outsideOf.mp h).2 (used p m i free),?_⟩
  apply Nat.le_trans _ le
  apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
  intro i h
  obtain ⟨low,absent⟩ := mem_outsideOf.mp h
  exact by_contra fun missing => absent (mem_outsideOf.mpr ⟨low,missing⟩)

abbrev Components (language : LanguageDef.Source) (b : Block) (n : ℕ) :=
  Members language b (names b) (locals b n [])

abbrev Static (language : LanguageDef.Source) :=
  EquationEquiv (engineBasePremises RelationEnv.empty) language

theorem Components.swap (members : Components language b count (ps ++ extra)) :
    Components language b count (extra ++ ps) :=
  fun _ m => members _ (List.perm_append_comm.subset m)

variable [laws : BlockLanguage language b]
include laws

theorem Components.pack (members : Components language b count (ps ++ extra)) :
    Static language (Prenex.restricts b count (bag (ps ++ extra)))
      (Prenex.toPattern b ⟨count,extra ++ ps⟩) := by
  apply restricts_equation
  exact .trans _ _ _ (derivedInstance_equivalent
    (DerivedInstance.bagPerm_of_sorted ⟨_,_,bag_typed members⟩ List.perm_append_comm))
      (bag_body_equivalent members.swap).toEquationEquiv

theorem Components.narrow (members : Components language b count (ps ++ extra))
    (distinct : hidden.Nodup) (within : ∀ i ∈ hidden, i < count)
    (fresh : ∀ p ∈ ps, ∀ i ∈ hidden, ¬ FreeIn i p) :
    let visible := outsideOf count hidden
    let body := ps.map (rename (Prenex.groupIndex count visible)) ++
      [copyOf b count ⟨hidden,extra⟩]
    HasType language (names b) [] (Prenex.restricts b visible.length (bag body)) (.base b.proc) ∧
    Static language (Prenex.restricts b count (bag (ps ++ extra)))
      (Prenex.restricts b visible.length (bag body)) := by
  let visible := outsideOf count hidden
  let changed := ps.map (rename (Prenex.groupIndex count visible))
  let remainder := copyOf b count ⟨hidden,extra⟩
  obtain ⟨well,narrow⟩ := narrow_equivalent (bound := []) distinct within members.swap fresh
  have grouped : Components language b visible.length ([remainder] ++ changed) := well
  have typed := grouped.swap
  exact ⟨restricts_typed visible.length (bag_typed typed),
    .trans _ _ _ members.pack (.trans _ _ _ narrow.toEquationEquiv (.symm _ _ typed.pack))⟩

theorem state_equivalent (ok : domain language b s = true)
    (typed : HasType language (names b) [] t (.base b.proc)) (same : Static language s t) :
    IsState t ∧ ObjectEquivalent env language (reading b) s t := by
  obtain ⟨formed,obj⟩ := admitted.mp ok
  have eq : ObjectEquivalent env language (reading b) s t := equivalent_of_sorted obj
    (sortedEquiv_of_equationEquiv (block := b) (context b) formed typed obj same)
  exact ⟨state ((typedDomain.equivalent_iff eq).mp ok),eq⟩

/-- A direct rule witness, possibly still in an ambient context, whose
restriction by at most the allowed number of names realizes both ends. -/
theorem Selected.narrow (r : Selected language b) (fit : Fits limit r.parts)
    (sIn : domain language b s = true) (tIn : domain language b t = true)
    (front : ReactsAt language b (names b) [] s t count r.parts r.result extra) :
    ∃ depth ≤ limit, ∃ p bs q,
      StepValid env language p (.rule r.index bs []) q ∧
      IsState (Prenex.restricts b depth p) ∧ IsState (Prenex.restricts b depth q) ∧
      ObjectEquivalent env language (reading b) s (Prenex.restricts b depth p) ∧
      ObjectEquivalent env language (reading b) (Prenex.restricts b depth q) t := by
  obtain ⟨hidden,distinct,inside,fresh,le⟩ := fit.hide count
  let visible := outsideOf count hidden
  let ρ := Prenex.groupIndex count visible
  let remainder := copyOf b count ⟨hidden,extra⟩
  let changed := r.change ρ
  have start : Components language b count (r.parts ++ extra) := front.members
  have after : Components language b count (r.result ++ extra) := by
    intro p mem
    rcases List.mem_append.mp mem with left | right
    · exact r.members (fun _ m => start _ (List.mem_append_left _ m)) _ left
    · exact start _ (List.mem_append_right _ right)
  have independent : ∀ p ∈ r.result, ∀ i ∈ hidden, ¬ FreeIn i p :=
    fun p m i h => r.checked (.omits i) (fun _ k => fresh _ k i h) p m
  obtain ⟨leftTyped,leftChain⟩ := start.narrow distinct inside fresh
  obtain ⟨rightTyped,rightChain⟩ := after.narrow distinct inside independent
  obtain ⟨leftGood,left⟩ := state_equivalent (env := env) sIn leftTyped (.trans _ _ _ front.source leftChain)
  obtain ⟨rightGood,right⟩ := state_equivalent (env := env) tIn rightTyped (.trans _ _ _ front.target rightChain)
  obtain ⟨bs,actual,perm,_,step⟩ := changed.fire (env := env) (others := [remainder]) (.refl _)
  obtain rfl := List.perm_singleton.mp perm
  refine ⟨visible.length,le,_,bs,_,step,leftGood,?_,left,?_⟩
  · rw [show changed.result = _ from r.result_change ρ]
    exact rightGood
  · rw [show changed.result = _ from r.result_change ρ]
    exact ObjectEquivalent.equivalence.symm right

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
