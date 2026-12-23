module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.IdentityActions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PositionFrames
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SequenceTransport
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathArguments

/-!
# From finite checks of written maps to filtered compilation

Every arrow is checked on its declarations. A map that consumes no
steps can shorten a rule to the empty path. A map through positions
and projected services can use a stationary segment at an erased
position. When every rule has a strict image, the map acts on open
derivations with the translated assumptions in order.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments IndCompiler.Contextual
open Motion (Query)

variable {A B : Program} {a : ActionOf A B} {h : Hop} {k : Nat}

/-- Fact tables and membership providers do not designate a subterm
at which another step must be taken. Their rows are checked separately. -/
def independentSites (A : Program) :=
  A.source.sites.all (fun s => (position s).isNone) &&
    A.services.all fun s => match s.types with
      | .table .. | .members .. => true
      | _ => false

theorem independent_places (free : independentSites A) (key : Program.Key)
    (x y : Query A.root) : A.child key x ≠ some y := by
  obtain ⟨marks,providers⟩ := Bool.and_eq_true_iff.mp free
  intro child
  cases key with
  | inl =>
    obtain ⟨s,_,here,p,_,_,_⟩ := A.at_position child
    have inactive := List.all_eq_true.mp marks _ (List.mem_of_getElem? here)
    simp [p] at inactive
  | inr =>
    obtain ⟨s,here,used⟩ := Option.bind_eq_some_iff.mp child
    have allowed := List.all_eq_true.mp providers _ (List.mem_of_getElem? here)
    obtain ⟨n,Γ,hs,g⟩ := x
    cases t : s.types <;> try solve | simp [t] at allowed
    all_goals cases g <;> simp [Service.child,t] at used

theorem independent_permissions (read : action h A B = some a.val)
    (ok : strictPermissions a) (free : independentSites A) : Permissions a :=
  ⟨(strict_services read ok).toServices,
    fun k _ _ child _ => (independent_places free k _ _ child).elim⟩

/-- An authored rule can also be interpreted by a closed instance of
a receiving declaration in its formal context. The strict test retains
all observations, including the structural premises of open derivations. -/
def exactAt (a : ActionOf A B) (h : Hop) (k : Nat) : Bool :=
  (strictPermissions a || PositionFrame.checked a) && strictRoots a h k

theorem exact_rules (read : action h A B = some a.val) (ok : exactAt a h k) :
    Nonempty (ExactRules a h) := by
  obtain ⟨permissions,roots⟩ := Bool.and_eq_true_iff.mp ok
  apply strict_rules read roots
  rcases Bool.or_eq_true_iff.mp permissions with literal | reduced
  · exact (strict_services read literal).lift
  · exact PositionFrame.grant read reduced

/-- A map of the entire open system preserves one action. Two readings
of the very same presentation may have used distinct inference hints. -/
def openAt (a : ActionOf A B) (h : Hop) (k : Nat) : Bool :=
  Installation.identityAt a h || exactAt a h k

theorem maps_open (read : action h A B = some a.val) (yes : openAt a h k) :
    OpenInterpretation a := by
  rcases Bool.or_eq_true_iff.mp yes with same | exact
  · exact (Installation.agreement read same).maps
  · obtain ⟨laws⟩ := exact_rules read exact
    exact laws.toStrictRules.onOpen

theorem maps_step (read : action h A B = some a.val) (yes : openAt a h k) :
    PositiveImages a (.one B) :=
  (maps_open read yes).images _

/-- For an equation, the argument image may reduce to a field,
select an operand or forget the argument. Each member equation also
has to retain both selected occurrences. -/
def directFields (a : ActionOf A B) :=
  independentSites A && keepsLaws a && portContexts a &&
    CollectionPermissions.sends a && Column.distinct B.root &&
    ServiceMap.covered a && (Column.columns A.root).all (Column.direct a false)

theorem direct_services (read : action h A B = some a.val) (source : A.root.Formed)
    (yes : directFields a) : Interleaved.Independent a := by
  simp only [directFields,Bool.and_eq_true] at yes
  obtain ⟨⟨⟨⟨⟨⟨alone,laws⟩,ports⟩,carriers⟩,clear⟩,rows⟩,all⟩ := yes
  have display := display_action read ports
  refine ⟨independent_places alone,display.shows laws,?_,ServiceMap.rows read rows⟩
  intro x y i used proof
  obtain ⟨_,_,hit⟩ := (A.congruence_iff ..).mp used
  rcases equationContext_iff.mp ⟨i,hit⟩ with ⟨_,field⟩ | ⟨_,_,atMember,_⟩
  · exact Columns.of_congruent clear (fun c here =>
      Column.direct_congruent clear source (Column.visible_field here)
        (List.all_eq_true.mp all c here)) x.property y.property
      (Column.inside_column field) proof
  · obtain ⟨_,enabled⟩ := CollectionPermissions.member_grant (x := x) (y := y)
      display.fixed carriers atMember
    refine Program.closed_by_use enabled fun z mem => ?_
    cases List.mem_singleton.mp mem
    exact proof

def admits (a : ActionOf A B) (h : Hop) (k : Nat) : Bool :=
  (openAt a h k ||
    independentSites A && noPathInputs A && strictPermissions a && mixedRoots a h k ||
    sequenceChecks a && (sequenceRoots a h k || isolated A && Interleaved.checked a h k)) ||
  directFields a && pathInputs a && Interleaved.checked a h k

theorem admitted_images (read : action h A B = some a.val)
    (source : A.root.Formed) (formed : B.root.Formed)
    (yes : admits a h k) : PositiveImages a (.any B) := by
  rcases Bool.or_eq_true_iff.mp yes with initial | extra
  case inr =>
    obtain ⟨⟨checked,paths⟩,roots⟩ := (by simpa only [Bool.and_eq_true] using extra :
      (directFields a ∧ pathInputs a) ∧ Interleaved.checked a h k)
    exact Interleaved.ready_images read roots formed (direct_services read source checked) (path_inputs formed paths)
  simp only [Bool.and_eq_true,Bool.or_eq_true] at initial
  rcases initial with (strict | ⟨⟨⟨alone,independent⟩,checks⟩,roots⟩) | ⟨checks,roots⟩
  · exact (maps_open read strict).images _
  · exact mixed_images read formed roots (independent_inputs independent)
      (independent_permissions read checks alone)
  · have d := sequence_data read source checks
    rcases roots with path | ⟨quiet,free⟩
    · exact d.images formed read path
    · exact Interleaved.images read d formed quiet free

/-- Premises can become true for the first time at the receiver.
Only whole paths, equations and judgments are taken as external
hypotheses. A step needed inside a proof retains its declared grade. -/
theorem admitted_supports (read : action h A B = some a.val)
    (source : A.root.Formed) (formed : B.root.Formed) (sorts : B.Retypes)
    (yes : admits a h k) : Supports a := by
  rcases Bool.or_eq_true_iff.mp yes with initial | extra
  case inr =>
    obtain ⟨⟨checked,_⟩,roots⟩ := (by simpa only [Bool.and_eq_true] using extra :
      (directFields a ∧ pathInputs a) ∧ Interleaved.checked a h k)
    exact Interleaved.supports read roots formed sorts (direct_services read source checked)
  simp only [Bool.and_eq_true,Bool.or_eq_true] at initial
  rcases initial with (strict | ⟨⟨⟨alone,_⟩,checks⟩,roots⟩) | ⟨checks,roots⟩
  · exact (maps_open read strict).supports
  · have all : Interleaved.checked a h k := by
      obtain ⟨rows,written,every⟩ := written_rows roots
      unfold Interleaved.checked
      rw [written]
      exact List.all_eq_true.mpr fun i hi => by
        have result := List.all_eq_true.mp every i hi
        simp only [Bool.and_eq_true,Bool.or_eq_true] at result ⊢
        exact .inl (result.imp_right And.left)
    exact Interleaved.supports read all formed sorts
      (Interleaved.of_services (strict_services read checks).toServices (independent_places alone))
  · have data := sequence_data read source checks
    rcases roots with path | ⟨quiet,free⟩
    · exact data.supports formed read path
    · exact Interleaved.supports read free formed sorts (Interleaved.of_isolated data formed quiet)

#print axioms admitted_supports

/-- Automatic admission on every installation, including rules with
reply columns and fresh or quantified premises at any depth. -/
theorem admits_identity (a : ActionOf A A)
    (unit : a.val = OpenAction.identity A.root.judgments) (empty : h.actions = []) (k : Nat) :
    admits a h k ∧ openAt a h k := by
  have opened : openAt a h k := Bool.or_eq_true_iff.mpr (.inl (Installation.accepts a unit empty))
  exact ⟨by simp [admits,opened],opened⟩

#print axioms maps_step
#print axioms maps_open
#print axioms admits_identity
#print axioms admitted_images
#print axioms exact_rules

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

namespace Mettapedia.GSLT.FamilyInterpretation.TypedDiagram

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Receiving (Plan admits admitted_images)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan) {k : Nat}

/-- Check the rule actions on every actual arrow and retain the
declaration row that selected each receiving rule. -/
theorem exact_actions (yes : D.allLinks Receiving.exactAt k) : D.exactActions := by
  intro i j u
  obtain ⟨h,listed,tests⟩ := D.at_arrow yes u
  obtain ⟨h',known,_,parsed⟩ := D.atLink_source u
  cases Option.some.inj (known.symm.trans listed)
  exact ⟨h,listed,Receiving.exact_rules (Receiving.atRank_iff.mp parsed).1 tests⟩

#print axioms exact_actions

/-- Each generator separately decides whether identity or the
specified action on individual rules supplies the open map. -/
theorem open_actions (yes : D.allLinks Receiving.openAt k) : D.Strict := by
  intro i j u
  obtain ⟨h,listed,tests⟩ := D.at_arrow yes u
  obtain ⟨h',known,_,parsed⟩ := D.atLink_source u
  cases Option.some.inj (known.symm.trans listed)
  exact (Receiving.maps_open (Receiving.atRank_iff.mp parsed).1 tests).obligations

#print axioms open_actions

theorem checked (yes : D.allLinks admits k) : D.PathsAllowed := by
  intro i j u
  obtain ⟨h,listed,tests⟩ := D.at_arrow yes u
  obtain ⟨h',known,_,parsed⟩ := D.atLink_source u
  cases Option.some.inj (known.symm.trans listed)
  exact admitted_images (Receiving.atRank_iff.mp parsed).1
    (D.source.readings.input i.name).stage.formed (D.source.readings.input j.name).stage.formed tests

theorem carry_checked (yes : D.allLinks admits k) (squares : D.commutes)
    {i j : plan.square.shape.graph.Index} (u : i ⟶ j) (p : (D.stage i).Claim)
    (proof : Positive.Family.answers (D.stage i) p) :
    Positive.Family.answers (D.stage j) ((D.path u).claim p) :=
  (D.positiveFamily squares (D.checked yes)).carry plan.square.shape.graph.free u p proof

#print axioms checked
#print axioms carry_checked

end Mettapedia.GSLT.FamilyInterpretation.TypedDiagram
