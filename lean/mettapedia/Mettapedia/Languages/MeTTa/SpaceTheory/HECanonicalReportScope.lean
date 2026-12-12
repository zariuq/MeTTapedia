module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryScanTransport
public import Mettapedia.Languages.MeTTa.HE.RawBindingSupportRenaming

/-!
# Extending the map of a published prefix

The report suffix may introduce genuinely new names. The names
in the existing public word and in the authored interface stay
fixed by the extension. Thus the ordinal book applies to the
concatenated trace, not to independent batches.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Spec.Eval.Entry (Value)
open MachineReports.UpToRenaming (Fixes)
open IndexedSpaceQuery (NameExtension)

theorem valueNames_eq_atomVariables (value : Value) : valueNames value = atomVariables value.erase := by
  induction value using Value.rec (motive_2 := fun children =>
    childNames children = atomListVariables (children.map Value.erase)) with
  | symbol name => simp [valueNames,Value.erase,atomVariables]
  | var name => simp [valueNames,Value.erase,atomVariables]
  | grounded payload => simp [valueNames,Value.erase,atomVariables]
  | expression _ _ children => simpa [valueNames,Value.erase,atomVariables] using children
  | nil => rfl
  | cons _ _ first tail => simp [childNames,List.map_cons,atomListVariables,first,tail]

private theorem value_rename_agrees (value : Value) (p q : Equiv.Perm String) (live : List String)
    (known : valueNames value ⊆ live) (agrees : ∀ name ∈ live, p name = q name) : value.rename p = value.rename q :=
  RawBindingReconciliation.term_rename_agrees value
    (fun _ member => known (by simpa only [valueNames_eq_atomVariables, RawBindingReconciliation.termSupport] using member))
    agrees

private theorem environment_rename_agrees (environment : Value.Environment) (p q : Equiv.Perm String) (live : List String)
    (known : environmentNames environment ⊆ live) (agrees : ∀ name ∈ live, p name = q name) :
    Value.renameEnvironment p environment = Value.renameEnvironment q environment := by
  induction environment with
  | nil => rfl
  | cons field remaining ih =>
    rcases field with ⟨key,value⟩
    have same := agrees key (known (show key ∈ key :: (valueNames value ++ environmentNames remaining) from List.mem_cons_self))
    have stored := value_rename_agrees value p q live
      (fun _ member => known (List.mem_cons_of_mem _ (List.mem_append_left _ member))) agrees
    have rest := ih (fun _ member => known (List.mem_cons_of_mem _ (List.mem_append_right _ member)))
    simp only [Value.renameEnvironment_cons,same,stored,rest]

theorem renameReport_agrees (report : Presented) (p q : Equiv.Perm String) (live : List String)
    (known : reportNames report ⊆ live) (agrees : ∀ name ∈ live, p name = q name) :
    renameReport p report = renameReport q report :=
  Prod.ext
    (value_rename_agrees report.1 p q live (fun _ member => known (List.mem_append_left _ member)) agrees)
    (environment_rename_agrees report.2 p q live (fun _ member => known (List.mem_append_right _ member)) agrees)

theorem trace_renaming_agrees (trace : Trace Presented) (p q : Equiv.Perm String) (live : List String)
    (known : traceNames trace ⊆ live) (agrees : ∀ name ∈ live, p name = q name) :
    trace.map (List.map (renameReport p)) = trace.map (List.map (renameReport q)) := by
  apply List.map_congr_left
  intro batch present
  apply List.map_congr_left
  intro report issued
  apply renameReport_agrees report p q live _ agrees
  intro name member
  exact known (List.mem_flatMap.mpr ⟨batch,present,List.mem_flatMap.mpr ⟨report,issued,member⟩⟩)

theorem canonicalize_append_after_extension (authored : List String)
    {p q : Equiv.Perm String} {live reached : List String} (extension : NameExtension p live q reached)
    (fixed : Fixes (↑authored.toFinset : Set String) p) (protectedAuthored : authored ⊆ live)
    {first second later otherLater : Trace Presented} (printed : traceNames first ⊆ live)
    (earlier : second = first.map (List.map (renameReport p)))
    (new : otherLater = later.map (List.map (renameReport q))) :
    canonicalize authored (second ++ otherLater) = canonicalize authored (first ++ later) := by
  have stillFixed : Fixes (↑authored.toFinset : Set String) q := by
    intro name member
    exact (extension.agrees name (protectedAuthored (List.mem_toFinset.mp member))).trans (fixed name member)
  rw [earlier,new,trace_renaming_agrees first p q live printed (fun name member => (extension.agrees name member).symm),
    ← List.map_append]
  exact canonicalize_rename authored q stillFixed (first ++ later)

namespace Examples

protected def before : Equiv.Perm String := Equiv.swap "old" "moved-old"
open Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports.Examples (before)
protected def after : Equiv.Perm String := (Equiv.swap "new" "moved-new").trans before
open Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports.Examples (after)
protected def published : Trace Presented := [[(.var "old",[("authored",.var "old")])]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports.Examples (published)
protected def following : Trace Presented := [[(.expression .held [.var "old",.var "new"],[])]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports.Examples (following)

protected def expected (previous next : Nat) : Trace Report :=
  [[⟨.var (.fresh 0),[(.authored "authored",.var (.fresh 0))]⟩],
    [⟨.expression .held [.var (.fresh previous),.var (.fresh next)],[]⟩]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports.Examples (expected)

theorem a_later_opening_keeps_the_earlier_name_and_authored_binding :
    canonicalize ["authored"] (published.map (List.map (renameReport before)) ++
      following.map (List.map (renameReport after))) = expected 0 1 := by
  have grew : NameExtension before ["authored","old"] after ["authored","old","new"] := by
    constructor
    · intro name member
      exact List.mem_append_left ["new"] member
    · intro name member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl <;> cbv
  have fixed : Fixes (↑(["authored"] : List String).toFinset : Set String) before := by
    intro name member
    have same : name = "authored" := by simpa using member
    subst name
    cbv
  have known : traceNames published ⊆ ["authored","old"] := by
    have names : traceNames published = ["old","authored","old"] := by cbv
    rw [names]
    intro name member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    tauto
  have coveredAuthored : (["authored"] : List String) ⊆ ["authored","old"] :=
    fun _ member => List.mem_append_left ["old"] member
  calc
    _ = canonicalize ["authored"] (published ++ following) :=
      canonicalize_append_after_extension ["authored"] grew fixed coveredAuthored known rfl rfl
    _ = expected 0 1 := by cbv

theorem changing_an_earlier_coordinate_splits_its_published_identity :
    canonicalize ["authored"] (published.map (List.map (renameReport before)) ++
      following.map (List.map (renameReport (Equiv.swap "old" "moved-new")))) ≠ expected 0 1 := by
  have changed : canonicalize ["authored"] (published.map (List.map (renameReport before)) ++
      following.map (List.map (renameReport (Equiv.swap "old" "moved-new")))) = expected 1 2 := by cbv
  rw [changed]
  intro merged
  cases merged

end Examples

#print axioms renameReport_agrees
#print axioms canonicalize_append_after_extension
#print axioms Examples.a_later_opening_keeps_the_earlier_name_and_authored_binding
#print axioms Examples.changing_an_earlier_coordinate_splits_its_published_identity

end Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports
