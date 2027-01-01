module

public import Mettapedia.GSLT.Compilation.EvaluationRootRuns
public import Mettapedia.GSLT.Compilation.EvaluationSelectedReading
import all Mettapedia.GSLT.Compilation.EvaluationAdministration
import all Mettapedia.GSLT.Compilation.EvaluationContraction
import all Mettapedia.GSLT.Compilation.EvaluationRootSteps
import all Mettapedia.GSLT.Compilation.EvaluationRootRuns

/-!
# Scoped reading of a checked root evaluator

Only rows that can match the current control matter. A selected layout
and the halt row use undeclared, binder-free left patterns. The checked
contractions have this property on both sides of the lowering. Canonical
metadata permits repeated variables in those patterns. The operands may
still be open terms. Ranked ground trees preserve the domain along runs.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Engine (RelationEnv)
open Control.AuthoredEvaluation (Machine)
open Administration
open private schema_correct from Mettapedia.GSLT.Compilation.EvaluationAdministration
open private flat_wrapped from Mettapedia.GSLT.Compilation.EvaluationContraction
open private possibleHead_of_reading from Mettapedia.GSLT.Compilation.EvaluationRootSteps
open private classify_path from Mettapedia.GSLT.Compilation.EvaluationRootRuns

private theorem accepted {r : RewriteRule} (raw : r.bindings = none) (empty : r.premises = [])
    (left : Match.isMatchCorrectAux r.left) : Selected.accepts true r := by
  have direct := leftByCapture_of_binderFree raw (Match.binderFree_of_isMatchCorrectAux _ left)
  simp [Selected.accepts,Selected.eligible,empty,Uniform.DirectLeftMatching.admits,raw,direct]

private theorem selected {l : LanguageDef.Source} {q : ControlShape} {expected : RewriteRule}
    (sel : (q.select? l).any fun r => operationalRow r == expected)
    (ok : Selected.accepts true expected) (env : RelationEnv) {xs : List Pattern} {k : Pattern}
    (clean : (q.input xs k).hasCanonicalBinderMetadata) : LocalReading env l (q.input xs k) := by
  obtain ⟨r,found,eq⟩ := (Option.any_eq_true ..).mp sel
  apply Selected.local_reading (canonical := true) (fun _ => clean)
  intro row here i bs hit
  have chosen : row ∈ l.rewrites.filter (fun r => q.admits r.left) :=
    List.mem_filter.mpr ⟨here,q.admits_of_reading row xs k (i := i) hit⟩
  rw [(q.sole found).1,List.mem_singleton] at chosen
  subst row
  change Selected.accepts true (operationalRow r)
  rwa [beq_iff_eq.mp eq]

private theorem contraction_selected {n : Layout} {guest target : LanguageDef.Source} {sort head : String}
    (table : contractionTable n guest target sort head) : Selected.check n guest sort head true := by
  apply List.all_eq_true.mpr
  rintro ⟨r,i⟩ member
  obtain ⟨slot,possible⟩ := List.mem_filter.mp member
  have flat := flat_at_head table (List.fst_mem_of_mem_zipIdx slot) possible
  have wrapped := flat_wrapped n flat i sort (n.wrapperName r)
  exact Bool.and_eq_true_iff.mpr ⟨accepted flat.ordinary flat.plain flat.left,
    accepted wrapped.ordinary wrapped.plain wrapped.left⟩

variable {m : Machine} {layout : Layout} {target : LanguageDef.Source} {sort : String}
variable (checked : check m layout target sort = true)
include checked

/-- Agreement at the particular control, with no global assumption about
unrelated rows of the emitted language. It retains the full witness. -/
theorem wire_reading (env : RelationEnv) {p : Phase} {head : String} {xs : List Pattern}
    (decl : (head,xs.length) ∈ alphabet m.language sort)
    (canonical : Pattern.hasCanonicalBinderMetadataList xs)
    (licensed : Licensed m p (.apply head xs)) :
    LocalReading env target (wire layout sort p (.apply head xs)) := by
  obtain ⟨_,heads,halt,finished⟩ := check_parts checked
  have one := heads _ decl
  have clean (phase : Phase) :
      (wire layout sort phase (.apply head xs)).hasCanonicalBinderMetadata := by
    cases phase <;> simp [wire,load,value,Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList,canonical]
  cases p with
  | eval =>
    let view : OperandView xs.length layout.forbidden := .whole (layout.eval sort) head
    have enter {name : String} {next : OperandView xs.length layout.forbidden}
        (ok : selectsLayout target name view next) :
        LocalReading env target (wire layout sort .eval (.apply head xs)) :=
      selected (q := view.shape) (expected := controlRule name [] view.schema next.schema)
        ok (accepted rfl rfl (schema_correct view)) env (xs := xs)
        (k := .apply (layout.halt sort) []) (clean .eval)
    change headCheck m layout target sort head xs.length = true at one
    unfold headCheck at one
    split at one
    · exact enter one
    · exact enter (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp one).1).1
  | reduce =>
    have active : head ∉ m.spec.values := of_decide_eq_false licensed
    simp only [headCheck,active,↓reduceIte,Bool.and_eq_true] at one
    exact Selected.target one.1.2 (contraction_selected one.1.2)
      env xs (.apply (layout.halt sort) []) (fun _ => clean .reduce)
  | returning =>
    exact selected (q := .second (layout.ret sort) (layout.halt sort))
      (expected := operationalRow (haltRule layout sort)) halt (accepted rfl rfl rfl)
      env (xs := []) (k := .apply head xs) (clean .returning)
  | done =>
    intro r here i j initial final ws hit
    have possible := possibleHead_of_reading (head := layout.done_ sort) (xs := [.apply head xs]) hit
    have absent := List.all_eq_true.mp finished r here
    simp [possible] at absent

omit checked in
theorem ground_canonical {a : Alphabet} {t : Pattern} (tree : Ground a t) :
    t.hasCanonicalBinderMetadata := by
  induction t using Pattern.inductionOn with
  | happly _ xs children =>
    exact (Pattern.hasCanonicalBinderMetadataList_eq_true_iff xs).mpr fun x h =>
      children x h (ground_children tree x h)
  | _ => simp [Ground,ranked] at tree

/-- Every state along a fixed-input prefix has the same next witnesses
in the scoped reference judgment, including at a terminal state. -/
theorem reached_reading (guestEnv targetEnv : RelationEnv) {start s : Pattern}
    (tree : Ground (alphabet m.language sort) start)
    (path : Relation.ReflTransGen (Fixed.Step targetEnv target) (load layout sort start) s) :
    LocalReading targetEnv target s := by
  obtain ⟨p,t,ground,_,licensed,rfl⟩ := classify_path checked guestEnv targetEnv tree path
  obtain ⟨head,xs,rfl,decl⟩ := ground_root ground
  exact wire_reading checked targetEnv decl (ground_canonical ground) licensed

/-- Reading a run in either direction keeps every physical state in place. -/
theorem run_reading (guestEnv targetEnv : RelationEnv) {start : Pattern}
    (tree : Ground (alphabet m.language sort) start) (run : Nat → Pattern)
    (init : run 0 = load layout sort start) :
    (∀ i, Fixed.Step targetEnv target (run i) (run (i+1))) ↔
      ∀ i, Step targetEnv target (run i) (run (i+1)) := by
  let reached := Relation.ReflTransGen (Fixed.Step targetEnv target) (load layout sort start)
  have read (i : Nat) (path : reached (run i)) :
      Fixed.Step targetEnv target (run i) (run (i+1)) ↔ Step targetEnv target (run i) (run (i+1)) :=
    exists_congr fun _ => (reached_reading checked guestEnv targetEnv tree path).iff
  have prefixPath (moves : ∀ i, Fixed.Step targetEnv target (run i) (run (i+1)) ∨
      Step targetEnv target (run i) (run (i+1))) (i : Nat) : reached (run i) := by
    induction i with
    | zero => rw [init]
    | succ i ih => exact ih.tail ((moves i).elim id (read i ih).mpr)
  exact ⟨fun h i => (read i (prefixPath (fun j => .inl (h j)) i)).mp (h i),
    fun h i => (read i (prefixPath (fun j => .inr (h j)) i)).mpr (h i)⟩

#print axioms wire_reading
#print axioms reached_reading
#print axioms run_reading

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution
