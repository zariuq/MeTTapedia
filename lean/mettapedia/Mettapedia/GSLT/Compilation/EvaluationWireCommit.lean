module

public import Mettapedia.GSLT.Compilation.EvaluationWireDeclarations
import all Mettapedia.GSLT.Compilation.EvaluationWireDeclarations
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationLiveness

/-! # Revalidating and publishing a stored equation at an encoded object

The write permission refers to the compiled operand path and the actual
replacement. The declarations remain persistent. A separate theorem gives
the corresponding declared-rule admission on the source view of this store.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Engine (RelationEnv)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Control.AuthoredEvaluation (Machine)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open EvaluationMetagraphValues (tree term_tree tree_injective)
open EvaluationStoredEquation (Snapshot Receipt Use)
open Hosting.EvaluationContexts (licence)
open private alive data_projection from Mettapedia.GSLT.Compilation.EvaluationWireDeclarations
variable {O : Type} [DecidableEq O] {m : Machine}

def physicalWrite (r : Receipt O) : Write O := .put (r.subject,route r.path) (wire r.answer)

def translatePermission (can : Write O → Bool) : Write O → Bool
  | .put (o,p) t => (EvaluationMetagraphValues.term? t).any fun s => can (.put (o,route p) (wire s))
  | .insert o t => (EvaluationMetagraphValues.term? t).any fun s => can (.insert o (wire s))
  | .erase o => can (.erase o)

omit [DecidableEq O] in
private theorem writes (r : Receipt O) (can : Write O → Bool) :
    translatePermission can r.write = can (physicalWrite r) := by
  simp only [translatePermission,physicalWrite,Receipt.write,Receipt.destination,term_tree,Option.any_some]

def publishAt? (m : Machine) (snap : Snapshot O m.language) (w : World O) (o : O) (r : Receipt O)
    (can : Write O → Bool) : Option Tree := do
  guard (r ∈ issueAt m snap w o ∧ can (physicalWrite r) = true)
  let current ← w.sees o
  publish current r.path (wire r.answer)

/-- Revoking the named declaration suffices to decline this offer even
if the rest of the snapshot has changed or an equal declaration remains. -/
theorem removed_is_refused (m : Machine) (snap : Snapshot O m.language) (w : World O) (o : O) (r : Receipt O)
    (can : Write O → Bool) (gone : r.declaration ∉ w.roots.live) : publishAt? m snap w o r can = none := by
  have absent : r ∉ issueAt m snap w o := by
    intro seen
    unfold issueAt at seen
    split at seen
    · exact List.not_mem_nil seen
    · rename_i s _
      obtain ⟨_,_,_,_,_,_,live,_⟩ := EvaluationStoredEquation.issued_liveness m snap (sourceStore snap w) o s seen
      exact gone live
  simp [publishAt?,guard,absent]

omit [DecidableEq O] in
private theorem published_use {env : RelationEnv} {snap : Snapshot O m.language} {o s i r}
    (used : Use m env snap o s i r) : publish (wire s) r.path (wire r.answer) = some (wire r.result) := by
  have edit := used.geometry.2.2.2.2.2.2
  have computed := (replace_exact ..).mpr edit
  rw [EvaluationObjectPorts.tree_put] at computed
  obtain ⟨v,put,eq⟩ := Option.map_eq_some_iff.mp computed
  rw [publish_exact,put,tree_injective eq]
  rfl

theorem publish_iff (m : Machine) (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) (snap : Snapshot O m.language) (w : World O) (o : O) (s : Pattern) (r : Receipt O)
    (can : Write O → Bool) (out : Tree) (held : Holds snap w) (data : w.sees o = some (wire s))
    (apart : ∀ i, snap.occurrence i ≠ o) :
    publishAt? m snap w o r can = some out ↔
      (∃ i, Use m env snap o s i r) ∧ can (physicalWrite r) = true ∧ out = wire r.result := by
  have exact_ := issue_iff m ordinary fo env snap w o s r held data apart
  by_cases found : r ∈ issueAt m snap w o
  · obtain ⟨i,used⟩ := exact_.mp found
    have result := published_use used
    by_cases permission : can (physicalWrite r) = true <;>
      simp [publishAt?,guard,found,permission,data,result,exact_.mp found,eq_comm]
  · have absent := mt exact_.mpr found
    simp [publishAt?,guard,found,absent]

/-- Every checked result can be committed as a path copy. Even two equal
data roots and two equal declarations retain their separate identities. -/
theorem publish_world (m : Machine) (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) (snap : Snapshot O m.language) (w : World O) (o : O) (s : Pattern) (r : Receipt O)
    (can : Write O → Bool) {out : Tree} (held : Holds snap w) (data : w.sees o = some (wire s))
    (apart : ∀ i, snap.occurrence i ≠ o) (ready : publishAt? m snap w o r can = some out) :
    ∃ after, Changes w o (route r.path) (wire r.answer) after ∧ after.sees o = some out ∧
      (∀ q ≠ o, after.sees q = w.sees q) ∧ Holds snap after := by
  obtain ⟨⟨_,used⟩,_,rfl⟩ := (publish_iff m ordinary fo env snap w o s r can out held data apart).mp ready
  have e := published_use used
  unfold publish at e
  cases h : focus (wire s) r.path with
  | none => simp [h] at e
  | some x =>
    obtain ⟨after,change,_,views⟩ := realize_edit data ((replace_exact ..).mp (by simpa [h] using e))
    exact ⟨after,change,by simp [views],fun q diff => by simp [views,diff],fun j => by simpa [views,apart j] using held j⟩

/-- The selected take and persistent declaration read are supplied by the
explicit event. The unlabelled firing and preservation of the declaration
store follow on the direct representation, with translated write rights. -/
theorem rule_fires (m : Machine) (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) (snap : Snapshot O m.language) (w : World O) (o : O) (s : Pattern) (r : Receipt O)
    (can : Write O → Bool) {out : Tree} (held : Holds snap w) (data : w.sees o = some (wire s))
    (apart : ∀ i, snap.occurrence i ≠ o) (ready : publishAt? m snap w o r can = some out)
    (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k) :
    let st := sourceStore snap w
    let policy := licence m.spec.declaration
    Interchange.Ready ground policy k st r.prepared ∧
      Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts policy r.code) ground (Interchange.state () k st)
        (Interchange.state () (k ++ Interchange.contribution ground policy st r.prepared.event) (r.published st)) (translatePermission can) ∧
      snap.Held (r.published st) := by
  obtain ⟨used,allowed,_⟩ := (publish_iff m ordinary fo env snap w o s r can out held data apart).mp ready
  have observed := holds_projection snap w held fo
  have live := alive data
  have view := data_projection snap w data apart
  have actual := (EvaluationStoredEquation.commit_iff_use m ordinary fo env snap _ o s r (translatePermission can)
    (r.published _) observed live view apart).mpr ⟨used,(writes r can).trans allowed,rfl⟩
  exact EvaluationStoredEquation.commit_fires ordinary fo env observed live view apart actual k consistent

end Mettapedia.GSLT.Compilation.EvaluationWirePaths
