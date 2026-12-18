module

public import Mettapedia.GSLT.Compilation.Correctness.OccurrenceTransport
public import Mettapedia.GSLT.Compilation.Correctness.FamilyVisits

/-!
# Transporting a selected source reading

The text and all imports enter through the ordinary family reader.
A proof tree records the answers, scopes and choices for a particular
parse. Each receiving reading has its own ordinal and local context.
The destination is ordinary search and replay of the receiving family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family

open Mettapedia.OSLF.MeTTaIL Syntax Engine Match
open ReferenceStep (Witness)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open ContextualReduction (Judgment)
open ModuleGrammar (Files Reader Entry)
open ModuleGrammar.Notation (readFormat)
open TypedFirings (compile typing)
open TypedConversion (Step index Aligned)
open ResolvedCollections (Visit)

variable {A B : Family} {env dst : RelationEnv} {j : Judgment} {s t : Pattern}
  {w : Witness} {xs : List A.Use}

/-- The extra receipt data are precisely choices the source execution
can make. Forgetting them recovers the submitted proof at the exact
list of selected formations. -/
theorem detailed_iff :
    A.Issued env j s w t xs ↔
    ∃ tr : TypedConversion.Tree A.Use, Step (TypedConversion.source env A.sites) .instantiated
      (typing A.signature j.free) ⊥ j.ambient j.input j.output s t tr ∧
      tr.witness (index (compile env A.sites)) = w ∧ tr.visits = xs := by
  rw [A.firing_iff, ← TypedConversion.operations_exact]
  constructor
  · intro step
    exact TypedConversion.expandStep step
  · rintro ⟨tr,h,rfl,rfl⟩
    exact TypedConversion.eraseStep (P := compile env A.sites) tr h

variable (spec : String) (input : Files String) (policy : ApplicationPolicy)
  (relations : Entry → List LogicRelationDecl) (parse : Reader.Parse)

theorem detailed_from_source (env : RelationEnv) (A : Family) (j : Judgment)
    (s : Pattern) (w : Witness) (t : Pattern) (xs : List A.Use) :
    (∃ h batch, familiesAt spec input policy relations h = some batch ∧ (parse,A) ∈ batch ∧
      ∃ n, (w,t,xs.map Visit.offer) ∈ A.search env j s n) ↔
    (∃ fmt, readFormat spec = some fmt ∧ fmt.parser.entry input policy parse = some A.source) ∧
      A.reading.relations = relations A.source ∧
      ∃ tr : TypedConversion.Tree A.Use, Step (TypedConversion.source env A.sites) .instantiated
        (typing A.signature j.free) ⊥ j.ambient j.input j.output s t tr ∧
        tr.witness (index (compile env A.sites)) = w ∧ tr.visits = xs := by
  rw [typed_from_source, ← detailed_iff, A.issued_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact exists_congr fun _ => A.decoded

/-- Only service calls made along this tree need answers in the receiving
language. The rule indices in the proof come from the selected visits. -/
theorem transport_from_source {I : Type} {tr : TypedConversion.Tree I} {p : I → A.Use} {q : I → B.Use}
    (parsed : ∃ fmt, readFormat spec = some fmt ∧ fmt.parser.entry input policy parse = some B.source)
    (declared : B.reading.relations = relations B.source)
    (terms : A.signature.terms ⊆ B.signature.terms)
    (plan : Aligned A.sites B.sites p q tr)
    (used : Step (TypedConversion.source env A.sites) .instantiated
      (typing A.signature j.free) ⊥ j.ambient j.input j.output s t (tr.relabel p))
    (available : tr.ports.available dst B.signature ⊥) :
    let proof := (tr.relabel q).witness (index (compile dst B.sites))
    let offers := (tr.visits.map q).map Visit.offer
    ∃ h batch, familiesAt spec input policy relations h = some batch ∧ (parse,B) ∈ batch ∧
      ∃ k, ∀ n ≥ k, (proof,t,offers) ∈ B.search dst j s n ∧
        (B.replay dst j s proof t offers).run n = true := by
  have move : ∀ {Γ x a}, typing A.signature j.free Γ x a → typing B.signature j.free Γ x a :=
    fun ok => HasType.of_terms_subset terms ok
  have step := TypedConversion.occurrence_firing move plan used available
  have publish := (B.firing_iff ..).mpr step
  have full := (B.issued_iff ..).mp publish
  obtain ⟨witness,recorded⟩ := full
  obtain ⟨h,batch,listed,found,_⟩ := (typed_from_source dst spec input policy relations parse B j s _ t
    ((tr.visits.map q).map Visit.offer)).mpr
      ⟨parsed,declared,witness,congrArg (List.map Visit.offer) recorded⟩
  exact ⟨h,batch,listed,found,(B.cofinal ..).mp ⟨witness,recorded⟩⟩

/- Final substitutions in preorder, computed directly from the
submitted witness. This also records the exits below each binder. -/
mutual
def assignments : Witness → List Bindings
  | .rule _ bs ws => ModuleReplay.finish bs ws :: assignmentsList ws
  | .premiseStep d .. => assignments d
  | .base _ => []
  | .forAll ws => assignmentsList ws
termination_by structural w => w

def assignmentsList : List Witness → List Bindings
  | [] => []
  | w :: ws => assignments w ++ assignmentsList ws
termination_by structural ws => ws
end

section
variable {I : Type} (number : I → Nat)

mutual
theorem projected (tr : TypedConversion.Tree I) :
    assignments (tr.witness number) = tr.exits.map Prod.snd := by
  cases tr with
  | fresh | query => rfl
  | rule _ _ ws =>
    rw [TypedConversion.Tree.witness,assignments,TypedConversion.Tree.exits,
      List.map_cons,TypedConversion.Tree.finish_eq number,projectedList]
  | call _ child _ _ => exact projected child
  | each ws => exact projectedList ws
termination_by structural tr

theorem projectedList (ws : List (TypedConversion.Tree I)) :
    assignmentsList (TypedConversion.Tree.witnesses number ws) =
      (TypedConversion.Tree.exitsList ws).map Prod.snd := by
  cases ws with
  | nil => rfl
  | cons w tail =>
    rw [TypedConversion.Tree.witnesses,assignmentsList,TypedConversion.Tree.exitsList,
      List.map_append,projected,projectedList]
termination_by structural ws
end

theorem exits (tr : TypedConversion.Tree I) :
    tr.visits.zip (assignments (tr.witness number)) = tr.exits := by
  rw [projected,← tr.exit_order]
  generalize tr.exits = pairs
  induction pairs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,List.zip_cons_cons,ih]

end

/-- Starting with the actual result of the first reader and search,
issue the transported proof in the second reader. The local checks
use the submitted witness, with no quantification over hypothetical
bindings. A map of sites need not induce a map of rule ordinals. -/
theorem between_files
    {format₁ : String} {files₁ : Files String} {selection₁ : ApplicationPolicy}
    {ports₁ : Entry → List LogicRelationDecl} {parse₁ : Reader.Parse}
    (seen : ∃ h batch, familiesAt format₁ files₁ selection₁ ports₁ h = some batch ∧
      (parse₁,A) ∈ batch ∧ ∃ n, (w,t,xs.map Visit.offer) ∈ A.search env j s n)
    (parsed : ∃ fmt, readFormat spec = some fmt ∧ fmt.parser.entry input policy parse = some B.source)
    (declared : B.reading.relations = relations B.source)
    (terms : A.signature.terms ⊆ B.signature.terms)
    (services : ∀ name args, (compile env A.sites).query name args ⊆
      (compile dst B.sites).query name args)
    (send : A.Use → B.Use)
    (align : ∀ u ∈ xs.zip (assignments w), TypedConversion.Corresponds
      (compile .empty A.sites) (compile .empty B.sites) u.1 (send u.1) u.2) :
    ∃ tr : TypedConversion.Tree A.Use,
      tr.witness (index (compile env A.sites)) = w ∧ tr.visits = xs ∧
      let image := (tr.relabel send).witness (index (compile dst B.sites))
      let offers := (xs.map send).map Visit.offer
      ∃ h batch, familiesAt spec input policy relations h = some batch ∧ (parse,B) ∈ batch ∧
        ∃ k, ∀ n ≥ k, (image,t,offers) ∈ B.search dst j s n ∧
          (B.replay dst j s image t offers).run n = true := by
  obtain ⟨_,_,tr,ok,rfl,rfl⟩ := (detailed_from_source format₁ files₁ selection₁ ports₁
    parse₁ env A j s w t xs).mp seen
  erw [exits (I := A.Use) (index (compile env A.sites)) tr] at align
  have read := (TypedConversion.supportStep (S := A.sites) (env := env) tr ok).1
  have retained : tr.ports.available dst B.signature ⊥ :=
    ⟨fun u mem => services u.relation u.request (read.1 u mem),read.2⟩
  have plan : Aligned A.sites B.sites id send tr := align
  refine ⟨tr,rfl,rfl,?_⟩
  erw [← tr.relabel_id] at ok
  exact transport_from_source spec input policy relations parse (j := j) (env := env)
    parsed declared terms plan ok retained

#print axioms between_files
#print axioms detailed_from_source
#print axioms transport_from_source

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family
