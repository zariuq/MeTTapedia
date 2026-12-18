module

public import Mettapedia.GSLT.Compilation.Correctness.RequestFormation
public import Mettapedia.GSLT.Compilation.Correctness.SharedEvidence

/-!
# Detecting an ill-typed request in an authored declaration

Each contextual reading of a rule may choose different collection
operations. Check all of them before reporting a conflict for the source
ordinal. The check is independent of the enumeration of sort assignments.
A diagnostic retains the offending premise and field path for every
resolved reading. The absence of a diagnostic is inconclusive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Engine
open DependentJudgments
open RequestFormation (requests Required diagnose)
open ModuleGrammar (Files Reader)

namespace SharedJudgments.Reading.ObjectProgram

variable {files : Files Atom} {r : Reading files} (p : r.ObjectProgram) (γ : r.Caller)

abbrev Position := Fin p.signature.rewrites.length

def readings (i : p.Position) : List RewriteRule :=
  let row := p.signature.rewrites.get i
  (CollectionViews.choices r.entry.literals (ResolvedCollections.body row)).filterMap
    fun cs => (ResolvedCollections.resolve r.entry.literals p.signature row cs).toOption.map
      ResolvedCollections.visible

theorem included (v : p.Visit) :
    ∃ row ∈ p.readings v.offer.position,
      RequestFormation.inputs row = RequestFormation.inputs v.result.source := by
  obtain ⟨raw,choice,fixed⟩ := v.inputs
  exact ⟨_,List.mem_filterMap.mpr ⟨_,v.reading.offered,by rw [choice]; rfl⟩,fixed⟩

/-- This condition concerns the formation of the fixed child inputs.
Whether those children can actually return is a separate question. -/
def RequestsAt (i : p.Position) :=
  ∃ v : p.Visit, v.offer.position = i ∧ Required r.language.entry γ.context
    (Inputs.schematic.start v.result.source) v.result.source.premises

abbrev Address := Nat × List Nat

def conflicts (i : p.Position) : Option (List Address) :=
  match p.readings i with
  | [] => none
  | rows => rows.mapM (diagnose r.language.entry γ.context)

private theorem diagnosed (rows : List RewriteRule) :
    (rows.mapM (diagnose r.language.entry γ.context)).isSome ↔
      ∀ row ∈ rows, RequestFormation.IllFormed r.language.entry γ.context row := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    rw [List.forall_mem_cons,← ih,← RequestFormation.diagnose_iff,List.mapM_cons]
    cases diagnose r.language.entry γ.context row <;>
      cases rest.mapM (diagnose r.language.entry γ.context) <;> simp

/-- All syntactic choices are considered, including choices whose
type constraints are still open. One surviving choice blocks rejection. -/
theorem conflicts_iff (i : p.Position) :
    (p.conflicts γ i).isSome ↔ (p.readings i ≠ [] ∧
      ∀ row ∈ p.readings i, RequestFormation.IllFormed r.language.entry γ.context row) := by
  unfold conflicts
  cases p.readings i with
  | nil => simp
  | cons row rest =>
    rw [diagnosed]
    exact ⟨fun h => ⟨by simp,h⟩,And.right⟩

theorem refutes {i paths} (found : p.conflicts γ i = some paths) :
    ¬ p.RequestsAt γ i := by
  rintro ⟨v,rfl,ready⟩
  obtain ⟨row,inside,fixed⟩ := p.included v
  unfold conflicts at found
  split at found
  · contradiction
  · have link := List.mapM_eq_some_iff_forall₂.mp found
    obtain ⟨len,each⟩ := List.forall₂_iff_get.mp link
    obtain ⟨k,matchAt⟩ := List.mem_iff_get.mp inside
    have issue := each _ k.isLt (k.isLt.trans_eq len)
    erw [matchAt] at issue
    apply RequestFormation.impossible _ _ issue
    change ∀ x, some x ∈ RequestFormation.inputs row → _
    rw [fixed]
    exact ready

structure Failure where
  position : p.Position
  paths : List Address
  found : p.conflicts γ position = some paths

theorem Failure.invalid (bad : p.Failure γ) : ¬ ∀ i, p.RequestsAt γ i :=
  fun claimed => p.refutes γ bad.found (claimed _)

def failures : List (p.Failure γ) :=
  (List.finRange p.signature.rewrites.length).filterMap fun i =>
    match h : p.conflicts γ i with
    | none => none
    | some paths => some ⟨i,paths,h⟩

theorem detected (bad : p.Failure γ) : bad ∈ p.failures γ := by
  obtain ⟨i,paths,read⟩ := bad
  refine List.mem_filterMap.mpr ⟨i,List.mem_finRange _,?_⟩
  split <;> rename_i result
  · rw [read] at result; contradiction
  · cases Option.some.inj (read.symm.trans result)
    rfl

variable {domain : Objects.Domain} {ts : List TypeExpr} {env : RelationEnv}
  (caller : Objects.parameters r.language.entry γ.context = some ts)

include caller in
theorem requested {a b s w t}
    (tr : TypedOccurrences.WithTyping.Trace env p.signature p.sites
      (Objects.typing r.language.entry γ.context domain p.signature)
      ts.reverse a b s w t) :
    ∃ i : p.Position, ∃ bs children, w = .rule i.val bs children ∧ p.RequestsAt γ i := by
  cases tr with
  | rule v _ _ _ ports _ _ =>
    exact ⟨v.offer.position,_,_,rfl,v,rfl,
      RequestFormation.mandatory _ _ domain caller ports⟩

variable {γ} {a b : Term γ.depth} {q : r.Boundary γ a b} {s : Pattern} {v : r.Supply γ}

theorem Failure.excludes (bad : p.Failure γ) (event : p.Event q env domain v s)
    {bs children} (root : event.proof = .rule bad.position.val bs children) : False := by
  obtain ⟨tr,_⟩ := (p.exact_steps ..).mp event.checked
  obtain ⟨i,_,_,same,ok⟩ := p.requested γ q.given tr
  have fixed : bad.position = i := Fin.ext (Witness.rule.inj (root.symm.trans same)).1
  exact p.refutes γ bad.found (fixed ▸ ok)

theorem Failure.from_source (bad : p.Failure γ) (parser : Reader) (input : Files String)
    {bs children t data} (occurs : parser.Parses input files)
    (claimed : p.Source q env domain s (.rule bad.position.val bs children) t data) : False := by
  obtain ⟨_,tree,_,_,_,_,⟨_,z⟩,_,root,_⟩ :=
    (p.from_source q env domain {} s _ t data parser input).mpr ⟨occurs,claimed⟩
  exact Failure.excludes p bad z root

#print axioms conflicts_iff
#print axioms refutes
#print axioms detected
#print axioms Failure.excludes
#print axioms Failure.from_source

end SharedJudgments.Reading.ObjectProgram

namespace SharedJudgments.Reading

variable {files : Files Atom} (r : Reading files) (γ : r.Caller)

/-- Keep the resolved program with a field diagnostic so its ordinal
can always be interpreted. Success rules out this particular family of
conflicts. At a firing, the full typing derivation is still required. -/
abbrev Issue := String ⊕ (Σ p : r.ObjectProgram, p.Failure γ)

def review : Except (r.Issue γ) r.ObjectProgram :=
  match r.objects with
  | .error msg => .error (.inl msg)
  | .ok p =>
    match p.failures γ with
    | [] => .ok p
    | bad :: _ => .error (.inr ⟨p,bad⟩)

theorem review_iff (p : r.ObjectProgram) :
    r.review γ = .ok p ↔ p.failures γ = [] := by
  rw [review,r.objects_issued p]
  cases seen : p.failures γ <;> simp [seen]

theorem reviewed (p : r.ObjectProgram) (typed : ∀ i, p.RequestsAt γ i) :
    r.review γ = .ok p := by
  rw [review_iff]
  cases p.failures γ with
  | nil => rfl
  | cons bad _ => exact (bad.invalid p γ typed).elim

variable {r γ} {a b : Term γ.depth} (p : r.ObjectProgram) (q : r.Boundary γ a b)
  (env : RelationEnv) (domain : Objects.Domain) (h : Objects.Advice)
  (s : Pattern) (w : Witness) (t : Pattern) (data : List p.Offer)

/-- A declaration with a reading for all its fixed requests need not
wait for a proof search in order to pass this review. All answers of
the original scoped evaluation remain attainable. -/
theorem reviewed_source (typed : ∀ i, p.RequestsAt γ i) (parser : Reader) (input : Files String) :
    (∃ n tree, (tree,⟨files,r⟩) ∈ parser.enumerate input choose n ∧
      r.review γ = .ok p ∧ r.boundary γ a b = some q ∧
      ∃ k, ∃ z ∈ p.explore q env domain h s k,
        z.2.proof = w ∧ z.2.target = t ∧ z.2.data = data) ↔
      parser.Parses input files ∧ p.Source q env domain s w t data := by
  simpa only [r.reviewed γ p typed,r.objects_issued p] using
    p.from_source q env domain h s w t data parser input

#print axioms reviewed_source

end SharedJudgments.Reading

end Mettapedia.GSLT.Compilation.Correctness
