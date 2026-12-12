module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationRead

/-! # Issuing ground residuals at the selected evaluation port

The evaluator selects the redex. The indexed table reads one physical
declaration. Its decoded pattern supplies the matcher and its decoded
right side supplies substitution. A receipt records both address roles,
the bindings, the local result and the new enclosing expression.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation
open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open Control.AuthoredEvaluation (Machine attempt)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Machines.Refocusing (Context BranchingStrategy)
open Publication (Store)
open EvaluationMetagraphValues (tree)

structure Receipt (O : Type) where
  ordinal : Nat
  declaration : O
  subject : O
  path : Path
  lhs : Pattern
  rhs : Pattern
  redex : Pattern
  bindings : Bindings
  answer : Pattern
  result : Pattern
  deriving DecidableEq

def record {O : Type} {m : Machine} (snap : Snapshot O m.language) (i : Fin m.language.rewrites.length) (subject : O)
    {k : m.spec.declaration.signature.Kind} (ctx : Context m.spec.declaration.signature () k)
    (redex lhs rhs : Pattern) (hit : Bindings × Pattern) : Receipt O :=
  ⟨i,snap.occurrence i,subject,(PositionedEvaluation.shell m.spec.declaration ctx).path,lhs,rhs,redex,hit.1,hit.2,ctx.plug hit.2⟩

/-- Issue one declaration occurrence at the decomposition selected by the
guest. The data root and declaration table are separate roles. -/
def issueOne {O : Type} [DecidableEq O] (m : Machine) (snap : Snapshot O m.language)
    (st : Store O) (subject : O) (whole : Pattern) (i : Fin m.language.rewrites.length) : List (Receipt O) :=
  if subject ∈ st.live ∧ Mettapedia.Algorithms.Compression.FramedTree.encode (st.label subject) =
      Mettapedia.Algorithms.Compression.FramedTree.encode (tree whole) ∧ (List.finRange m.language.rewrites.length).all (fun n => snap.occurrence n != subject) then
    match m.spec.declaration.decompose () whole, designated snap st i with
    | .redex ctx red, some (lhs,rhs) =>
      (instances lhs rhs red.1).map (record (m := m) snap i subject ctx red.1 lhs rhs)
    | _,_ => []
  else []

def issue {O : Type} [DecidableEq O] (m : Machine) (snap : Snapshot O m.language) (st : Store O)
    (subject : O) (whole : Pattern) :=
  (List.finRange m.language.rewrites.length).flatMap (issueOne m snap st subject whole)

/-- A source observation retaining the rule occurrence and ordinary matcher
witness. A ready redex is typed by the actual declaration's signature.
Distinct eligible contexts are resolved by that declaration's decomposition. -/
def Use {O : Type} (m : Machine) (env : Engine.RelationEnv) (snap : Snapshot O m.language) (subject : O)
    (whole : Pattern) (i : Fin m.language.rewrites.length) (offer : Receipt O) : Prop :=
  ∃ (k : m.spec.declaration.signature.Kind) (ctx : Context m.spec.declaration.signature () k)
    (r : m.spec.declaration.signature.Redex k) (b : Bindings) (answer : Pattern),
    ctx.plug r.1 = whole ∧ (.rule i b [],answer) ∈ attempt env m.language r.1 i ∧
      offer = record (m := m) snap i subject ctx r.1 m.language.rewrites[i].left m.language.rewrites[i].right (b,answer)

theorem data_guard {O : Type} [DecidableEq O] {m : Machine} {snap : Snapshot O m.language} {st : Store O}
    {subject : O} {whole : Pattern} (live : subject ∈ st.live) (input : st.label subject = tree whole)
    (separate : ∀ i, snap.occurrence i ≠ subject) :
    subject ∈ st.live ∧ Mettapedia.Algorithms.Compression.FramedTree.encode (st.label subject) =
      Mettapedia.Algorithms.Compression.FramedTree.encode (tree whole) ∧
      (List.finRange m.language.rewrites.length).all (fun n => snap.occurrence n != subject) := by
  exact ⟨live,congrArg _ input,List.all_eq_true.mpr (fun n _ => bne_iff_ne.mpr (separate n))⟩

theorem issued_at_live_rule {O : Type} [DecidableEq O] (m : Machine) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (env : Engine.RelationEnv) (snap : Snapshot O m.language) (st : Store O) (subject : O)
    (whole : Pattern) (i : Fin m.language.rewrites.length) (offer : Receipt O) (liveRule : snap.occurrence i ∈ st.live)
    (ruleBody : st.label (snap.occurrence i) = stored m.language.rewrites[i].left m.language.rewrites[i].right)
    (live : subject ∈ st.live) (input : st.label subject = tree whole) (separate : ∀ i, snap.occurrence i ≠ subject) :
    offer ∈ issueOne m snap st subject whole i ↔ Use m env snap subject whole i offer := by
  let row := m.language.rewrites[i]
  have arrived := (designated_iff snap st i row.left row.right).mpr ⟨liveRule,ruleBody,rfl⟩
  have guard_ := data_guard live input separate
  have recovering := BranchingStrategy.decompose_plug (strategy := m.strategy env)
    (BranchingStrategy.refocusingComplete (m.spec.declaration.credits m.admitted.strategy.wellFormed)
      (m.spec.declaration.unique m.admitted.strategy.wellFormed ())) whole
  constructor
  · intro mem
    unfold issueOne at mem
    rw [ite_eq_left guard_,arrived] at mem
    cases dec : m.spec.declaration.decompose () whole with
    | value _ | blocked _ => simp [dec] at mem
    | @redex k ctx red =>
      rw [dec] at mem recovering
      obtain ⟨⟨b,t⟩,ok,rfl⟩ := List.mem_map.mp mem
      refine ⟨_,ctx,red,b,t,recovering,?_,rfl⟩
      rw [attempts_exact ordinary fo env i red.1]
      exact List.mem_map.mpr ⟨(b,t),ok,rfl⟩
  · rintro ⟨k,ctx,red,b,t,rfl,ok,rfl⟩
    have dec := (m.spec.declaration.unique m.admitted.strategy.wellFormed ()).redex ctx red
    change m.spec.declaration.decompose () (ctx.plug red.1) = .redex ctx red at dec
    unfold issueOne
    rw [ite_eq_left guard_,dec,arrived]
    rw [attempts_exact ordinary fo env i red.1] at ok
    obtain ⟨⟨b',t'⟩,inside,e⟩ := List.mem_map.mp ok
    cases e
    exact List.mem_map.mpr ⟨_,inside,rfl⟩

theorem issued_iff {O : Type} [DecidableEq O] (m : Machine) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (env : Engine.RelationEnv) (snap : Snapshot O m.language) (st : Store O) (subject : O)
    (whole : Pattern) (i : Fin m.language.rewrites.length) (offer : Receipt O) (held : snap.Held st)
    (live : subject ∈ st.live) (input : st.label subject = tree whole) (separate : ∀ i, snap.occurrence i ≠ subject) :
    offer ∈ issueOne m snap st subject whole i ↔ Use m env snap subject whole i offer :=
  issued_at_live_rule m ordinary fo env snap st subject whole i offer (held i).1 (held i).2 live input separate

/-- Only the rule currently being read must exist. Deleting, replacing or
restoring other entries leaves precisely the eligible source subrelation. -/
theorem partial_issuance {O : Type} [DecidableEq O] (m : Machine) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (env : Engine.RelationEnv) (snap : Snapshot O m.language)
    (st : Store O) (subject : O) (whole : Pattern) (i : Fin m.language.rewrites.length) (offer : Receipt O)
    (live : subject ∈ st.live) (input : st.label subject = tree whole) (separate : ∀ i, snap.occurrence i ≠ subject) :
    offer ∈ issueOne m snap st subject whole i ↔ (snap.occurrence i ∈ st.live ∧
      st.label (snap.occurrence i) = stored m.language.rewrites[i].left m.language.rewrites[i].right) ∧
      Use m env snap subject whole i offer := by
  by_cases active : snap.occurrence i ∈ st.live ∧
      st.label (snap.occurrence i) = stored m.language.rewrites[i].left m.language.rewrites[i].right
  · exact (issued_at_live_rule m ordinary fo env snap st subject whole i offer active.1 active.2 live input separate).trans
      ⟨fun h => ⟨active,h⟩,And.right⟩
  · have off : designated snap st i = none := by
      cases h : designated snap st i with
      | none => rfl
      | some ab =>
        obtain ⟨a,b⟩ := ab
        obtain ⟨avail,body,same⟩ := (designated_iff snap st i a b).mp h
        obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp same
        exact (active ⟨avail,body⟩).elim
    simp only [active,false_and,iff_false]
    unfold issueOne
    rw [ite_eq_left (data_guard live input separate),off]
    cases m.spec.declaration.decompose () whole <;> simp

theorem issued_all_iff {O : Type} [DecidableEq O] (m : Machine) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (env : Engine.RelationEnv) (snap : Snapshot O m.language) (st : Store O) (subject : O)
    (whole : Pattern) (offer : Receipt O) (held : snap.Held st) (live : subject ∈ st.live)
    (input : st.label subject = tree whole) (separate : ∀ i, snap.occurrence i ≠ subject) :
    offer ∈ issue m snap st subject whole ↔ ∃ i, Use m env snap subject whole i offer := by
  simp only [issue,List.mem_flatMap,List.mem_finRange,true_and,issued_iff m ordinary fo env snap st subject whole _ offer held live input separate]

#print axioms issued_iff
end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
