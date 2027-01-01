module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQuerySelect
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationSites

/-! # Issuing conditional equation receipts from live declaration and fact roots -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.QueryOccurrences (Fact Call)
open Control.AuthoredEvaluation (Machine)
open Uniform.OrderedMatching (isData isDataList)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication (Store)
open EvaluationMetagraphValues (tree)
open EvaluationStoredEquation (Snapshot data_guard)
open Mettapedia.Machines.Refocusing (Context BranchingStrategy)

structure Tables (O : Type) (l : LanguageDef.Source) where
  equations : Snapshot O l
  facts : FactTable O
  disjoint : ∀ i, equations.occurrence i ∉ facts.entries.map Prod.fst

def calls? (rule : RewriteRule) : Option (List Call) :=
  rule.premises.mapM (fun | .relationQuery name args => some (name,args) | _ => none)

private theorem calls_of (qs : List Call) :
    (qs.map (fun q => Premise.relationQuery q.1 q.2)).mapM
      (fun | .relationQuery name args => some (name,args) | _ => none) = some qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [List.mapM_cons,ih]

theorem supported_calls {r : RewriteRule} {qs : List Call} (support : IndexedQueryWitnesses.Supported r qs) :
    calls? r = some qs := by rw [calls?,support.premises]; exact calls_of qs

structure Receipt (O : Type) where
  ordinal : Nat
  declaration : O
  subject : O
  path : Path
  schema : Schema
  redex : Pattern
  indices : List Nat
  reads : List (O × Fact)
  answer : Pattern
  result : Pattern
  deriving DecidableEq, Repr

def eligible {O : Type} [DecidableEq O] {l : LanguageDef.Source} (tables : Tables O l) (st : Store O) (o : O) (whole : Pattern) : Bool :=
  liveRead st (o,tree whole) && (List.finRange l.rewrites.length).all (fun i => tables.equations.occurrence i != o) &&
    !(tables.facts.entries.map Prod.fst).contains o

theorem eligible_iff {O : Type} [DecidableEq O] {l : LanguageDef.Source} (tables : Tables O l) (st : Store O) (o : O) (whole : Pattern) :
    eligible tables st o whole = true ↔ o ∈ st.live ∧ st.label o = tree whole ∧
      (∀ i, tables.equations.occurrence i ≠ o) ∧ o ∉ tables.facts.entries.map Prod.fst := by
  simp [eligible,List.all_eq_true,and_assoc]

def readSchema? {O : Type} [DecidableEq O] {l : LanguageDef.Source} (tables : Tables O l) (st : Store O) (i : Fin l.rewrites.length) : Option Schema := do
  let row := l.rewrites[i]
  let qs ← calls? row
  let expected := body row qs
  let o := tables.equations.occurrence i
  if liveRead st (o,tree expected.syntax) then Schema.read? (st.label o) else none

theorem readSchema_iff {O : Type} [DecidableEq O] {l : LanguageDef.Source} (tables : Tables O l) (st : Store O)
    (i : Fin l.rewrites.length) (qs : List Call) (call : calls? l.rewrites[i] = some qs) (schema : Schema) :
    readSchema? tables st i = some schema ↔ schema = body l.rewrites[i] qs ∧ liveRead st (tables.equations.occurrence i,tree schema.syntax) = true := by
  let name := tables.equations.occurrence i
  let val := body l.rewrites[i] qs
  simp only [readSchema?,call]
  change (if liveRead st (name,tree val.syntax) then Schema.read? (st.label name) else none) = some schema ↔ _
  cases check : liveRead st (name,tree val.syntax) with
  | false =>
    simp only [Bool.false_eq_true,ite_false,reduceCtorEq,false_iff,not_and]
    rintro rfl; exact fun yes => by rw [check] at yes; cases yes
  | true =>
    have exact_ := ((liveRead_iff ..).mp check).2
    change st.label name = tree val.syntax at exact_
    rw [ite_eq_left rfl,exact_,Schema.roundtrip,Option.some.injEq]
    exact ⟨fun eq => ⟨eq.symm,eq ▸ check⟩,fun h => h.1.symm⟩

def record {O : Type} {m : Machine} (tables : Tables O m.language) (i : Fin m.language.rewrites.length) (o : O)
    {k : m.spec.declaration.signature.Kind} (ctx : Context m.spec.declaration.signature () k)
    (redex : Pattern) (schema : Schema) (ids : List Nat) (reads : List (O × Fact)) (ans : Pattern) : Receipt O :=
  ⟨i,tables.equations.occurrence i,o,(PositionedEvaluation.shell m.spec.declaration ctx).path,schema,redex,ids,reads,ans,ctx.plug ans⟩

def offered {O : Type} [DecidableEq O] {m : Machine} (tables : Tables O m.language) (st : Store O) (i : Fin m.language.rewrites.length) (o : O)
    {k : m.spec.declaration.signature.Kind} (ctx : Context m.spec.declaration.signature () k) (redex : Pattern) (schema : Schema) : List (Receipt O) :=
  if isData redex then (surviving tables.facts st schema redex).filterMap fun (ids,ans) =>
    (tables.facts.atIndices ids).map fun reads => record (m := m) tables i o ctx redex schema ids reads ans
  else []

def issueOne {O : Type} [DecidableEq O] (m : Machine) (tables : Tables O m.language) (st : Store O)
    (o : O) (whole : Pattern) (i : Fin m.language.rewrites.length) : List (Receipt O) :=
  if eligible tables st o whole then
    match m.spec.declaration.decompose () whole, readSchema? tables st i with
    | .redex ctx red, some schema => offered (m := m) tables st i o ctx red.1 schema
    | _,_ => []
  else []

def issue {O : Type} [DecidableEq O] (m : Machine) (tables : Tables O m.language) (st : Store O) (o : O) (whole : Pattern) :=
  (List.finRange m.language.rewrites.length).flatMap (issueOne m tables st o whole)

def Use {O : Type} [DecidableEq O] (m : Machine) (tables : Tables O m.language) (st : Store O) (o : O)
    (whole : Pattern) (i : Fin m.language.rewrites.length) (qs : List Call) (offer : Receipt O) : Prop :=
  let r := m.language.rewrites[i]
  ∃ (k : m.spec.declaration.signature.Kind) (ctx : Context m.spec.declaration.signature () k) (red : m.spec.declaration.signature.Redex k)
    (ids : List Nat) (facts : List (O × Fact)) (answer : Pattern),
    ctx.plug red.1 = whole ∧ isData red.1 = true ∧
    liveRead st (tables.equations.occurrence i,tree (body r qs).syntax) = true ∧
    IndexedQueryCompiler.Instance tables.facts.facts r.left r.right qs ids red.1 answer ∧
    List.Forall₂ (fun id row => tables.facts.entries[id]? = some row) ids facts ∧
    (∀ x ∈ facts, x.1 ∈ st.live ∧ st.label x.1 = factTree x.2) ∧
    offer = record (m := m) tables i o ctx red.1 (body r qs) ids facts answer

theorem issued_iff {O : Type} [DecidableEq O] (m : Machine) (tables : Tables O m.language) (st : Store O)
    (o : O) (whole : Pattern) (i : Fin m.language.rewrites.length) {qs code}
    (support : IndexedQueryWitnesses.Supported m.language.rewrites[i] qs)
    (compiled : IndexedQueryCompiler.compile m.language.rewrites[i].left m.language.rewrites[i].right qs = some code)
    (data : ∀ f ∈ tables.facts.facts, isDataList f.2 = true)
    (admission : eligible tables st o whole = true) (offer : Receipt O) :
    offer ∈ issueOne m tables st o whole i ↔ Use m tables st o whole i qs offer := by
  let d := m.spec.declaration
  let row := m.language.rewrites[i]
  let schema := body row qs
  have reader := readSchema_iff tables st i qs (supported_calls support)
  have recover := BranchingStrategy.decompose_plug (strategy := m.strategy (Control.QueryOccurrences.provider tables.facts.facts))
    (BranchingStrategy.refocusingComplete (d.credits m.admitted.strategy.wellFormed) (d.unique m.admitted.strategy.wellFormed ())) whole
  unfold issueOne
  rw [ite_eq_left admission]
  constructor
  · intro inside
    cases dec : m.spec.declaration.decompose () whole with
    | value _ | blocked _ => simp [dec] at inside
    | @redex k ctx red =>
      rw [dec] at inside recover
      cases read : readSchema? tables st i with
      | none => simp [read] at inside
      | some found =>
        obtain ⟨same,held⟩ := (reader found).mp read
        subst found
        rw [read] at inside
        change offer ∈ offered (m := m) tables st i o ctx red.1 (body row qs) at inside
        unfold offered at inside
        split at inside
        · rename_i valid
          obtain ⟨⟨ids,ans⟩,member,made⟩ := List.mem_filterMap.mp inside
          obtain ⟨facts,look,eq⟩ := Option.map_eq_some_iff.mp made
          obtain ⟨inst,proofs,registered,active⟩ := (surviving_iff tables.facts st data support compiled valid ids).mp member
          have same := Option.some.inj (look.symm.trans ((atIndices_iff ..).mpr registered))
          subst proofs
          exact ⟨k,ctx,red,ids,facts,ans,recover,valid,held,inst,(atIndices_iff ..).mp look,active,eq.symm⟩
        · cases inside
  · rintro ⟨k,ctx,red,ids,facts,ans,rfl,valid,held,inst,registered,active,rfl⟩
    have chosen : m.spec.declaration.decompose () (ctx.plug red.1) = .redex ctx red :=
      (d.unique m.admitted.strategy.wellFormed ()).redex ctx red
    rw [chosen,(reader schema).mpr ⟨rfl,held⟩]
    change _ ∈ offered (m := m) tables st i o ctx red.1 schema
    rw [offered,ite_eq_left valid]
    exact List.mem_filterMap.mpr ⟨(ids,ans),(surviving_iff tables.facts st data support compiled valid ids).mpr ⟨inst,facts,registered,active⟩,
      Option.map_eq_some_iff.mpr ⟨facts,(atIndices_iff ..).mpr registered,rfl⟩⟩

#print axioms issued_iff
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
