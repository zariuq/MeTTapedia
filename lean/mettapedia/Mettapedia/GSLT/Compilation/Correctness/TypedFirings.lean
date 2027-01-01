module

public import Mettapedia.GSLT.Compilation.Correctness.RequestInputs
public import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader
public import Mettapedia.GSLT.Compilation.Correctness.RuleVisits

/-!
# Formations along a scoped computation

There is one instruction sequence per source rule. A firing chooses
one of its formations. The choice at a recursive call belongs to the
child, and a quantified call has one child for each occurrence.

The ordinary witness gives the tree of calls, including the values
read and returned. A second list records the chosen formations in
preorder. The tree alone determines the boundaries between subtrees,
so the list need not repeat any term or premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedFirings

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open ScopedPremiseCorrespondence ToTransform
open ScopedPatterns (run emit)
open TypedOccurrences (Formation Sites Demand compatible nested)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)

abbrev Typing := TypedOccurrences.Typing

/-- The selected code belongs to a visit. Its index identifies the
authored declaration, even when two formations resolve different heads. -/
structure Program (n : Nat) where
  query : Provider
  Site : Type
  index : Site → Fin n
  formation : Site → Formation
  code : Site → ToTransform.Code

variable {n : Nat} (P : Program n) (typed : Typing)

/-- A family with one instruction per source position can share the
ordinary program vector directly. -/
def fromImage (image : Image n) (site : Type) (index : site → Fin n)
    (formation : site → Formation) : Program n :=
  ⟨image.query,site,index,formation,fun i => image.rules.get (index i)⟩

def available (Γ : List TypeExpr) (locals : TypedOccurrences.Context) (bs : Bindings) : Prop :=
  ∀ x Δ a, (x,Δ,a) ∈ locals → ∀ t, bs.lookup x = some t → typed (Δ ++ Γ) t a

def readRelation (name : String) (args : ScopedPatterns.Columns) (bs : Bindings) : List Bindings :=
  (args.read (P.query name) bs).flatMap fun tuple =>
    (ScopedPatterns.tuple bs args.fields tuple).filterMap (mergeBindings bs)

/-- The application uses the missing parameters from the proposed
return. The same choice must survive the subsequent reply match. -/
def enter (before : Bindings) (names : List String) (after : Bindings) : Option Bindings :=
  assign? before (names.filter (fun x => (before.lookup x).isNone)).eraseDups after

def send (before : Bindings) (names : List String) (after : Bindings) (subject : ScopedPatterns.Subject) :=
  (enter before names after).bind fun known => subject.offer known

def receive (before : Bindings) (names : List String) (matched after : Bindings) :=
  (enter before names after).bind fun known => Inputs.schematic.combine known matched

/-- An authored local declaration fixes both endpoints of the child.
The depth is checked independently, even if the request is closed. -/
def fits (active : List TypeExpr) (depth : Nat) (scope : Option (List TypeExpr × TypeExpr))
    (Δ : List TypeExpr) (a b : TypeExpr) : Prop :=
  Δ.length = depth ∧
  match scope with
  | none => active <:+ Δ
  | some (slots,t) => Δ = slots ++ active ∧ a = t ∧ b = t

mutual

inductive Fires :
    List TypeExpr → TypeExpr → TypeExpr → Pattern → Witness → Pattern → List P.Site → Prop
  | rule (i : P.Site) {Γ s t initial final proofs visits} :
      typed Γ s (P.formation i).input →
      initial ∈ run (P.code i).left s →
      available typed Γ (P.formation i).locals initial →
      Sequence Γ (P.formation i).locals initial (P.code i).tests (P.formation i).premises proofs final visits →
      emit (P.code i).right final = some t →
      typed Γ t (P.formation i).output →
      Fires Γ (P.formation i).input (P.formation i).output s (.rule (P.index i).val initial proofs) t
        (i :: visits)

inductive Performs :
    List TypeExpr → List TypeExpr → Bindings → Test → Demand → Witness → Bindings → List P.Site → Prop
  | fresh {Γ Ω before after x term} :
      after ∈ (Inspection.fresh before x term).results →
      Performs Γ Ω before (.fresh x term) .fresh (.base after) after []
  | relation {Γ Ω before after j args types} :
      after ∈ readRelation P j args before →
      (∃ values, args.offer after = some values ∧ List.Forall₂ (typed (Ω ++ Γ)) values types) →
      Performs Γ Ω before (.relation j args) (.relation types) (.base after) after []
  | call {Γ Ω Δ a b before after matched names depth scope input output request reply proof visits} :
      fits Ω depth scope Δ a b →
      send before names after input = some request →
      Fires (Δ ++ Γ) a b request proof reply visits →
      matched ∈ ScopedPatterns.ReturnPattern.read (enter before names after) reply output →
      receive before names matched after = some after →
      Performs Γ Ω before (.solve names (.step depth scope input output)) (.call Δ a b)
        (.premiseStep proof reply matched after) after visits
  | each {Γ Ω Λ depth before c x a k elements body d proofs visits} :
      before.lookup c = some (.collection k elements none) →
      compatible Ω Λ depth →
      Traverse Γ (nested Ω Λ) Λ before x a body d elements proofs visits →
      Performs Γ Ω before (.each depth c x body) (.each Λ a d) (.forAll proofs) before visits

inductive Traverse :
    List TypeExpr → List TypeExpr → List TypeExpr → Bindings → String → TypeExpr → Test → Demand → List Pattern →
    List Witness → List P.Site → Prop
  | nil {Γ Ω Λ before x a body d} : Traverse Γ Ω Λ before x a body d [] [] []
  | cons {Γ Ω Λ before x a body d element elements proof proofs result first rest} :
      typed (Λ ++ Γ) element a →
      Performs Γ Ω (bindParameter before x element) body d proof result first →
      Traverse Γ Ω Λ before x a body d elements proofs rest →
      Traverse Γ Ω Λ before x a body d (element :: elements) (proof :: proofs) (first ++ rest)

inductive Sequence :
    List TypeExpr → TypedOccurrences.Context → Bindings → List Test → List Demand →
    List Witness → Bindings → List P.Site → Prop
  | nil {Γ locals before} (filled : TypedOccurrences.Residual typed Γ locals before) :
      Sequence Γ locals before [] [] [] before []
  | cons {Γ locals before middle after p ps d ds proof proofs first rest} :
      Performs Γ [] before p d proof middle first →
      available typed Γ locals middle →
      Sequence Γ locals middle ps ds proofs after rest →
      Sequence Γ locals before (p :: ps) (d :: ds) (proof :: proofs) after (first ++ rest)
end

variable {l : LanguageDef.Source} (env : RelationEnv) (sites : Sites l) (free : FreeTypeContext)

abbrev compile : Program l.rewrites.length :=
  ⟨(RequestInputs.translate .schematic env l).query,sites.Site,sites.index,sites.formation,
    fun i => RequestInputs.encode .schematic (sites.rule i)⟩

abbrev typing (l : LanguageDef.Source) (free : FreeTypeContext) : Typing := HasType l free

theorem fromImage_eq (direct : sites.direct) :
    fromImage (RequestInputs.translate .schematic env l) sites.Site sites.index sites.formation =
      compile env sites := by
  unfold fromImage compile
  congr 1
  funext i
  rw [direct i,RequestInputs.rule_at]

theorem read_exact (atSite : Frame) (j : String) (args : List Pattern) (bs : Bindings) :
    readRelation (compile env sites) j (ScopedPatterns.columns (some atSite) args) bs =
      Guard.observe (some atSite) env l bs (.relationQuery j args) := by
  simp only [readRelation, RequestInputs.translate, ToTransform.translate, ScopedPatterns.accept_exact,
    ScopedPatterns.provided_exact, Guard.read_query, Guard.query]

theorem fresh_exact (l : LanguageDef.Source) (atSite : Frame) (c : FreshnessCondition) (bs : Bindings) :
    (Inspection.fresh bs (ScopedPatterns.nameOperand (some atSite) c.varName)
        (ScopedPatterns.subject (some atSite) c.term)).results =
      Guard.observe (some atSite) env l bs (.freshness c) := by
  rw [ScopedPremiseCorrespondence.fresh_exact, Guard.read_fresh]

theorem send_exact (atSite : Frame) (depth : Nat) (s : Pattern) (before after : Bindings) :
    send before s.freeFvarNames after (ScopedPatterns.request .schematic atSite depth s) =
      Inputs.schematic.request? atSite before depth s after := by
  simp only [send, enter, ScopedPatterns.request_exact]
  rfl

theorem receive_exact (s : Pattern) (before matched after : Bindings) :
    receive before s.freeFvarNames matched after = Inputs.schematic.resolve? before s matched after :=
  rfl

variable {env sites free} {judge : Typing}

/-! ## Issuing the chosen typed derivation -/

mutual
theorem issue {Γ a b s w t} (r : TypedOccurrences.WithTyping.Trace env l sites judge Γ a b s w t) :
    Fires (compile env sites) judge Γ a b s w t (visits r) :=
  match r with
  | .rule (final := final) i source matched entered children made target => by
    rw [visits]
    refine Fires.rule (P := compile env sites) (typed := judge) i (final := final)
      source ?_ entered ?_ ?_ target
    · simpa only [compile, RequestInputs.encode, ScopedPatterns.entry_exact] using matched
    · exact issuePorts children
    · simpa only [compile, RequestInputs.encode, RequestInputs.emit_result] using made
termination_by structural r

theorem issuePort {Γ Ω atSite bs p d w final}
    (r : TypedOccurrences.WithTyping.Port env l sites judge Γ Ω atSite bs p d w final) :
    Performs (compile env sites) judge Γ Ω bs (RequestInputs.port .schematic atSite p)
      d w final (childVisits r) :=
  match r with
  | .fresh holds => by
    rw [childVisits]
    rename_i c
    exact .fresh ((fresh_exact env l atSite c bs).symm ▸ holds)
  | .relation holds args => by
    rw [childVisits]
    apply Performs.relation
    · simpa only [Inputs.scope, read_exact] using holds
    · simpa only [Inputs.scope, ScopedPatterns.offer_exact, Guard.offer] using args
  | .call endpoints annotated depth sent child received merged => by
    rw [childVisits]
    have runChild := issue child
    cases annotated <;>
      simp only [stepEndpoints,Option.some.injEq,Prod.mk.injEq] at endpoints <;>
      obtain ⟨rfl,rfl⟩ := endpoints <;>
      refine .call ?_ ?_ runChild ?_ ?_
    all_goals first
      | exact ⟨depth, by assumption⟩
      | exact ⟨depth, rfl, rfl, rfl⟩
      | rwa [send_exact]
      | rwa [ScopedPatterns.reply_exact]
      | exact merged
  | .each found shared children => by
    rw [childVisits]
    exact .each found shared (issueMembers children)
termination_by structural r

theorem issueMembers {Γ Ω Λ atSite bs x a body d elements ws}
    (r : TypedOccurrences.WithTyping.Members env l sites judge Γ Ω Λ atSite bs x a body d elements ws) :
    Traverse (compile env sites) judge Γ Ω Λ bs x a (RequestInputs.port .schematic atSite body)
      d elements ws (memberVisits r) :=
  match r with
  | .nil => .nil
  | .cons _ typed head more => by
    rw [memberVisits]
    exact .cons typed (issuePort head) (issueMembers more)
termination_by structural r

theorem issuePorts {Γ atSite locals bs ps ds ws final}
    (r : TypedOccurrences.WithTyping.Ports env l sites judge Γ atSite locals bs ps ds ws final) :
    Sequence (compile env sites) judge Γ locals bs
      (RequestInputs.tests .schematic atSite ps) ds ws final (portVisits r) :=
  match r with
  | .nil values => .nil (TypedOccurrences.fillers_iff.mp ⟨values⟩)
  | .cons _ head typed more => by
    rw [portVisits]
    exact .cons (issuePort head) typed (issuePorts more)
termination_by structural r
end

#print axioms fromImage_eq
#print axioms issue

/-! ## Reading the derivation back from the executed instructions -/

mutual
theorem recover {Γ a b s w t ids}
    (r : Fires (compile env sites) judge Γ a b s w t ids) :
    ∃ tr : TypedOccurrences.WithTyping.Trace env l sites judge Γ a b s w t, visits tr = ids :=
  match r with
  | .rule i source matched entered children made target => by
    obtain ⟨ps, recorded⟩ := recoverPorts children (Inputs.schematic.start (sites.rule i))
      (sites.rule i).premises rfl
    simp only [RequestInputs.encode, ScopedPatterns.entry_exact] at matched
    simp only [RequestInputs.encode, RequestInputs.emit_result] at made
    refine ⟨.rule i source matched entered ps made target, ?_⟩
    exact congrArg (List.cons i) recorded
termination_by structural r

theorem recoverPort {Γ Ω before code d w after ids}
    (r : Performs (compile env sites) judge Γ Ω before code d w after ids)
    (atSite : Frame) (p : Premise) (read : RequestInputs.port .schematic atSite p = code) :
    ∃ tr : TypedOccurrences.WithTyping.Port env l sites judge Γ Ω atSite before p d w after, childVisits tr = ids :=
  match r with
  | .fresh holds => by
    cases p <;> simp [RequestInputs.port, RequestInputs.stepPort, Inputs.scope] at read
    rcases read with ⟨rfl,rfl⟩
    rw [fresh_exact env l] at holds
    exact ⟨.fresh holds, rfl⟩
  | .relation holds typed => by
    cases p <;> simp [RequestInputs.port, RequestInputs.stepPort, Inputs.scope] at read
    rcases read with ⟨rfl,rfl⟩
    rw [read_exact] at holds
    rw [ScopedPatterns.offer_exact, Guard.offer] at typed
    exact ⟨.relation holds typed, rfl⟩
  | .call valid sent child received merged => by
    obtain ⟨proof, recorded⟩ := recover child
    cases p <;> simp [RequestInputs.port, RequestInputs.stepPort, Inputs.scope,
      Test.solve.injEq, Test.step.injEq] at read
    · rcases read with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [send_exact] at sent
      rw [ScopedPatterns.reply_exact] at received
      exact ⟨.call rfl (.ordinary _ _ _ _ _ valid.2) valid.1 sent proof received merged, recorded⟩
    · rcases read with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rcases valid with ⟨depth, rfl, rfl, rfl⟩
      rw [send_exact] at sent
      rw [ScopedPatterns.reply_exact] at received
      exact ⟨.call rfl (.localStep _) depth sent proof received merged, recorded⟩
  | .each found shared children => by
    have descend := recoverMembers children
    cases p <;> simp [RequestInputs.port, RequestInputs.stepPort, Inputs.scope, Test.each.injEq] at read
    rcases read with ⟨rfl,rfl,rfl,eq⟩
    obtain ⟨members, recorded⟩ := descend _ _ eq
    exact ⟨.each found shared members, recorded⟩
termination_by structural r

theorem recoverMembers {Γ Ω Λ before x a code d elements proofs ids}
    (r : Traverse (compile env sites) judge Γ Ω Λ before x a code d elements proofs ids)
    (atSite : Frame) (p : Premise) (read : RequestInputs.port .schematic atSite p = code) :
    ∃ tr : TypedOccurrences.WithTyping.Members env l sites judge Γ Ω Λ atSite before x a p d elements proofs,
      memberVisits tr = ids :=
  match r with
  | .nil => ⟨.nil, rfl⟩
  | .cons typed head tail => by
    obtain ⟨first, a⟩ := recoverPort head atSite p read
    obtain ⟨rest, b⟩ := recoverMembers tail atSite p read
    exact ⟨.cons _ typed first rest, congrArg₂ List.append a b⟩
termination_by structural r

theorem recoverPorts {Γ locals before codes ds proofs after ids}
    (r : Sequence (compile env sites) judge Γ locals before codes ds proofs after ids)
    (atSite : Frame) (ps : List Premise)
    (read : RequestInputs.tests .schematic atSite ps = codes) :
    ∃ tr : TypedOccurrences.WithTyping.Ports env l sites judge Γ atSite locals before ps ds proofs after,
      portVisits tr = ids :=
  match r with
  | .nil filled => by
    cases ps with
    | nil =>
      obtain ⟨values⟩ := TypedOccurrences.fillers_iff.mpr filled
      exact ⟨.nil values,rfl⟩
    | cons => cases read
  | .cons head typed tail => by
    cases ps with
    | nil => cases read
    | cons p ps =>
      obtain ⟨eq,eqs⟩ := List.cons.inj read
      obtain ⟨first, a⟩ := recoverPort head atSite p eq
      obtain ⟨rest, b⟩ := recoverPorts tail (Inputs.schematic.next atSite) ps eqs
      exact ⟨.cons _ first typed rest, congrArg₂ List.append a b⟩
termination_by structural r
end

theorem exact_trace {Γ a b s w t ids} :
    Fires (compile env sites) judge Γ a b s w t ids ↔
      ∃ tr : TypedOccurrences.WithTyping.Trace env l sites judge Γ a b s w t, visits tr = ids :=
  ⟨recover, fun ⟨tr,h⟩ => h ▸ issue tr⟩

theorem step_iff {Γ a b s w t} :
    (∃ ids, Fires (compile env sites) (typing l free) Γ a b s w t ids) ↔
      TypedOccurrences.Step env l sites free Γ a b s w t := by
  constructor
  · rintro ⟨_,r⟩
    exact ⟨(recover r).choose⟩
  · rintro ⟨r⟩
    exact ⟨_,issue r⟩

#print axioms exact_trace
#print axioms step_iff

end Mettapedia.GSLT.Compilation.Correctness.TypedFirings
