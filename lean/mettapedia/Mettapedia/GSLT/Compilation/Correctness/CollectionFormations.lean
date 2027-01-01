module

public import Mettapedia.GSLT.Compilation.Correctness.RowProjection
public import Mettapedia.GSLT.Compilation.Correctness.FormationSites

/-!
# Formations at uses of a collection notation

One choice of constructor positions, variable sorts and sort arguments
is submitted at each visit. Every site is checked in the signature
where the operations have names. The names therefore enter the executed
instruction as well as its formation derivation. A later visit to the
same source ordinal may have a different instruction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open ModuleSource
open TypedOccurrenceReader (Annotations)
open FormationChoices (proposals proposals_eventually)
open LbnfDecode (Decode)
open RequestFormation (inputs)

variable (notationLanguage : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)

structure Offer where
  position : Fin l.rewrites.length
  annotations : Annotations notationLanguage
  arguments : SortsAt R
  exposed : Option (SortsAt R) := none

/-- An unchanged rule reuses its first derivation. An explicit
application can alter the local sort problem. -/
def finish (raw : R.code) (t : RewriteRule) (xs : Option (SortsAt R)) : Decode R.code := do
  if t = raw.source then
    unless xs.isNone do throw "unexpected second sort assignment"
    return raw
  let some ts := xs | throw "missing sort assignment for the resolved application"
  form R t [] ts

def targets (raw : R.code) (t : RewriteRule) (n : Nat) : List (Option (SortsAt R)) :=
  if t = raw.source then [none] else (solutions R t [] n).map some

theorem finished {raw : R.code} {t xs c} (ok : finish R raw t xs = .ok c) :
    c.source = t ∧ (c = raw ∨ ContextualApplications.validOperands t) ∧
      ∃ k, ∀ n ≥ k, xs ∈ targets R raw t n := by
  unfold finish at ok
  split at ok
  · rename_i same
    cases xs with
    | none =>
      cases ok
      exact ⟨same.symm,.inl rfl,0,fun _ _ => by simp [targets,same]⟩
    | some => contradiction
  · rename_i changed
    cases xs with
    | none => contradiction
    | some ts =>
      have h : form R t [] ts = .ok c := ok
      obtain ⟨eq,_,k,available⟩ := formed R h
      exact ⟨eq,.inr (form_operands R h),k,fun n le => by simp [targets,changed,available n le]⟩

def Preserved (raw c : R.code) : Prop :=
  c.formation.input = raw.formation.input ∧ c.formation.output = raw.formation.output ∧
  c.formation.premises = demands raw.source raw.formation

instance (raw c : R.code) : Decidable (Preserved R raw c) := by
  unfold Preserved
  exact inferInstance

/-- A structural collection and a declared operation are different
readings even when their element sorts agree. -/
def carrierHead : Pattern → Option String
  | .apply op _ => some op
  | _ => none

def domain (r : GrammarRule) : Option (CollType × TypeExpr) :=
  match r.bareParams with
  | [.simple _ (.collection k t)] => some (k,t)
  | _ => none

/-- In a pair of literals neither side supplies a result category.
Use the marked operations of that collection domain when present.
The structural interpretation is independent of the operation. -/
def preferred (base : LanguageDef.Source) (scope : Option (List String)) (marked : List String) :
    Option String → Bool
  | none => true
  | some op =>
    marked.contains op || !(base.terms.any fun r => r.label == op &&
      base.terms.any fun q => scope.all (·.contains q.label) &&
        marked.contains q.label && (domain q).isSome && domain q == domain r)

def paired (base : LanguageDef.Source) (scope : Option (List String)) (marked : List String)
    (lhs rhs left right : Pattern) : Bool :=
  match lhs, rhs with
  | .collection k .., .collection j .. =>
    k != j || (carrierHead left == carrierHead right && preferred base scope marked (carrierHead left))
  | _, _ => true

def admitsLiteral (base : LanguageDef.Source) (scope : Option (List String)) (k : CollType) : TypeExpr → Bool
  | .collection j _ => k == j
  | .base name => base.terms.any fun op =>
      scope.all (·.contains op.label) && op.category == name && CollectionViews.kind op == some k
  | _ => false

/-- A literal on one side checks against the sort provided by the
other side when it admits this notation. Corresponding literals share
the chosen operation. Explicit applications keep their own sorts. -/
def endpointsFit (base : LanguageDef.Source) (scope : Option (List String))
    (lhs rhs left right : Pattern) (input output : TypeExpr) : Bool :=
  match rhs with
  | .collection k .. =>
    let paired := match lhs with
      | .collection j .. => j == k
      | _ => false
    if paired then input == output && carrierHead left == carrierHead right
    else !admitsLiteral base scope k input || input == output
  | _ => match lhs with
    | .collection k .. => !admitsLiteral base scope k output || input == output
    | _ => true

def resultFits (base : LanguageDef.Source) (scope : Option (List String)) (source row : RewriteRule) (f : TypedOccurrences.Formation) : Bool :=
  endpointsFit base scope source.left source.right row.left row.right f.input f.output

def check (o : Offer notationLanguage R) : Decode R.code := do
  unless o.annotations.collections.all (CollectionViews.visible notationLanguage (R.ruleScope o.position)) do
    throw "collection operation is outside the declaration's scope"
  let r ← resolve notationLanguage l (l.rewrites.get o.position) o.annotations.collections
  let written := l.rewrites.get o.position
  unless paired notationLanguage (R.ruleScope o.position) (R.scopes.map (·.marked) |>.getD [])
      written.left written.right r.left r.right do
    throw s!"incompatible collection operations in {r.name}"
  let raw ← form R r o.annotations.extra o.arguments
  let t ← project R raw o.annotations.extra
  let c ← finish R raw t o.exposed
  unless Preserved R raw c do throw s!"the application of {r.name} changes its judgment"
  unless resultFits notationLanguage (R.ruleScope o.position) (l.rewrites.get o.position) c.source c.formation do
    throw s!"incompatible collection endpoints in {r.name}"
  return c

structure Visit where
  offer : Offer notationLanguage R
  result : R.code
  checked : check notationLanguage R offer = .ok result

def sites : TypedOccurrences.Sites l where
  Site := Visit notationLanguage R
  index i := i.offer.position
  rule i := i.result.source
  formation i := i.result.formation

def accept (o : Offer notationLanguage R) : Option (Visit notationLanguage R) :=
  match h : check notationLanguage R o with
  | .error _ => none
  | .ok code => some ⟨o,code,h⟩

theorem accept_iff (o : Offer notationLanguage R) (v : Visit notationLanguage R) :
    accept notationLanguage R o = some v ↔ v.offer = o := by
  constructor
  · intro ok
    unfold accept at ok
    split at ok
    · contradiction
    · cases ok; rfl
  · rintro rfl
    unfold accept
    split <;> rename_i eq <;> rw [v.checked] at eq
    · contradiction
    · cases eq; rfl

variable {notationLanguage R}

theorem Visit.in_scope (v : Visit notationLanguage R) :
    v.offer.annotations.collections.all (CollectionViews.visible notationLanguage (R.ruleScope v.offer.position)) := by
  have ok := v.checked
  simp only [check,bind,Except.bind] at ok
  split at ok
  · assumption
  · contradiction

theorem Visit.result_fits (v : Visit notationLanguage R) :
    resultFits notationLanguage (R.ruleScope v.offer.position) (l.rewrites.get v.offer.position)
      v.result.source v.result.formation := by
  have ok := v.checked
  simp only [check,bind,Except.bind] at ok
  repeat' first | contradiction | split at ok
  cases ok
  assumption

/-- A visit updating a collection does not cross from its carrier to a
structural operand, or between two operations of the same result sort. -/
theorem Visit.literal_update (v : Visit notationLanguage R)
    {k xs ys a b}
    (left : (l.rewrites.get v.offer.position).left = .collection k xs a)
    (right : (l.rewrites.get v.offer.position).right = .collection k ys b) :
    v.result.formation.input = v.result.formation.output ∧
    carrierHead v.result.source.left = carrierHead v.result.source.right := by
  have ok := v.result_fits
  simp only [resultFits,endpointsFit,left,right] at ok
  simpa using ok

theorem Visit.literal_result (v : Visit notationLanguage R)
    {k ys b} (right : (l.rewrites.get v.offer.position).right = .collection k ys b)
    (expected : admitsLiteral notationLanguage (R.ruleScope v.offer.position) k v.result.formation.input) :
    v.result.formation.input = v.result.formation.output := by
  have ok := v.result_fits
  simp only [resultFits,endpointsFit,right] at ok
  split at ok
  · split at ok
    · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
    · simpa [expected] using ok
  · simpa [expected] using ok

theorem Visit.literal_input (v : Visit notationLanguage R)
    {k xs a} (left : (l.rewrites.get v.offer.position).left = .collection k xs a)
    (right : ∀ j ys b, (l.rewrites.get v.offer.position).right ≠ .collection j ys b)
    (expected : admitsLiteral notationLanguage (R.ruleScope v.offer.position) k v.result.formation.output) :
    v.result.formation.input = v.result.formation.output := by
  have ok := v.result_fits
  cases rhs : (l.rewrites.get v.offer.position).right with
  | collection j ys b => exact (right j ys b rhs).elim
  | _ => simp only [resultFits,endpointsFit, rhs, left] at ok; simpa [expected] using ok

theorem Visit.choices (v : Visit notationLanguage R) :
    ∃ raw : R.code,
      resolve notationLanguage l (l.rewrites.get v.offer.position)
        v.offer.annotations.collections = .ok raw.source ∧
      form R raw.source v.offer.annotations.extra v.offer.arguments = .ok raw ∧
      project R raw v.offer.annotations.extra = .ok v.result.source ∧
      finish R raw v.result.source v.offer.exposed = .ok v.result ∧
      Preserved R raw v.result := by
  have ok := v.checked
  simp only [check,bind,Except.bind, v.in_scope, ite_true] at ok
  split at ok
  · contradiction
  · rename_i r read
    split at ok <;> try contradiction
    split at ok
    · contradiction
    · rename_i raw first
      split at ok
      · contradiction
      · rename_i row projection
        split at ok
        · contradiction
        · rename_i result last
          split at ok
          · rename_i retained
            split at ok <;> try contradiction
            have code : result = v.result := Except.ok.inj ok
            subst result
            exact ⟨raw,by rw [(formed R first).1]; exact read,by rw [(formed R first).1]; exact first,
              by rw [(finished R last).1]; exact projection,
              by rw [(finished R last).1]; exact last,retained⟩
          · contradiction

/-- Each resolved instruction carries the actual declaration, the
binding sites and the complete derivation of its formation. -/
structure Reading (base : LanguageDef.Source) (R : TypedOccurrenceReader.Reading l)
    (source : RewriteRule) (c : R.code) (cs : List (CollectionViews.Choice base)) : Prop where
  offered : cs ∈ CollectionViews.choices base (body source)
  checked : ContextualApplications.validOperands c.source
  origin : ∃ (raw : R.code) (δ : TypedSourceContexts.Context) (ts : SortsAt R),
    Resolved base l source raw.source cs ∧ form R raw.source δ ts = .ok raw ∧
    Projected (R := R) raw δ c.source ∧ Preserved R raw c

theorem Visit.reading (v : Visit notationLanguage R) :
    Reading notationLanguage R (l.rewrites.get v.offer.position)
      v.result v.offer.annotations.collections := by
  obtain ⟨raw,sel,first,proj,last,same⟩ := v.choices
  have source := resolved sel
  refine ⟨source.placed.offered,?_,raw,_,_,source,first,projected proj,same⟩
  rcases (finished R last).2.1 with direct | explicit
  · rw [direct]
    exact form_operands R first
  · exact explicit

theorem Visit.inputs (v : Visit notationLanguage R) :
    ∃ raw, resolve notationLanguage l (l.rewrites.get v.offer.position)
      v.offer.annotations.collections = .ok raw ∧
      inputs (visible raw) = inputs v.result.source := by
  obtain ⟨_,sel,_,proj,_⟩ := v.choices
  exact ⟨_,sel,(projected proj).fixed⟩

variable (notationLanguage R)

/-- An ordinal is chosen once. At the selected heads each source
formation determines the scopes of the applications, and each
resolved body is checked in those same declarations. -/
def atLevel (i : Fin l.rewrites.length) (n : Nat) : List (Visit notationLanguage R) :=
  let source := l.rewrites.get i
  (CollectionViews.choicesAt notationLanguage (R.ruleScope i) (body source)).flatMap fun cs =>
    match resolve notationLanguage l source cs with
    | .error _ => []
    | .ok r =>
      (proposals R r n).flatMap fun ctx =>
        (solutions R r ctx n).flatMap fun ts =>
          match form R r ctx ts with
          | .error _ => []
          | .ok raw =>
            match project R raw ctx with
            | .error _ => []
            | .ok t => (targets R raw t n).filterMap fun xs =>
                accept notationLanguage R ⟨i,⟨ctx,cs⟩,ts,xs⟩

theorem eventually (v : Visit notationLanguage R) :
    ∃ n, ∀ m ≥ n, v ∈ atLevel notationLanguage R v.offer.position m := by
  obtain ⟨raw,resolved,first,projected,last,_⟩ := v.choices
  obtain ⟨_,ctx,k,types⟩ := formed R first
  obtain ⟨j,appears⟩ := proposals_eventually R raw.source ctx
  obtain ⟨_,_,u,ready⟩ := finished R last
  refine ⟨max (max j k) u,fun m le => ?_⟩
  simp only [max_le_iff] at le
  obtain ⟨⟨le₁,le₂⟩,le₃⟩ := le
  unfold atLevel
  refine List.mem_flatMap.mpr ⟨_,CollectionViews.mem_choicesAt.mpr ⟨v.reading.offered,v.in_scope⟩,?_⟩
  simp only [resolved]
  refine List.mem_flatMap.mpr ⟨_,appears m le₁,List.mem_flatMap.mpr ⟨_,types m le₂,?_⟩⟩
  simp only [first,projected]
  exact List.mem_filterMap.mpr ⟨_,ready m le₃,(accept_iff ..).mpr rfl⟩

theorem all_visits (vs : List (Visit notationLanguage R)) :
    ∃ n, ∀ m ≥ n, ∀ v ∈ vs, v ∈ atLevel notationLanguage R v.offer.position m := by
  refine SortEnumeration.together (A := Visit notationLanguage R) (P := fun (v : Visit notationLanguage R) m => v ∈ atLevel notationLanguage R v.offer.position m)
    (xs := vs) ?_
  intro v _
  exact eventually notationLanguage R v

#print axioms Visit.in_scope
#print axioms Visit.literal_input
#print axioms Visit.literal_update
#print axioms Visit.literal_result
#print axioms Visit.choices
#print axioms Visit.reading
#print axioms Visit.inputs
#print axioms all_visits

end Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections
