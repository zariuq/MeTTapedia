module

public import Mettapedia.OSLF.MeTTaIL.Engine
public import Mettapedia.OSLF.MeTTaIL.PremiseScope

/-!
# Table queries and freshness under binders

A table receives the values at the written argument positions. Each
returned field is read at the same position in the reverse direction.
The fields share an assignment, so the first can constrain the second
even when their occurrences use different binder orders.

Only the original, fixed-input interpretation has no frame. A missing
substitution and a substitution leaving its scope are distinct. A free
slot is offered as a pattern. An escape issues no query.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match Engine

/-- The premises the language's evaluator decides. -/
def isBase : Premise → Bool
  | OrderedQueries.Call.source (.input _ _) | OrderedQueries.Call.source (.table _ _) => true
  | _ => false

namespace Frame

/-- The path starts again at the root of each argument. -/
def offer (f : Frame) (bs : Bindings) : Nat → List Pattern → Option (List Pattern)
  | _, [] => some []
  | i, a :: args => do
    let x ← f.instantiate i bs [] f.depth a
    let xs ← offer f bs (i+1) args
    return x :: xs

/-- Repeated uses compare the underlying open terms. Keep the display
names from the actual capture for printing and proof readback. -/
def agrees (v w : Pattern) : Bool := v.eraseBinderMetadata == w.eraseBinderMetadata

theorem agrees_iff {v w : Pattern} : agrees v w ↔ Pattern.AlphaEquiv v w := by
  simp only [agrees,beq_iff_eq,Pattern.AlphaEquiv]

/-- At each occurrence in a tuple field, check an already assigned
value in the forward direction. Only a genuinely new binding needs an
inverse. A diagonal such as F(x,x) is legal as soon as F is known. -/
def compareAt (f : Frame) (bs : Bindings) (i : Nat) : OccurrenceReading :=
  fun x path d actual =>
    match bs.lookup x with
    | some held => do
      let expected ← (f.sending bs i x path d).act held
      if agrees expected actual then some held else none
    | none => (f.backward i x path d).act actual

def receive (f : Frame) (bs : Bindings) (i : Nat) (a value : Pattern) : List Bindings :=
  match a with
  | .fvar x =>
    match bs.lookup x with
    | some v => if ((f.sending bs i x [] f.depth).act v).any (agrees value) then [[]] else []
    | none => f.readback i f.depth a value
  | _ => matchPatternReading agrees (f.compareAt bs i) [] f.depth a value

def readFields (f : Frame) (seed : Bindings) :
    Nat → List Pattern → List Pattern → List Bindings
  | _, [], [] => [[]]
  | i, arg :: args, value :: values =>
    (f.receive seed i arg value).flatMap fun first =>
      match mergeBindings seed first with
      | none => []
      | some current =>
        (f.readFields current (i+1) args values).filterMap fun later => mergeBindings first later
  | _, _, _ => []
termination_by _ args _ => args.length

end Frame

namespace Guard

def offer : Option Frame → Bindings → List Pattern → Option (List Pattern)
  | none, bs, args => some (args.map (applyBindings bs))
  | some f, bs, args => f.offer bs 0 args

def accept : Option Frame → Bindings → List Pattern → List Pattern → List Bindings
  | none => matchRelationArgs
  | some f => fun seed => f.readFields seed 0

def provided (scope : Option Frame) (env : RelationEnv) (lang : LanguageDef.Source)
    (bs : Bindings) (rel : String) (args : List Pattern) : List (List Pattern) :=
  match offer scope bs args with
  | none => []
  | some request => builtinRelationTuples lang rel request ++ env.tuples rel request

def query (scope : Option Frame) (env : RelationEnv) (lang : LanguageDef.Source)
    (bs : Bindings) (rel : String) (args : List Pattern) : List Bindings :=
  (provided scope env lang bs rel args).flatMap fun tuple =>
    (accept scope bs args tuple).filterMap (mergeBindings bs)

/- A support observation supplies the locally written prefix of a
telescope, then opens the rest with fresh bound parameters. Each
variable owns a block. Repeated occurrences reuse that same block.
The formal arguments of a capture are numbered innermost first. -/
namespace Support

abbrev Layout := List (String × Nat)
abbrev Place := String × List Nat × Nat

def total (layout : Layout) := (layout.map Prod.snd).sum

def offset (layout : Layout) (x : String) := total (layout.takeWhile (·.1 != x))

def slot (width start depth i : Nat) : Nat :=
  if i < width - depth then depth + start + i else depth + i - width

def arguments (layout : Layout) (x : String) (depth : Nat) : List Pattern :=
  let width := (layout.lookup x).getD 0
  (List.range width).map fun i => .bvar (slot width (offset layout x) depth i)

theorem fits {slots : Layout} {x : String} {w : Nat} (found : slots.lookup x = some w) :
    offset slots x + w ≤ total slots := by
  induction slots with
  | nil => contradiction
  | cons pair slots ih =>
    obtain ⟨y,d⟩ := pair
    by_cases same : x = y
    · subst y
      simp [List.lookup] at found
      simp [offset,total,found]
    · have old : slots.lookup x = some w := by simpa [List.lookup,beq_eq_false_iff_ne.mpr same] using found
      have prior := ih old
      simp [offset,total,Ne.symm same] at prior ⊢
      omega

theorem slot_lt {i w : Nat} (h : i < w) (start depth : Nat) :
    slot w start depth i < depth + start + w := by
  unfold slot
  split <;> omega

/-- Prefix application exposes exactly the parameters beyond the
binders in the subject. Rank counts from the outermost binder. -/
theorem exposed {i w rank : Nat} (atRank : i + 1 + rank = w) (start depth : Nat) :
    depth ≤ slot w start depth i ↔ depth ≤ rank := by
  unfold slot
  split <;> omega

theorem distinct {i j w : Nat} (hi : i < w) (hj : j < w) (start depth : Nat) :
    slot w start depth i = slot w start depth j ↔ i = j := by
  unfold slot
  split <;> split <;> omega

theorem arguments_scoped {slots : Layout} {x : String} {w : Nat}
    (found : slots.lookup x = some w) (depth : Nat) :
    ∀ p ∈ arguments slots x depth, p.isGroundAt (depth + total slots) := by
  intro p h
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
  have within := slot_lt (List.mem_range.mp mem) (offset slots x) depth
  have space := fits found
  simp [Pattern.isGroundAt,found] at within ⊢
  omega

def positions (site : RulePatternSite) (p : Pattern) : List Place :=
  (CaptureBindingSpec.spineOccurrences (fun _ => 0) site [] 0 p).map fun occ =>
    (occ.occurrence.name,occ.occurrence.path,occ.depth)

def supplied (spec : RuleBindingSpec) (site : RulePatternSite) (x : String) (path : List Nat) :=
  spec.occurrences.any fun o => o.site == site && o.name == x && o.path == path

def layout (a : Address) (vars : List String) : Layout :=
  a.spec.dependencies.filterMap fun (x,ds) =>
    if vars.contains x && !a.locals.contains x then some (x,ds.length) else none

/-- Only previously unaddressed occurrences receive implicit arguments.
A written application retains all its arguments, weakened under the new
block below the local binders surrounding the occurrence. -/
def extend (a : Address) (slots : Layout) (ps : List Place) (extension : Nat) : Address :=
  let site := RulePatternSite.premise a.index a.nested 0
  let given := a.spec.occurrences.map fun o =>
    if o.site == site then
      let d := ((ps.find? fun p => p.1 == o.name && p.2.1 == o.path).map fun p => p.2.2).getD 0
      {o with arguments := o.arguments.map (Substitution.liftBVars d extension)}
    else o
  let extra := ps.filterMap fun (x,path,d) =>
    if (slots.lookup x).isSome && !supplied a.spec site x path then
      some (MetavariableOccurrence.mk x site path (arguments slots x d))
    else none
  {a with spec := {a.spec with occurrences := given ++ extra}}

/-- Under the ordinary capture convention a common extension suffices.
Only the depth of a variable used by this subject matters. -/
def capture (sites : Pattern) (vars : List String) : Nat :=
  vars.foldr (fun x n => max ((captureDepth x 0 sites).getD 0) n) 0

theorem capture_le {t : Pattern} {xs : List String} {i : Nat} :
    capture t xs ≤ i ↔ ∀ x ∈ xs, (captureDepth x 0 t).getD 0 ≤ i := by
  induction xs with
  | nil => simp [capture]
  | cons x xs ih =>
    change max _ (capture t xs) ≤ i ↔ _
    simp [max_le_iff,ih]

theorem capture_congr {u v : Pattern} {xs ys : List String}
    (slots : ∀ x, captureDepth x 0 u = captureDepth x 0 v)
    (vars : ∀ x, x ∈ xs ↔ x ∈ ys) : capture u xs = capture v ys := by
  apply Nat.le_antisymm
  · exact capture_le.mpr fun x h => by
      rw [slots x]
      exact capture_le.mp (Nat.le_refl _) x ((vars x).mp h)
  · exact capture_le.mpr fun x h => by
      rw [← slots x]
      exact capture_le.mp (Nat.le_refl _) x ((vars x).mpr h)

def prepare (f : Frame) (p : Pattern) : Nat × Frame :=
  match f.address with
  | none => (capture f.sites p.freeFvarNames - f.depth, f)
  | some a =>
    let slots := layout a p.freeFvarNames
    let ps := positions (.premise a.index a.nested 0) p
    let vars := p.freeFvarNames.filter fun x => (slots.lookup x).isNone
    let extra := capture f.sites vars - f.depth
    let extension := total slots + extra
    (extension, {f with address := some (extend a slots ps extension)})

def read (f : Frame) (bs : Bindings) (p : Pattern) : Nat → Option Pattern
  | 0 => f.instantiate 0 bs [] f.depth p
  | n+1 => (f.instantiate 0 bs [] (f.depth + (n+1))
      (Substitution.liftBVars 0 (n+1) p)).map (.multiLambda (n+1) [])

end Support

def subject : Option Frame → Bindings → Pattern → Option Pattern
  | none, bs, p => some (applyBindings bs p)
  | some f, bs, p =>
    let (n,g) := Support.prepare f p
    Support.read g bs p n

/-- A negative occurrence test is a weakening test. A surrounding
binder can be omitted exactly when the body comes from the smaller
scope by weakening past this position. -/
def independent (t : Pattern) : Pattern → Bool
  | .fvar x => Substitution.checkFreshness ⟨x,t⟩
  | .bvar i => (Substitution.lowerBVars? i 1 t).isSome
  | _ => false

theorem independent_iff (t : Pattern) (i : Nat) :
    independent t (.bvar i) ↔ ∃ s, Substitution.liftBVars i 1 s = t := by
  simp only [independent,Option.isSome_iff_exists,Substitution.lowerBVars?_eq_some_iff]

/-- Read the name and the inspected term at the same place. Literal
free names cannot be confused with locally bound variables. -/
def nameAt : Option Frame → Bindings → String → Option Pattern
  | none,bs,x => (resolveFreshVarName bs x).map Pattern.fvar
  | some f,bs,x =>
    match bs.lookup x with
    | none => some (.fvar x)
    | some t => moveBVars ((captureDepth x 0 f.sites).getD 0) f.depth t

/-- Source observation for the name test, with both operands read at
the same depth. The issued reader below uses the input-only operation. -/
def fresh (scope : Option Frame) (bs : Bindings) (condition : FreshnessCondition) : List Bindings :=
  match subject scope bs condition.term, nameAt scope bs condition.varName with
  | some value, some x => if independent value x then [bs] else []
  | _, _ => []

#print axioms independent_iff

def runCall (scope : Option Frame) (env : RelationEnv) (lang : LanguageDef.Source) (bs : Bindings) :
    OrderedQueries.Call → List Bindings
  | .input name term => fresh scope bs ⟨name,term⟩
  | .table label args => query scope env lang bs label args

theorem input_observation (scope : Option Frame) (env : RelationEnv) (lang : LanguageDef.Source)
    (bs : Bindings) (c : FreshnessCondition) :
    runCall scope env lang bs (.input c.varName c.term) =
      OrderedQueries.Call.filter bs (subject scope bs c.term) (nameAt scope bs c.varName) independent := by
  simp only [runCall, fresh]
  cases subject scope bs c.term <;> cases nameAt scope bs c.varName <;> rfl

def observe (scope : Option Frame) (env : RelationEnv) (lang : LanguageDef.Source) (bs : Bindings) :
    Premise → List Bindings :=
  match scope with
  | none => premiseStepWithEnv env lang bs
  | some f => fun p =>
    ((OrderedQueries.Call.ofSource? p).map (runCall (some f) env lang bs)).getD []

theorem read_query (scope : Option Frame) (env : RelationEnv) (lang : LanguageDef.Source)
    (bs : Bindings) (name : String) (args : List Pattern) :
    observe scope env lang bs (.relationQuery name args) = query scope env lang bs name args := by
  cases scope <;> rfl

theorem read_fresh (scope : Option Frame) (env : RelationEnv) (lang : LanguageDef.Source)
    (bs : Bindings) (condition : FreshnessCondition) :
    observe scope env lang bs (.freshness condition) = fresh scope bs condition := by
  cases scope with
  | some => rfl
  | none =>
    simp only [observe, premiseStepWithEnv, Engine.runCall, fresh, subject, nameAt]
    cases resolveFreshVarName bs condition.varName <;> rfl

/-- The issued query sees the same binding frame as its source.
The order and multiplicity of table answers are preserved. -/
theorem runCall_issued (scope : Option Frame) (env : RelationEnv) (lang : LanguageDef.Source)
    (bs : Bindings) {k : Nat} {p : Premise} (safe : OrderedQueries.avoids k p)
    {q : OrderedQueries.Call} (issued : (OrderedQueries.Condition.issue k p).query? k = some q) :
    runCall scope env lang bs q = observe scope env lang bs p := by
  rw [OrderedQueries.Condition.query_issue safe] at issued
  cases p <;> cases issued
  · exact (read_fresh ..).symm
  · exact (read_query ..).symm

theorem provided_mono {scope : Option Frame} {env other : RelationEnv} {l m : LanguageDef.Source}
    (bigger : ∀ name input, env.tuples name input ⊆ other.tuples name input)
    (bs : Bindings) (name : String) (args : List Pattern) :
    provided scope env l bs name args ⊆ provided scope other m bs name args := by
  unfold provided
  cases offer scope bs args with
  | none => exact List.Subset.refl _
  | some input =>
    intro tuple read
    exact List.mem_append.mpr ((List.mem_append.mp read).imp id (fun m => bigger name input m))

theorem observe_mono {scope : Option Frame} {env other : RelationEnv} {l m : LanguageDef.Source}
    (bigger : ∀ name input, env.tuples name input ⊆ other.tuples name input)
    {bs : Bindings} {p : Premise} (base : isBase p = true) :
    observe scope env l bs p ⊆ observe scope other m bs p := by
  cases p with
  | freshness c => rw [read_fresh, read_fresh]
  | relationQuery name args =>
    rw [read_query,read_query]
    intro out valid
    obtain ⟨tuple,read,matched⟩ := List.mem_flatMap.mp valid
    exact List.mem_flatMap.mpr ⟨tuple,provided_mono bigger _ _ _ read,matched⟩
  | _ => cases base

end Guard

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
