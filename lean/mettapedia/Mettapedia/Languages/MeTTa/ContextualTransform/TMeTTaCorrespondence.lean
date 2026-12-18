module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaPresentation
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaWorlds

/-!
# Invocation at an arbitrary contextual solution

The scoped compiler sees a relation of three columns. At a solution
the columns are the head, occurrence and body of each visible clause.
The relation has no access to the request. The rule itself performs
the selection. Comparing at all later frames retains open terms and
the constraints on the caller's names.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Presentation

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage
open Interface.Frames (Frame)

namespace Quotation

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef
local notation "Tree" => SignatureIndexedABT.Term

variable {H : Type} (name : H ↪ String)

mutual
def term : Tree H → Pattern
  | .idx n => .bvar n
  | .node h args => .apply (name h) (fields args)
def fields : Fields H → List Pattern
  | .nil => []
  | .cons n body rest => .multiLambda n [] (term body) :: fields rest
end

mutual
theorem faithful : ∀ a b, Pattern.AlphaEquiv (term name a) (term name b) → a = b
  | .idx _, .idx _, h => congrArg _ (Pattern.bvar.inj h)
  | .idx _, .node .., h => by cases h
  | .node .., .idx _, h => by cases h
  | .node f xs, .node g ys, h => by
    obtain ⟨eq, same⟩ := Pattern.apply.inj h
    exact congrArg₂ _ (name.injective eq) (faithful_fields xs ys same)
theorem faithful_fields : ∀ xs ys, Pattern.eraseBinderMetadataList (fields name xs) =
    Pattern.eraseBinderMetadataList (fields name ys) → xs = ys
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h => by cases h
  | .cons .., .nil, h => by cases h
  | .cons n a xs, .cons m b ys, h => by
    have ⟨first, last⟩ := List.cons.inj h
    have ⟨depth, _, same⟩ := Pattern.multiLambda.inj first
    change n = m at depth
    subst m
    exact congrArg₂ _ (faithful a b same) (faithful_fields xs ys last)
end

end Quotation

variable {S : Signature} {κ : Keys S} {Γ : Ctx S} {s : S.Srt} {ι : Type}
  {B : Frame S} (name : CommonABT.Head (signature S B.arity) ↪ String)
  (site : ι ↪ String) (σ : Assignment (fam κ) B.arity)

def quoteAt (t : Data κ Γ s) : Pattern :=
  Quotation.term name (CommonABT.lower (instantiate σ t))

theorem alpha_iff (t u : Data κ Γ s) :
    Pattern.AlphaEquiv (quoteAt name σ t) (quoteAt name σ u) ↔ instantiate σ t = instantiate σ u := by
  constructor
  · intro eq
    exact CommonABT.lower_injective _ _ (Quotation.faithful name _ _ eq)
  · intro eq
    unfold quoteAt
    rw [eq]
    rfl

variable (n : Nat) (ids : List ι) (rules : ι → Invocation.Definition κ Γ s)

def key (i : ι) : Pattern := .apply (site i) []

def entry (i : ι) : Entry :=
  let c := (rules i).opened n
  Entry.mk (quoteAt name σ c.lhs) (key site i) (quoteAt name σ c.rhs)

def table : List Entry := ids.map (entry name site σ n rules)

variable (a : Data κ Γ s) (select : Nat → Bool)

/-- Every generated firing is accounted for, including the identity in
the premise proof. Two equal clauses at distinct sites stay distinct. -/
theorem generated_iff (w : Witness) (t : Pattern) :
    ScopedContexts.fires .presentation select
      (ScopedContexts.compile (visible (table name site σ n ids rules)) language)
      (call (quoteAt name σ a)) w t ↔
    ∃ i ∈ ids, instantiate σ ((rules i).opened n).lhs = instantiate σ a ∧
      w = witness (quoteAt name σ a) (key site i) (quoteAt name σ ((rules i).opened n).rhs) ∧
      t = enter (key site i) (quoteAt name σ ((rules i).opened n).rhs) := by
  rw [fires_iff]
  simp only [table, List.mem_map, exists_exists_and_eq_and, entry, alpha_iff]

/- At each input assignment, preserve the complete sequence of
requests that can enter a body. This statement also counts duplicates. -/
open Classical in
theorem generated_replies :
    replies (table name site σ n ids rules) (quoteAt name σ a) =
      (ids.filter fun i => decide (instantiate σ ((rules i).opened n).lhs = instantiate σ a)).map
        fun i => reply (quoteAt name σ a) (key site i) (quoteAt name σ ((rules i).opened n).rhs) := by
  rw [replies_eq]
  unfold table
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    simp only [ReferenceStep.Frame.agrees_iff, entry, alpha_iff, decide_eq_true_eq]
    split <;> simp only [List.map_cons, ih]

theorem site_injective {i j : ι} {b c : Pattern}
    (h : enter (key site i) b = enter (key site j) c) : i = j ∧ b = c := by
  simpa [enter, key] using h

/-- Route through the authored rule and the shared scoped compiler, or
take the application and read the selected equation directly. Both give
the same residual constraints on the caller and the same activated body. -/
theorem correspondence [DecidableEq ι] (N : Hosting.Nodes S Γ s)
    (K : List (Constraint κ Γ s)) (i : ι) (value : Pattern) :
    (Models σ K ∧ ∃ proof, ScopedContexts.fires .presentation select
       (ScopedContexts.compile (visible (table name site σ n ids rules)) language)
       (call (quoteAt name σ a)) proof (enter (key site i) value)) ↔
      let F := Invocation.family κ
      let start := Invocation.prepared N K a n ids rules
      let u := Invocation.useAt N (F := F) i
      let out := u.result (Interface.Frames.contextual S) start
      i ∈ ids ∧ ∃ (point : Assignment (RuleSyntax.Contextual.extend S F
            (Invocation.parameters Γ s)).arity B.arity)
          (t : Invocation.Subject Γ s B),
        Assignment.compose point (RuleSyntax.Contextual.weakenNames S F
          (Invocation.parameters Γ s)) = σ ∧
        (Interface.Frames.contextual S).Models point out.knowledge ∧
        instantiateObservation point (out.label Invocation.Port.body) =
          observe (Hosting.evalN N t) ∧
        Quotation.term name (CommonABT.lower t) = value := by
  let old := NativeQuery.MatchKernel.observedStore K
  let lhs := fun j => ((rules j).opened n).lhs
  let rhs := fun j => ((rules j).opened n).rhs
  have law (t : Invocation.Subject Γ s B) := Invocation.models N (F := Invocation.family κ)
    old a ids.toFinset lhs rhs i (B := B) σ (observe (Hosting.evalN N t))
  have prior := NativeQuery.MatchKernel.observed_models (future := B) σ K
  constructor
  · rintro ⟨solves, proof, generated⟩
    obtain ⟨j, mem, unifies, _, equal⟩ := (generated_iff ..).mp generated
    obtain ⟨rfl, rfl⟩ := site_injective site equal
    obtain ⟨point, projection, known, made⟩ := (law (instantiate σ (rhs i))).mp
      ⟨prior.mpr solves, unifies, rfl⟩
    exact ⟨mem, point, _, projection, known, made, rfl⟩
  · rintro ⟨mem, point, t, projection, known, made, rfl⟩
    obtain ⟨solves, unifies, result⟩ := (law t).mpr ⟨point, projection, known, made⟩
    have same := Hosting.vec1_inj (N.args_eq (observe_injective result))
    refine ⟨prior.mp solves, _, (generated_iff ..).mpr ⟨i, mem, unifies, rfl, ?_⟩⟩
    rw [← same]
    rfl

section Paths

/-- Each call may see a different environment, even with the same preceding
sequence of selected sites. The entry view discriminates intervening edits. -/
structure Visit (κ : Keys S) (Γ : Ctx S) (s : S.Srt) (ι : Type) where
  visible : List ι
  definition : ι → Invocation.Definition κ Γ s
  chosen : ι

abbrev PathOf (κ : Keys S) (Γ : Ctx S) (s : S.Srt) (ι : Type) := List (Visit κ Γ s ι)

/-- Direct symbolic execution collects constraints. One opening serves
both sides of a definition and each recursive use advances the scope. -/
def accumulate : Nat → List (Constraint κ Γ s) → Data κ Γ s → PathOf κ Γ s ι →
    List (Constraint κ Γ s) × Data κ Γ s
  | _, K, t, [] => (K,t)
  | scope, K, t, v :: vs =>
    let e := v.definition v.chosen
    accumulate (scope + 1) (Invocation.residual K t scope e) (e.opened scope).rhs vs

/-- On the compiled side only a generated reply supplies the next
subject. No source body or solution is guessed by the continuation. -/
def follows : Nat → Pattern → PathOf κ Γ s ι → Pattern → Prop
  | _, q, [], value => value = q
  | scope, q, v :: vs, value =>
    ∃ (proof : Witness) (b : Pattern),
      ScopedContexts.fires .presentation select
        (ScopedContexts.compile (visible (table name site σ scope v.visible v.definition)) language)
        (call q) proof (enter (key site v.chosen) b) ∧
      follows (scope+1) b vs value

/-- A single caller assignment must satisfy every open call on the path.
In particular successive uses of a captured name cannot silently choose
incompatible values. Private names have separate openings. -/
theorem path_iff (vs : PathOf κ Γ s ι) (K : List (Constraint κ Γ s)) (value : Pattern) :
    (Models σ K ∧ follows name site σ select n (quoteAt name σ a) vs value) ↔
      (∀ v ∈ vs, v.chosen ∈ v.visible) ∧ Models σ (accumulate n K a vs).1 ∧
        value = quoteAt name σ (accumulate n K a vs).2 := by
  induction vs generalizing n K a with
  | nil => simp [accumulate, follows]
  | cons v vs ih =>
    let e := v.definition v.chosen
    have later := ih (n+1) (e.opened n).rhs (Invocation.residual K a n e)
    rw [follows, accumulate, List.forall_mem_cons]
    constructor
    · rintro ⟨solves, proof, b, step, rest⟩
      obtain ⟨j, mem, unifies, _, same⟩ := (generated_iff ..).mp step
      obtain ⟨eq, rfl⟩ := site_injective site same
      subst j
      have model : Models σ (Invocation.residual K a n e) :=
        (models_append ..).mpr ⟨solves, (models_singleton ..).mpr unifies⟩
      obtain ⟨visibleLater, done⟩ := later.mp ⟨model, rest⟩
      exact ⟨⟨mem, visibleLater⟩, done⟩
    · rintro ⟨⟨mem, visibleLater⟩, done⟩
      obtain ⟨model, rest⟩ := later.mpr ⟨visibleLater, done⟩
      obtain ⟨old, solved⟩ := (models_append ..).mp model
      refine ⟨old, _, _, (generated_iff ..).mpr ⟨v.chosen, mem,
        (models_singleton ..).mp solved, rfl, rfl⟩, rest⟩

end Paths
section Spaces

open Mettapedia.Machines.Cursor.StampedSnapshots (atTime)
open Interpretation (Environment)

variable {R D : Type} (address : R × Nat ↪ String)
local notation "Clause" => Invocation.Definition κ Γ s
local notation "Knowledge" => List (Constraint κ Γ s)

def atHead (env : Environment R Clause D Knowledge) (head : String) : List Entry :=
  (env.lookup head).entries.map fun (id, defn) =>
    entry name address σ n (fun _ => defn) id

variable (world : Interpretation.World R (Invocation.Definition κ Γ s) D (List (Constraint κ Γ s))) (head : String)

/-- The reader must have reached this member and this exact slot.
An equal replacement in a later revision has a different identity. -/
theorem occurrence_iff (r : R) (slot : Nat) (e : Clause) :
    ((r,slot),e) ∈ (world.current.lookup head).entries ↔
      r ∈ world.context.visible head ∧ slot < (world.spaces r).next ∧
        atTime (world.spaces r) (world.spaces r).clock slot = some (slot,e) := by
  change ((r,slot),e) ∈ (world.context.visible head).flatMap (fun j =>
    (Query.Versioned.liveRows (world.spaces j)).map fun (pair : Nat × Clause) => ((j,pair.1),pair.2)) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, seen, found⟩
    obtain ⟨⟨k,c⟩, mem, eq⟩ := List.mem_map.mp found
    cases eq
    exact ⟨seen, (Query.Versioned.mem_liveRows ..).mp mem⟩
  · rintro ⟨seen, valid⟩
    exact ⟨r, seen, List.mem_map.mpr ⟨(slot,e), (Query.Versioned.mem_liveRows ..).mpr valid, rfl⟩⟩

/-- The selected region and stable slot come from the live space.
The acquired guard must be solved jointly with both stores before
the body can be observed at the caller's assignment. -/
theorem live_iff (caller : Knowledge) (r : R) (slot : Nat) (value : Pattern) :
    (Models σ (caller ++ world.context.knowledge) ∧
      ∃ proof, ScopedContexts.fires .presentation select
        (ScopedContexts.compile (visible (atHead name σ n address world.current head)) language)
        (call (quoteAt name σ a)) proof (enter (key address (r,slot)) value)) ↔
    r ∈ world.context.visible head ∧ slot < (world.spaces r).next ∧
    ∃ e : Clause,
      atTime (world.spaces r) (world.spaces r).clock slot = some (slot,e) ∧
      Models σ (Invocation.residual (caller ++ world.context.knowledge) a n e) ∧
      value = quoteAt name σ (e.opened n).rhs := by
  constructor
  · rintro ⟨old, proof, hit⟩
    obtain ⟨row, mem, agrees, _, eq⟩ := (fires_iff ..).mp hit
    obtain ⟨⟨id, e⟩, found, rfl⟩ := List.mem_map.mp mem
    obtain ⟨rfl, val⟩ := site_injective address eq
    obtain ⟨seen, time, stable⟩ := (occurrence_iff world head r slot e).mp found
    exact ⟨seen, time, e, stable, (models_append ..).mpr ⟨old,
      (models_singleton ..).mpr ((alpha_iff ..).mp agrees)⟩, val⟩
  · rintro ⟨seen, time, e, stable, solves, rfl⟩
    obtain ⟨old, fits⟩ := (models_append ..).mp solves
    have mem := (occurrence_iff world head r slot e).mpr ⟨seen, time, stable⟩
    refine ⟨old, _, (fires_iff ..).mpr ⟨entry name address σ n (fun _ => e) (r,slot),
      List.mem_map.mpr ⟨_, mem, rfl⟩, ?_, rfl, rfl⟩⟩
    exact (alpha_iff name σ (e.opened n).lhs a).mpr ((models_singleton ..).mp fits)

end Spaces

namespace Dispatch

open Collection Transitions
open SourceLanguage.Elaboration (MOp)

/-- A possible match can always be witnessed without new unknowns in
the atom signature. This is an existence test only. Use `path_iff`
for the actual residual substitution, including open answers. -/
abbrev closed : Frame RuntimeSig := ⟨Empty, Empty.elim⟩

theorem satisfiable (K : Knowledge) :
    Solvable K ↔ ∃ σ : Assignment (fam keys) closed.arity, Models σ K := by
  constructor
  · rintro ⟨V, d, σ, solves⟩
    let close : Assignment d closed.arity := fun _ => runtimeSymbol "()"
    refine ⟨Assignment.compose close σ, ?_⟩
    intro e mem
    rw [Assignment.instantiate_compose, Assignment.instantiate_compose, solves e mem]
  · rintro ⟨σ, solves⟩
    exact ⟨_, _, σ, solves⟩

/-- Injective constructor names exist also for the open-ended MeTTa
vocabulary. No finiteness of the set of possible symbols is required. -/
noncomputable def names : CommonABT.Head (signature RuntimeSig closed.arity) ↪ String := by
  letI : Encodable String := Encodable.ofInj (fun x : String => x.toList.map Char.toNat)
    ((List.map_injective_iff.mpr (fun _ _ h => Char.toNat_inj.mp h)).comp
      (fun _ _ h => String.toList_injective h))
  let encode : CommonABT.Head (signature RuntimeSig closed.arity) →
      ((String ⊕ Int ⊕ Nat ⊕ Nat) ⊕ Nat) ⊕ Empty :=
    fun ⟨(), op⟩ => Sum.map (Sum.map MOp.code Operator.key) Operator.key op
  have inj : Function.Injective encode := by
    rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ h
    have same : x = y :=
      ((MOp.code_injective.sumMap Operator.key_injective).sumMap Operator.key_injective) h
    cases same
    rfl
  exact ⟨fun h => Nat.repr (Encodable.encode (encode h)),
    fun _ _ h => inj (Encodable.encode_injective (Nat.repr_injective h))⟩

def position (k : Nat) : Fin k ↪ String :=
  ⟨fun i => Nat.repr i.val, fun _ _ h => Fin.ext (Nat.repr_injective h)⟩

variable {T : Type} (p : Program keys [] () T) (world : Store) (K : Knowledge) (arg : Datum)

/-- The selected position points into the entered program. Bodies are
continuations in that program, so each position can serve as its own address. -/
def clause (i : Fin p.equations.length) : Invocation.Definition keys [] () :=
  ⟨⟨(p.equations.get i).site, (p.equations.get i).lhs, token i.val⟩, fun _ => false⟩

def generated (select : Nat → Bool) (i : Fin p.equations.length) : Prop :=
  ∃ (θ : Assignment (fam keys) closed.arity) (w : Witness) (value : Pattern),
    Models θ K ∧
    ScopedContexts.fires .presentation select
      (ScopedContexts.compile (visible (table names (position _) θ world.scope
        (List.finRange _) (clause p))) language)
      (call (quoteAt names θ arg)) w (enter (key (position _) i) value)

theorem selectable_iff (select : Nat → Bool) (i : Fin p.equations.length) :
    selectable p world K arg i ↔ generated p world K arg select i := by
  unfold selectable
  rw [Invocation.read_iff, satisfiable]
  simp only [Finset.mem_univ, true_and]
  have head (j : Fin p.equations.length) :
      ((clause p j).opened world.scope).lhs =
        instantiate (copyAt keys world.scope) (p.equations.get j).lhs := by
    simp [Invocation.Definition.opened, Invocation.opening, clause, Elaboration.Clause.map, copyAt]
  constructor
  · rintro ⟨θ, ok⟩
    obtain ⟨old, test⟩ := (models_append ..).mp ok
    refine ⟨θ, _, _, old, (generated_iff ..).mpr ⟨i, List.mem_finRange i, ?_, rfl, rfl⟩⟩
    rw [head]
    exact (models_singleton ..).mp test
  · rintro ⟨θ, w, value, old, found⟩
    obtain ⟨j, _, eq, _, same⟩ := (generated_iff ..).mp found
    obtain ⟨rfl, _⟩ := site_injective _ same
    rw [head] at eq
    exact ⟨θ, (models_append ..).mpr ⟨old, (models_singleton ..).mpr eq⟩⟩

/-- A generated admission starts the whole candidate family. Negative
dispatch here means mathematical absence. The scheduler separately
requires the search to have finished before accepting that absence. -/
theorem dispatch_iff (select : Nat → Bool) (fs : List (SourceLanguage.Frame keys [] () T))
    (ps : List (Datum × Comp keys [] () T)) (dest : Store) (out : Multiset (Alternative T)) :
    dispatch p world K fs ps arg dest out ↔
      ((∃ i, generated p world K arg select i) ∧
        emit world.fresh (alternatives p world K fs ps arg) dest out) ∨
      ((¬ ∃ i, generated p world K arg select i) ∧
        Transitions.resume world K (.value arg) fs ps dest out) := by
  unfold dispatch
  rw [show (∃ i, selectable p world K arg i) ↔ ∃ i, generated p world K arg select i
    from exists_congr (selectable_iff p world K arg select)]

/-- No generated body and a ready caller are equivalent to having
refuted every candidate. A bounded search that has only failed to
produce a body cannot return the call as inert syntax. -/
theorem fallback_iff {D : Discipline RuntimeSig [] ()} (program : Program keys [] () D.Ty)
    (job : Frontier.Job D) (fuel : Nat) (select : Nat → Bool)
    (focus : job.branch.focus = .eval (.apply arg)) :
    (Frontier.callReady program world job fuel ∧
        ¬ ∃ i, generated program world job.branch.store arg select i) ↔
      ∀ e ∈ program.equations, ∃ proof,
        (Frontier.callCandidate world job arg fuel e).attempt fuel = .refuted proof := by
  rw [← show (∃ i, selectable program world job.branch.store arg i) ↔
      ∃ i, generated program world job.branch.store arg select i
    from exists_congr (selectable_iff program world job.branch.store arg select), some_selectable]
  constructor
  · rintro ⟨ready, absent⟩
    exact Frontier.fallback_refutes_every_candidate program world job fuel arg focus ready
      (fun e mem solved => absent ⟨e, mem, solved⟩)
  · intro refuted
    constructor
    · rw [Frontier.callReady, focus]
      right
      intro e mem
      obtain ⟨proof, decline⟩ := refuted e mem
      rw [decline]
      rfl
    · rintro ⟨e, mem, ok⟩
      obtain ⟨proof, decline⟩ := refuted e mem
      apply (Frontier.callCandidate world job arg fuel e).refutes fuel
        (by rw [decline]; rfl) (by rw [Frontier.settled, decline]; exact Bool.false_ne_true)
      simpa only [Frontier.callCandidate, Frontier.Job.follow_branch, callBranch] using ok

end Dispatch
end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Presentation
