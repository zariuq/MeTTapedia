module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualInformation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualFrameControls
public import Mettapedia.OSLF.Syntax.ContextualFamilyDeclarations
public import Mettapedia.OSLF.Syntax.ContextualSupportSubstitution

/-!
# Local constructor matching in a contextual frame

Inspect the equation *after* applying the current assignment. A constructor
pattern with distinct nullary holes and a closed constructor subject can
be matched by comparing heads and collecting typed subterms. All other
declarations, the assignment resolving the equation and its future instances
may use unrestricted binding syntax.

The observation is structural equality under contextual instantiation. The
result distinguishes leaving the fragment from refuting an equation.

* `specialize_congr` isolates the actual dependencies of a comparison.
* `specialize_instance_iff` characterizes the solutions among the instances
  of any current assignment. For a principal prefix, `specialize_models`
  covers every model of the enlarged problem.
* `dispatch_iff` and `Match.private_iff` handle an independent ambient
  store even when it has no principal answer.
* `conservative_iff`, `private_let` and `shared_tell` concern visibility
  through the earlier substitution, including aliases.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualLocalSpecialization

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open ContextualFrameUnifier
open ContextualInformation (ConservativeOn)

variable {S : Signature} {U V W : Type} {initial : U → MetaArity S}
  {source : V → MetaArity S} {future : W → MetaArity S}
  {sort : S.Srt}

mutual
/-- Test the actual constructor fields and hole declarations reached here. -/
def simple : {Γ : Ctx S} → {s : S.Srt} → Term (signature S source) Γ s → Bool
  | _, _, .var _ => false
  | _, _, .op (.inr (.mk i)) _ => (source i).1.isEmpty
  | _, _, .op (.inl _) fields => simpleArgs fields

def simpleArgs : {as : List (MetaArity S)} → {Γ : Ctx S} →
    Args (signature S source) as Γ → Bool
  | _, _, .nil => true
  | _, _, .cons (bs := bs) head tail => bs.isEmpty && simple head && simpleArgs tail
end

/-- Only fields assigned by the match are returned. Each body has its key's
declared context and sort. -/
abbrev Write (source : V → MetaArity S) :=
  (i : V) × Term (signature S source) (source i).1 (source i).2

def join (left right : Option (List (Write source))) : Option (List (Write source)) := do
  let xs ← left
  let ys ← right
  return xs ++ ys

section Match

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

mutual
/-- Collect candidate writes at corresponding fields. Only `dispatch`
checks that the fields are independent and in the supported fragment. -/
def collect : {Γ : Ctx S} → {s : S.Srt} →
    Term (signature S source) Γ s → Term (signature S source) Γ s → Option (List (Write source))
  | Γ, _, .op (.inr (.mk i)) _, t =>
      if h : (source i).1 = Γ then some [⟨i, h.symm ▸ t⟩] else none
  | _, _, .op (.inl a) ps, .op (.inl b) ts =>
      if h : a = b then collectArgs ps (h.symm ▸ ts) else none
  | _, _, _, _ => none

def collectArgs : {as : List (MetaArity S)} → {Γ : Ctx S} →
    Args (signature S source) as Γ → Args (signature S source) as Γ → Option (List (Write source))
  | _, _, .nil, .nil => some []
  | _, _, .cons p ps, .cons t ts => join (collect p t) (collectArgs ps ts)
end

/-- A candidate solves precisely the equations recorded in the return list.
Record the domain and closedness in the same induction. -/
private def Describes (x : Assignment source future) (keys : List V) (P : Prop) :
    Option (List (Write source)) → Prop
  | none => ¬ P
  | some ws => ws.map Sigma.fst = keys ∧ (∀ w ∈ ws, support w.2 = []) ∧
      (P ↔ ∀ w ∈ ws, x w.1 = instantiate x w.2)

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
private theorem describes_join {x : Assignment source future} {ks ls : List V} {P Q : Prop}
    {left right : Option (List (Write source))}
    (a : Describes x ks P left) (b : Describes x ls Q right) :
    Describes x (ks ++ ls) (P ∧ Q) (join left right) := by
  cases left with
  | none => exact fun pq => a pq.1
  | some xs =>
    cases right with
    | none => exact fun pq => b pq.2
    | some ys =>
      change Describes _ _ _ (some (xs ++ ys))
      simp only [Describes] at a b ⊢
      rw [List.map_append, a.1, b.1, List.forall_mem_append, List.forall_mem_append]
      exact ⟨rfl, ⟨a.2.1, b.2.1⟩, and_congr a.2.2 b.2.2⟩

private theorem empty_spine {T : Signature} {Δ : Ctx T} (empty : Δ = [])
    (args : Args T (Δ.map fun s => ([], s)) Δ) :
    args = selfArgs Δ := by
  subst Δ
  cases args
  rfl

mutual
private theorem describes (x : Assignment source future) :
    ∀ {Γ : Ctx S} {s : S.Srt} (p t : Term (signature S source) Γ s),
      Γ = [] → simple p = true → support t = [] →
      Describes x (support p) (instantiate x p = instantiate x t) (collect p t)
  | _, _, .var _, _, _, hp, _ => by cases hp
  | Γ, _, .op (.inr (.mk i)) args, t, ctx, hp, ht => by
      have empty : (source i).1 = [] := List.isEmpty_iff.mp hp
      have eq : (source i).1 = Γ := empty.trans ctx.symm
      clear ctx
      subst Γ
      have same := empty_spine (T := signature S source) empty args
      subst args
      rw [collect, dite_eq_left rfl]
      change Describes x (support (generator source i))
        (instantiate x (generator source i) = instantiate x t) (some [⟨i, t⟩])
      simp [Describes, support_generator, instantiate_generator, ht]
  | Γ, _, .op (.inl _) _, .var v, ctx, _, _ => by subst Γ; cases v
  | _, _, .op (.inl _) _, .op (.inr (.mk _)) _, _, _, ht => by
      simp [support] at ht
  | _, _, .op (.inl a) ps, .op (.inl b) ts, ctx, hp, ht => by
      rw [collect]
      split_ifs with same
      · subst b
        have heads : instantiate x (.op (.inl a) ps) = instantiate x (.op (.inl a) ts) ↔
            instantiateArgs x ps = instantiateArgs x ts :=
          ⟨fun h => eq_of_heq (Term.op.inj h).2,
           congrArg (Term.op (S := signature S future) (.inl a))⟩
        rw [heads]
        exact describesArgs x ps ts ctx hp ht
      · exact fun h => same (Sum.inl.inj (Term.op.inj h).1)

private theorem describesArgs (x : Assignment source future) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S}
      (ps ts : Args (signature S source) as Γ),
      Γ = [] → simpleArgs ps = true → supportArgs ts = [] →
      Describes x (supportArgs ps) (instantiateArgs x ps = instantiateArgs x ts) (collectArgs ps ts)
  | _, _, .nil, .nil, _, _, _ => by
      simp [collectArgs, Describes, supportArgs]
  | _, _, .cons (bs := bs) p ps, .cons t ts, ctx, hp, ht => by
      simp only [simpleArgs, Bool.and_eq_true, List.isEmpty_iff] at hp
      simp only [supportArgs, List.append_eq_nil_iff] at ht
      have fields : instantiateArgs x (.cons p ps) = instantiateArgs x (.cons t ts) ↔
          instantiate x p = instantiate x t ∧ instantiateArgs x ps = instantiateArgs x ts :=
        ⟨Args.cons.inj, fun h => congrArg₂ Args.cons h.1 h.2⟩
      rw [collectArgs, fields]
      exact describes_join
        (describes x p t (by rw [hp.1.1, ctx]; rfl) hp.1.2 ht.1)
        (describesArgs x ps ts ctx hp.2 ht.2)
end

end Match

/-- A clash has no future model. A deferred equation still needs another
solver case. -/
inductive Result (source : V → MetaArity S) where
  | defer
  | clash
  | matched (writes : List (Write source))

/-- The gate depends only on the two resolved sides. -/
def eligible [DecidableEq V] (p t : Term (signature S source) [] sort) : Bool :=
  simple p && simple t && decide (support p).Nodup && (support t).isEmpty

/-- The comparison has an exact meaning in every future declaration frame. -/
structure Match (p t : Term (signature S source) [] sort) (ws : List (Write source)) : Prop where
  keys : ws.map Sigma.fst = support p
  distinct : (ws.map Sigma.fst).Nodup
  closed : ∀ w ∈ ws, support w.2 = []
  models : ∀ {F : Type} {f : F → MetaArity S} (x : Assignment source f),
    Models x [(p, t)] ↔ ∀ w ∈ ws, x w.1 = instantiate x w.2

/-- In every future model the matched fields have lost all metavariables. -/
theorem Match.closed_image {p t : Term (signature S source) [] sort} {ws : List (Write source)}
    (m : Match p t ws) {x : Assignment source future} (model : Models x [(p, t)])
    {i : V} (written : i ∈ support p) : support (x i) = [] := by
  rw [← m.keys] at written
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp written
  rw [(m.models x).mp model w hw]
  have empty : ∀ i ∈ support (instantiate x w.2), False :=
    bounded_instantiate (fun _ => False) x w.2 (by simp [m.closed w hw])
  cases h : support (instantiate x w.2) with
  | nil => rfl
  | cons i rest => exact (empty i (h.symm ▸ List.mem_cons_self)).elim

section Dispatch

variable [DecidableEq V] [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]
  {p t : Term (signature S source) [] sort} {ws : List (Write source)}

def dispatch (p t : Term (signature S source) [] sort) : Result source :=
  if eligible p t then
    match collect p t with
    | none => .clash
    | some writes => .matched writes
  else .defer

theorem defer_iff (p t : Term (signature S source) [] sort) :
    dispatch p t = .defer ↔ eligible p t = false := by
  unfold dispatch
  cases eligible p t <;> cases collect p t <;> simp

theorem matched (run : dispatch p t = .matched ws) : Match p t ws := by
  unfold dispatch at run
  split at run
  next ok =>
    simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at ok
    cases scan : collect p t with
    | none => rw [scan] at run; contradiction
    | some writes =>
      rw [scan] at run
      cases run
      have spec {F : Type} {f : F → MetaArity S} (x : Assignment source f) :=
        describes x p t rfl ok.1.1.1 ok.2
      have own := spec (generator source)
      rw [scan, Describes] at own
      refine ⟨own.1, own.1.symm ▸ ok.1.2, own.2.1, ?_⟩
      intro F f x
      have exactMatch := spec x
      rw [scan, Describes] at exactMatch
      simpa only [Models, List.forall_mem_singleton] using exactMatch.2.2
  next => contradiction

theorem clash (run : dispatch p t = .clash) : ¬ Solvable [(p, t)] := by
  rintro ⟨F, f, x, model⟩
  unfold dispatch at run
  split at run
  next ok =>
    simp only [eligible, Bool.and_eq_true, List.isEmpty_iff] at ok
    have spec := describes x p t rfl ok.1.1.1 ok.2
    cases scan : collect p t with
    | some writes => rw [scan] at run; contradiction
    | none =>
      rw [scan, Describes] at spec
      exact spec (model (p, t) List.mem_cons_self)
  next => contradiction

end Dispatch

section Assignment

variable [DecidableEq V]

/-- Install the finite answer in a caller's assignment. -/
def extend (x : Assignment source future) : List (Write source) → Assignment source future
  | [] => x
  | w :: rest => Function.update (extend x rest) w.1 (instantiate x w.2)

theorem extend_other (x : Assignment source future) (ws : List (Write source))
    {i : V} (absent : i ∉ ws.map Sigma.fst) : extend x ws i = x i := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map, List.mem_cons, not_or] at absent
    rw [extend, Function.update_of_ne absent.1, ih absent.2]

theorem extend_at (x : Assignment source future) {ws : List (Write source)}
    (distinct : (ws.map Sigma.fst).Nodup) :
    ∀ w ∈ ws, extend x ws w.1 = instantiate x w.2 := by
  induction ws with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map, List.nodup_cons] at distinct
    intro w present
    rcases List.mem_cons.mp present with rfl | later
    · rw [extend, Function.update_self]
    · have ne : w.1 ≠ a.1 := fun same =>
        distinct.1 (List.mem_map.mpr ⟨w, later, same⟩)
      rw [extend, Function.update_of_ne ne, ih distinct.2 w later]

variable {p t : Term (signature S source) [] sort} {ws : List (Write source)}

theorem Match.sound (m : Match p t ws) (x : Assignment source future) :
    Models (extend x ws) [(p, t)] := by
  apply (m.models _).mpr
  intro w hw
  rw [extend_at x m.distinct w hw]
  apply instantiate_congr
  simp [m.closed w hw]

/-- The result is the unique solution extending the untouched portion of
the input assignment, including all its higher-order fields. -/
theorem Match.extension_iff (m : Match p t ws) (x y : Assignment source future) :
    extend x ws = y ↔
      Models y [(p, t)] ∧ ∀ i, i ∉ support p → y i = x i := by
  constructor
  · rintro rfl
    exact ⟨m.sound x, fun i h => extend_other x ws (m.keys.symm ▸ h)⟩
  rintro ⟨model, agree⟩
  funext i
  by_cases present : i ∈ ws.map Sigma.fst
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp present
    rw [extend_at x m.distinct w hw, (m.models y).mp model w hw]
    apply instantiate_congr
    simp [m.closed w hw]
  · exact (extend_other x ws present).trans (agree i (m.keys ▸ present)).symm

theorem Match.fixed (m : Match p t ws) {x : Assignment source future}
    (model : Models x [(p, t)]) : extend x ws = x :=
  (m.extension_iff x x).mpr ⟨model, fun _ _ => rfl⟩

/-- The sparse result denotes a principal contextual substitution. -/
theorem Match.principal (m : Match p t ws) :
    Principal [(p, t)] (extend (generator source) ws) := by
  refine ⟨m.sound _, ?_⟩
  intro F f x model
  refine ⟨x, fun i => ?_⟩
  by_cases present : i ∈ ws.map Sigma.fst
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp present
    rw [extend_at _ m.distinct w hw, instantiate_identity]
    exact (m.models x).mp model w hw
  · rw [extend_other _ _ present, instantiate_generator]

end Assignment

section Ambient

variable {p t : Term (signature S source) [] sort} {ws : List (Write source)}
  {ambient : EquationStore (Term (signature S source) [] sort)}

/-- The old store may contain arbitrary applications and binders. Agreement
outside the hidden set suffices when neither side refers to that set. -/
theorem models_read_only {hidden : List V}
    (apart : ∀ e ∈ ambient, (support e.1 ++ support e.2).Disjoint hidden) :
    VisibleSolutions.ReadsOnly
      (fun x y : Assignment source future => ∀ i, i ∉ hidden → x i = y i)
      (fun x => Models x ambient) := by
  intro x y agree
  apply forall_congr'
  intro e
  apply forall_congr'
  intro member
  have outside := List.disjoint_left.mp (apart e member)
  rw [instantiate_congr x y e.1 (fun i hi => agree i (outside (List.mem_append_left _ hi))),
      instantiate_congr x y e.2 (fun i hi => agree i (outside (List.mem_append_right _ hi)))]

variable [DecidableEq V] [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

/-- On the fragment, a future assignment solves the comparison exactly
when the matcher returns writes which leave that assignment unchanged. -/
theorem dispatch_models_iff (ok : eligible p t = true) (x : Assignment source future) :
    Models x [(p, t)] ↔
      ∃ writes, dispatch p t = .matched writes ∧ extend x writes = x := by
  constructor
  · intro model
    cases run : dispatch p t with
    | defer => exact absurd ((defer_iff _ _).mp run) (by simp [ok])
    | clash => exact absurd (solvable_of_model model) (clash run)
    | matched writes => exact ⟨writes, rfl, (matched run).fixed model⟩
  · rintro ⟨writes, run, fixed⟩
    exact fixed ▸ (matched run).sound x

/-- No solver for the surroundings is needed. A match extends each old
solution and a clash rules out even a solution of the pair alone. -/
theorem dispatch_iff (ok : eligible p t = true)
    (apart : ∀ e ∈ ambient, (support e.1 ++ support e.2).Disjoint (support p)) :
    Solvable (ambient ++ [(p, t)]) ↔
      Solvable ambient ∧ ∃ writes, dispatch p t = .matched writes := by
  constructor
  · rintro ⟨F, f, x, model⟩
    obtain ⟨before, added⟩ := (models_append x _ _).mp model
    obtain ⟨writes, run, _⟩ := (dispatch_models_iff ok x).mp added
    exact ⟨solvable_of_model before, writes, run⟩
  · rintro ⟨⟨F, f, x, model⟩, writes, run⟩
    obtain ⟨added, same⟩ := ((matched run).extension_iff x _).mp rfl
    exact solvable_of_model ((models_append _ _ _).mpr
      ⟨(models_read_only apart _ x same).mpr model, added⟩)

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
/-- Exact let/tell boundary in an independent satisfiable store, even
without a principal answer for it. To witness strict refinement, adjoin
fresh generators to an arbitrary old model and expose one written field. -/
theorem Match.private_iff (m : Match p t ws) (visible : V → Prop)
    (inhabited : Solvable ambient)
    (apart : ∀ e ∈ ambient, (support e.1 ++ support e.2).Disjoint (support p)) :
    ConservativeOn visible ambient (ambient ++ [(p, t)]) ↔
      ∀ i, visible i → i ∉ support p := by
  constructor
  · intro keep i hi written
    obtain ⟨F, f, x, model⟩ := inhabited
    let both := sumDeclarations source f
    let lift : Assignment f both := fun j => generator both (.inr j)
    let old := Assignment.compose lift x
    let fresh : Assignment source both := Function.update old i (generator both (.inl i))
    have same : ∀ j, j ∉ support p → fresh j = old j := fun j hj =>
      Function.update_of_ne (show j ≠ i from fun h => hj (h.symm ▸ written)) _ _
    have before := (models_read_only apart fresh old same).mpr (models_compose model lift)
    obtain ⟨y, after, agree⟩ := keep _ both fresh before
    have closed := m.closed_image ((models_append y _ _).mp after).2 written
    rw [agree i hi, show fresh i = generator both (.inl i) from Function.update_self ..,
        support_generator] at closed
    contradiction
  · intro hidden F f x model
    obtain ⟨added, same⟩ := (m.extension_iff x _).mp rfl
    exact ⟨_, (models_append _ _ _).mpr
      ⟨(models_read_only apart _ x same).mpr model, added⟩, fun i hi => same i (hidden i hi)⟩

end Ambient

section Resolution

variable {old : EquationStore (Term (signature S initial) [] sort)}
  {σ : Assignment initial source} {p t : Term (signature S initial) [] sort}
  {ws : List (Write source)} {visible : U → Prop}

/-- Retaining the old equations matters when interpreting a refusal. A
single choice of old solution suffices only for its own instances. A
principal answer presents all of them. -/
theorem models_after (prior : Principal old σ) (x : Assignment initial future) :
    Models x (old ++ [(p, t)]) ↔
      ∃ y : Assignment source future, Models y [(instantiate σ p, instantiate σ t)] ∧
        Assignment.compose y σ = x := by
  rw [models_append]
  constructor
  · rintro ⟨before, added⟩
    obtain ⟨y, factors⟩ := prior.factors future x before
    have eq : Assignment.compose y σ = x := (funext factors).symm
    refine ⟨y, (models_mapProblem σ y [(p, t)]).mpr ?_, eq⟩
    rwa [eq]
  · rintro ⟨y, model, rfl⟩
    exact ⟨models_compose prior.sound y, (models_mapProblem σ y [(p, t)]).mp model⟩

variable [DecidableEq V] [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

/-- Apply dependencies on *both* sides before deciding whether to specialize. -/
def specialize (σ : Assignment initial source)
    (p t : Term (signature S initial) [] sort) : Result source :=
  dispatch (instantiate σ p) (instantiate σ t)

/-- Changing irrelevant bindings leaves even the ordered list of writes
unchanged. Neither the source nor the residual family needs to be finite. -/
theorem specialize_congr {τ : Assignment initial source}
    (agree : ∀ i ∈ support p ++ support t, σ i = τ i) :
    specialize σ p t = specialize τ p t := by
  rw [specialize, specialize,
    instantiate_congr σ τ p (fun i h => agree i (List.mem_append_left _ h)),
    instantiate_congr σ τ t (fun i h => agree i (List.mem_append_right _ h))]

/-- Pointwise replacement needs no principality hypothesis. This covers
exactly the instances of the supplied assignment, even on a single branch. -/
theorem specialize_instance_iff (ok : eligible (instantiate σ p) (instantiate σ t) = true)
    (x : Assignment source future) :
    Models (Assignment.compose x σ) [(p, t)] ↔
      ∃ writes, specialize σ p t = .matched writes ∧ extend x writes = x := by
  rw [← models_mapProblem]
  exact dispatch_models_iff ok x

theorem specialize_principal (prior : Principal old σ)
    (run : specialize σ p t = .matched ws) :
    Principal (old ++ [(p, t)]) (Assignment.compose (extend (generator source) ws) σ) :=
  prior.compose (matched run).principal

/-- Exact substitution semantics of the local implementation. A residual
assignment is arbitrary, so the complete caller interface is preserved. -/
theorem specialize_models (prior : Principal old σ)
    (run : specialize σ p t = .matched ws) (x : Assignment initial future) :
    Models x (old ++ [(p, t)]) ↔
      ∃ y : Assignment source future, Assignment.compose (extend y ws) σ = x := by
  rw [models_after prior]
  constructor
  · rintro ⟨y, model, eq⟩
    exact ⟨y, by rw [(matched run).fixed model, eq]⟩
  · rintro ⟨y, eq⟩
    exact ⟨_, (matched run).sound y, eq⟩

theorem specialize_clash (prior : Principal old σ)
    (run : specialize σ p t = .clash) : ¬ Solvable (old ++ [(p, t)]) := by
  rintro ⟨F, f, x, model⟩
  obtain ⟨y, solved, _⟩ := (models_after prior x).mp model
  exact clash run (solvable_of_model solved)

/-- On the supported inputs, success decides solvability of the entire
extended problem, over all future frames. -/
theorem specialize_iff (prior : Principal old σ)
    (ok : eligible (instantiate σ p) (instantiate σ t) = true) :
    (∃ writes, specialize σ p t = .matched writes) ↔ Solvable (old ++ [(p, t)]) := by
  constructor
  · rintro ⟨writes, run⟩
    exact solvable_of_model (specialize_principal prior run).sound
  · rintro ⟨F, f, x, model⟩
    obtain ⟨y, added, _⟩ := (models_after prior x).mp model
    obtain ⟨writes, run, _⟩ := (dispatch_models_iff ok y).mp added
    exact ⟨writes, run⟩

/-- It suffices and is necessary to recover the visible part of the one
principal assignment. Composing with an arbitrary future assignment
transports that witness to every old model. -/
theorem conservative_iff (prior : Principal old σ)
    (run : specialize σ p t = .matched ws) :
    ConservativeOn visible old (old ++ [(p, t)]) ↔
      ∃ y : Assignment source source, ∀ i, visible i → instantiate (extend y ws) (σ i) = σ i := by
  constructor
  · intro keep
    obtain ⟨x, model, agree⟩ := keep V source σ prior.sound
    obtain ⟨y, rfl⟩ := (specialize_models prior run x).mp model
    exact ⟨y, agree⟩
  · rintro ⟨y, same⟩ F f x model
    obtain ⟨z, factors⟩ := prior.factors f x model
    have solved := (specialize_models prior run (Assignment.compose (extend y ws) σ)).mpr ⟨y, rfl⟩
    exact ⟨_, models_compose solved z, fun i h =>
      (congrArg (instantiate z) (same i h)).trans (factors i).symm⟩

/-- A sufficient syntactic licence for a private let. Test support in the
*resolved images* of visible names, including arguments below binders. -/
theorem private_let (prior : Principal old σ)
    (run : specialize σ p t = .matched ws)
    (fresh : ∀ i, visible i → (support (σ i)).Disjoint (support (instantiate σ p))) :
    ConservativeOn visible old (old ++ [(p, t)]) := by
  apply (conservative_iff prior run).mpr
  refine ⟨generator source, fun i hi => ?_⟩
  refine Eq.trans (instantiate_congr _ (generator source) (σ i) ?_) (instantiate_identity _)
  intro k hk
  apply extend_other
  rw [(matched run).keys]
  exact List.disjoint_left.mp (fresh i hi) hk

/-- The complementary border. An observation built from visible names
resolves to one of the chosen holes. The matched value rules out that
generator itself, so publishing the binding is a strict shared refinement. -/
theorem shared_tell (prior : Principal old σ)
    (run : specialize σ p t = .matched ws) {k : V}
    (written : k ∈ support (instantiate σ p))
    (view : Term (signature S initial) (source k).1 (source k).2)
    (reads : ∀ i ∈ support view, visible i)
    (exposes : instantiate σ view = generator source k) :
    ¬ ConservativeOn visible old (old ++ [(p, t)]) := by
  intro keep
  obtain ⟨y, agree⟩ := (conservative_iff prior run).mp keep
  have same := instantiate_congr (Assignment.compose (extend y ws) σ) σ view
    (fun i hi => agree i (reads i hi))
  rw [Assignment.instantiate_compose, exposes, instantiate_generator] at same
  have m := matched run
  have closed := m.closed_image (m.sound y) written
  rw [same, support_generator] at closed
  contradiction

end Resolution

namespace Examples

abbrev base := ContextualFrame.Controls.signature
local instance : DecidableEq base.Srt := inferInstanceAs (DecidableEq Unit)
local instance : ∀ s, DecidableEq (base.Op s) :=
  fun _ => inferInstanceAs (DecidableEq ContextualFrame.Controls.Operator)

inductive Key where
  | first | second | alias | input | closure | project
  deriving DecidableEq

def decl : Key → MetaArity base
  | .project => ([()], ())
  | _ => ([], ())

abbrev Closed := Term (signature base decl) [] ()
def c : Closed := .op (.inl .constant) .nil
def lam : Closed := .op (.inl .lam) (.cons (.var .zero) .nil)
def pair (a b : Closed) : Closed := .op (.inl .pair) (.cons a (.cons b .nil))
def call (a : Closed) : Closed := .op (.inr (.mk .project)) (.cons a .nil)
def x : Closed := generator decl .first
def y : Closed := generator decl .second

def resolve : Assignment decl decl
  | .project => .var .zero
  | .alias => x
  | .input => pair c (pair c c)
  | .closure => lam
  | k => generator decl k

-- Resolving a unary application and an input makes both sides eligible.
-- The abstraction stored elsewhere is immaterial until it is selected.
theorem before_resolution : dispatch (pair (call x) y) (generator decl .input) = .defer := rfl

theorem two_writes : specialize resolve (pair (call x) y) (generator decl .input) =
    .matched [⟨.first, c⟩, ⟨.second, pair c c⟩] := rfl

theorem resolved_binder : specialize resolve x (generator decl .closure) = .defer := rfl

theorem repeated_hole :
    specialize resolve (pair x (generator decl .alias)) (pair c c) = .defer := rfl

theorem late_clash : specialize resolve (pair x (pair c y)) (pair c c) = .clash := rfl

-- The old equation mentions a unary hole and an actual binder. Exposing
-- either output of the pair changes the space of visible assignments.
theorem pair_visibility (visible : Key → Prop) :
    ContextualInformation.ConservativeOn visible [(call lam, lam)]
      [(call lam, lam), (pair x y, pair c (pair c c))] ↔
      ¬ visible .first ∧ ¬ visible .second := by
  have run : dispatch (pair x y) (pair c (pair c c)) =
      .matched [⟨.first, c⟩, ⟨.second, pair c c⟩] := by rfl
  have old : Solvable [(call lam, lam)] := by
    refine solvable_of_model (candidate := resolve) ?_
    intro e he
    obtain rfl := List.mem_singleton.mp he
    rfl
  refine ((matched run).private_iff visible old (by
    simp only [List.forall_mem_singleton]
    change [Key.project].Disjoint [Key.first, Key.second]
    simp)).trans ?_
  change (∀ i, visible i → i ∉ [Key.first, Key.second]) ↔ _
  constructor
  · intro h
    exact ⟨fun v => h _ v List.mem_cons_self, fun v => h _ v (by simp)⟩
  · rintro ⟨a, b⟩ i hi member
    rcases List.mem_cons.mp member with rfl | rest
    · exact a hi
    · exact b (List.mem_singleton.mp rest ▸ hi)

end Examples

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualLocalSpecialization
