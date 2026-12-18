module

public import Mettapedia.GSLT.Dynamics.ContextualQuery
public import Mettapedia.Machines.Specialization.Validity

/-!
# Literal consumers of specialized calls

Only the outer constructor of a returned key is relevant to unification
against literal truth arms. Check the return alternatives of a recursive
family under one proposed invariant. This proves a fact about every finite
return, including repeated returns. It establishes neither termination nor
a bound on the number of returns.

The producer owns scheduling, marks, empty and error classification. Its
ordered packets can carry arbitrary branch environments. The observation
law applies to each delivered prefix with its actual continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.CallObservation

open Mettapedia.GSLT.Dynamics.ContextualQuery

/-- Nodes in the return analysis. A call name may include an argument mode. -/
inductive Origin (Name : Type) where
  | rigid
  | variable
  | invoke (callee : Name)
  | branch (left right : Origin Name)

variable {Name Term Env Body Answer : Type}

/-- Check a post-fixed family. Joining possible exits requires both checks. -/
def check [DecidableEq Name] (family : List Name) : Origin Name → Bool
  | .rigid => true
  | .variable => false
  | .invoke name => family.contains name
  | .branch l r => check family l && check family r

/-- The absence of a rigid key here represents a bindable return, not
an empty stream of answers. -/
inductive Returns (program : Name → List (Origin Name)) :
    Origin Name → Option (Key Term) → Prop where
  | rigid (key : Key Term) : Returns program .rigid (some key)
  | variable (key) : Returns program .variable key
  | invoke {name body key} : body ∈ program name → Returns program body key →
      Returns program (.invoke name) key
  | left {l r key} : Returns program l key → Returns program (.branch l r) key
  | right {l r key} : Returns program r key → Returns program (.branch l r) key

def closed [DecidableEq Name] (family : List Name) (program : Name → List (Origin Name)) :=
  family.all fun f => (program f).all (check family)

theorem check_sound [DecidableEq Name] {family : List Name}
    {program : Name → List (Origin Name)} (ok : closed family program = true)
    {root : Origin Name} {key : Option (Key Term)} (returned : Returns program root key)
    (accepted : check family root = true) : ∃ k, key = some k := by
  induction returned with
  | rigid k => exact ⟨k, rfl⟩
  | «variable» => simp [check] at accepted
  | invoke mem _ ih =>
    simp only [closed, List.all_eq_true] at ok
    apply ih
    exact ok _ (by simpa [check] using accepted) _ mem
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp accepted).1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp accepted).2

section Inference

variable [DecidableEq Name] (program : Name → List (Origin Name))

/-- The order on possible invariants is inclusion of the accepted modes. -/
theorem check_mono {small large : List Name} (sub : small ⊆ large)
    (root : Origin Name) (h : check small root = true) : check large root = true := by
  induction root with
  | rigid => rfl
  | «variable» => contradiction
  | invoke f => simpa [check] using sub (a := f) (by simpa [check] using h)
  | branch l r il ir =>
    exact Bool.and_eq_true_iff.mpr ⟨il (Bool.and_eq_true_iff.mp h).1,
      ir (Bool.and_eq_true_iff.mp h).2⟩

def prune (family : List Name) :=
  family.filter (fun f => (program f).all (check family))

/-- Drop modes that could return a bindable value. Every changing pass
removes at least one mode. The termination measure is independent of the
depth or termination of the computations under analysis. -/
def descend (family : List Name) : List Name :=
  if _h : closed family program = true then family
  else descend (prune program family)
termination_by family.length
decreasing_by
  unfold prune
  apply List.length_filter_lt_length_iff_exists.mpr
  simpa only [closed, List.all_eq_true, not_forall, exists_prop] using _h

/-- A missing definition might leave a call stuck. It contributes no
invariant, even though its list of equation bodies is empty. -/
def infer (candidates : List Name) : List Name :=
  descend program (candidates.filter fun f => !(program f).isEmpty)

theorem descend_closed (family : List Name) :
    closed (descend program family) program = true := by
  induction family using descend.induct program with
  | case1 f h => rw [descend, dite_eq_left h]; exact h
  | case2 f h ih => rw [descend, dite_eq_right h]; exact ih

theorem descend_subset (family : List Name) : descend program family ⊆ family := by
  induction family using descend.induct program with
  | case1 f h => rw [descend, dite_eq_left h]
  | case2 f h ih =>
    rw [descend, dite_eq_right h]
    exact fun _ mem => (List.mem_filter.mp (ih mem)).1

theorem descend_preserves (family modes : List Name) (ok : closed modes program = true)
    (sub : modes ⊆ family) : modes ⊆ descend program family := by
  induction family using descend.induct program with
  | case1 f h => rw [descend, dite_eq_left h]; exact sub
  | case2 f h ih =>
    rw [descend, dite_eq_right h]
    apply ih
    intro name mem
    refine List.mem_filter.mpr ⟨sub mem, List.all_eq_true.mpr ?_⟩
    intro body present
    apply check_mono sub
    exact List.all_eq_true.mp (List.all_eq_true.mp ok name mem) body present

/-- Infer the greatest closed subfamily of defined candidate modes.
This is maximal for the specified abstraction, which conservatively joins
all branches, including any branch that may be infeasible. -/
theorem greatest (candidates : List Name) :
    let eligible := candidates.filter fun f => !(program f).isEmpty
    let result := infer program candidates
    result ⊆ eligible ∧ closed result program = true ∧
      ∀ modes ⊆ eligible, closed modes program = true → modes ⊆ result := by
  exact ⟨descend_subset program _, descend_closed program _,
    fun modes sub ok => descend_preserves program _ modes ok sub⟩

/-- Directional refinements of a return analysis. A control edge can
select a single arm or expose a known rigid result. This orders facts
about results, not the computations producing them. -/
inductive Refines : Origin Name → Origin Name → Prop where
  | same (t) : Refines t t
  | known (t) : Refines .rigid t
  | left {a b c} : Refines a b → Refines a (.branch b c)
  | right {a b c} : Refines a c → Refines a (.branch b c)
  | join {a b c d} : Refines a c → Refines b d → Refines (.branch a b) (.branch c d)

theorem Refines.keep {family : List Name} {new old : Origin Name}
    (h : Refines new old) (ok : check family old = true) : check family new = true := by
  induction h with
  | same => exact ok
  | known => rfl
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2
  | join _ _ il ir =>
    exact Bool.and_eq_true_iff.mpr ⟨il (Bool.and_eq_true_iff.mp ok).1,
      ir (Bool.and_eq_true_iff.mp ok).2⟩

/-- Only names in the inferred family need validation. Losing the last
definition is a boundary. A duplicate or a change of priority can alter
the stream, while still preserving its rigid-return invariant. -/
theorem reuse_family (next : Name → List (Origin Name)) (candidates : List Name)
    (live : ∀ f ∈ infer program candidates, (next f).isEmpty = false)
    (covered : ∀ f ∈ infer program candidates,
      ∀ b ∈ next f, ∃ a ∈ program f, Refines b a) :
    infer program candidates ⊆ infer next candidates := by
  obtain ⟨sub, ok, _⟩ := greatest program candidates
  apply (greatest next candidates).2.2
  · intro f member
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp (sub member)).1, by simp [live f member]⟩
  · simp only [closed, List.all_eq_true] at ok ⊢
    intro f member b present
    obtain ⟨a, body, refinement⟩ := covered f member b present
    exact refinement.keep (ok f member a body)

end Inference

abbrev Packet (Env Term : Type) := Env × Option (Key Term)

def reference (unifyOpen : Env → Option (Env × Body)) (arms : List (Bool × Body))
    (p : Packet Env Term) : Option (Env × Body) :=
  match p.2 with
  | none => unifyOpen p.1
  | some k => select k p.1 arms

def direct (arms : List (Bool × Body)) (p : Packet Env Term) : Option (Env × Body) :=
  match p.2 with
  | some (.truth b) => (arms.find? fun arm => arm.1 == b).map fun arm => (p.1, arm.2)
  | _ => none

variable [DecidableEq Name]

/-- Substitution and selection of the next computation may depend on the
particular environment, including its occurrence and captured values. -/
theorem ordered_delivery {family : List Name} {program : Name → List (Origin Name)}
    (ok : closed family program = true) {root : Origin Name} (accept : check family root = true)
    (packets : List (Packet Env Term)) (produced : ∀ p ∈ packets, Returns program root p.2)
    (arms : List (Bool × Body)) (unifyOpen : Env → Option (Env × Body))
    (continueWith : Option (Env × Body) → List Answer) :
    packets.flatMap (fun p => continueWith (direct arms p)) =
      packets.flatMap (fun p => continueWith (reference unifyOpen arms p)) := by
  induction packets with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨key, eq⟩ := check_sound ok (produced p (by simp)) accept
    have same : direct arms p = reference unifyOpen arms p := by
      simp only [reference, direct, eq, literal_selection]
      cases key <;> rfl
    simp only [List.flatMap_cons, same, ih (fun q h => produced q (by simp [h]))]

/-- Keep the compiled consumer, but deliver the new computation's
packets in their current order, including all new duplicates. -/
theorem delivery_after_refinement (old now : Name → List (Origin Name))
    (candidates : List Name)
    (live : ∀ f ∈ infer old candidates, (now f).isEmpty = false)
    (covered : ∀ f ∈ infer old candidates,
      ∀ b ∈ now f, ∃ a ∈ old f, Refines b a)
    {root : Origin Name} (accept : check (infer old candidates) root = true)
    (packets : List (Packet Env Term)) (produced : ∀ p ∈ packets, Returns now root p.2)
    (arms : List (Bool × Body)) (unifyOpen : Env → Option (Env × Body))
    (next : Option (Env × Body) → List Answer) :
    packets.flatMap (fun p => next (direct arms p)) =
      packets.flatMap (fun p => next (reference unifyOpen arms p)) := by
  have kept := check_mono (reuse_family old now candidates live covered) root accept
  exact ordered_delivery (greatest now candidates).2.1 kept packets produced arms unifyOpen next

open ReadOnlyQuery (Program run)
open ReadOnlySpecialization (drive observeSuffix)
open Mettapedia.GSLT.Dynamics.CacheCoherence (Notifies execute)

/-- A compiler can drive only the static prefix that discovers the
equations. Validate those reads after edits, then run the remaining reads
in the current world. The consumer sees the exact ordered delivery. -/
theorem reuse_consumer {World Action K V : Type}
    {publish : World → Action → World} {inv : World → Prop}
    {version : World → K → Nat} {view : World → K → V}
    (law : Notifies publish inv version view) {initial : World} (start : inv initial)
    (edits : List Action) (fixed : K → Bool) (fuel : Nat)
    (source : Program K V (Name → List (Origin Name)))
    (kept : ∀ r ∈ (drive fixed (view initial) fuel source).reads,
      version (execute publish initial edits) r.1 = version initial r.1)
    {family : List Name} {root : Origin Name} (accept : check family root = true)
    (packets : List (Packet Env Term)) (arms : List (Bool × Body))
    (unifyOpen : Env → Option (Env × Body)) (next : Option (Env × Body) → List Answer) :
    let plan := drive fixed (view initial) fuel source
    let now := view (execute publish initial edits)
    closed family (observeSuffix plan.reads plan.suffix now).answer = true →
    (∀ p ∈ packets, Returns (run now source).answer root p.2) →
    packets.flatMap (fun p => next (direct arms p)) =
      packets.flatMap (fun p => next (reference unifyOpen arms p)) := by
  intro plan now valid produced
  have eq := reuse_after_publications law start edits fixed fuel source kept
  change observeSuffix plan.reads plan.suffix now = run now source at eq
  rw [eq] at valid
  exact ordered_delivery valid accept packets produced arms unifyOpen next

/-- The resuming evaluator infers a new invariant from the retained
prefix and the current suffix. No proof of closure from the caller is
needed. The read agreement covers only the retained prefix. -/
theorem reuse_inferred {World Action K V : Type}
    {publish : World → Action → World} {inv : World → Prop}
    {version : World → K → Nat} {view : World → K → V}
    (law : Notifies publish inv version view) {initial : World} (start : inv initial)
    (edits : List Action) (fixed : K → Bool) (fuel : Nat)
    (source : Program K V (Name → List (Origin Name)))
    (kept : ∀ r ∈ (drive fixed (view initial) fuel source).reads,
      version (execute publish initial edits) r.1 = version initial r.1)
    (candidates : List Name) (root : Origin Name)
    (packets : List (Packet Env Term)) (arms : List (Bool × Body))
    (unifyOpen : Env → Option (Env × Body)) (next : Option (Env × Body) → List Answer) :
    let plan := drive fixed (view initial) fuel source
    let now := view (execute publish initial edits)
    let residual := observeSuffix plan.reads plan.suffix now
    check (infer residual.answer candidates) root = true →
    (∀ p ∈ packets, Returns (run now source).answer root p.2) →
    packets.flatMap (fun p => next (direct arms p)) =
      packets.flatMap (fun p => next (reference unifyOpen arms p)) := by
  intro plan now residual accept
  exact reuse_consumer law start edits fixed fuel source kept accept packets arms unifyOpen next
    (greatest residual.answer candidates).2.1

theorem inference_example :
    let p : Nat → List (Origin Nat) := fun
      | 0 => [.branch .rigid (.invoke 1)]
      | 1 => [.invoke 0]
      | 2 => [.invoke 3]
      | 3 => [.rigid, .variable]
      | 4 => [.invoke 5]
      | _ => []
    infer p [0, 1, 2, 3, 4, 5] = [0, 1] := by decide +kernel

theorem mutual_call_example :
    closed [true, false] (fun f => [.branch .rigid (.invoke (!f))]) = true ∧
    closed [true, false] (fun f => if f then [.invoke false] else [.rigid, .variable]) =
      false := by decide

theorem family_edits :
    let program : Bool → List (Origin Bool) := fun f => if f then [.invoke false] else [.rigid]
    let double := fun f => program f ++ program f
    let removed := fun f => if f then program f else []
    infer double [true, false] = [true, false] ∧ infer removed [true, false] = [] := by
  decide +kernel

theorem one_shape_two_occurrences :
    let p : Packet Nat Nat := (5, some (.truth true))
    [p, p].filterMap (direct [(true, 1), (true, 2)]) = [(5, 1), (5, 1)] := by decide

theorem bindable_separates :
    let p : Packet Nat Nat := (3, none)
    direct [(true, 7)] p ≠ reference (fun x => some (x, 7)) [(true, 7)] p := by decide

end Mettapedia.Machines.Specialization.CallObservation
