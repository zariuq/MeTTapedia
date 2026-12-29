module

public import Mettapedia.Machines.InterningBypass
public import Mettapedia.Machines.BoundedBinderPlans
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms.Build

/-!
# Rebuilding binding trees in a shared store with optional tuple reuse

A substitution plan treats each closed subtree as one unit.
Each tuple key contains the constructor, the ordered fields with their
binding counts, and each child's full reference including its shift.
When a free index must move onto the outgoing edge the canonical node
builder performs the lowering. Other nodes can take the direct probe.

The observation is the exact shared store and reference, with a
separate invariant for the directory. All finite budgets on plan
preparation retain the direct substitution route.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CachedBinderPlans

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms
open Delayed.BindingTrees
open Delayed.BindingTrees.Plans (Plan Parts)
open InterningBypass (Sound)

variable {H Stripe Offset : Type} [DecidableEq H] [Fintype Stripe]
    {limit : Nat} {xs ys : Store H}

abbrev Table (Stripe Offset H : Type) := InterningBypass.Cache Stripe Offset (Node H)
abbrev Policy (Stripe Offset H : Type) := InterningBypass.Hint Stripe Offset (Node H)

variable {s : Table Stripe Offset H}

theorem extend (ok : Sound limit xs s) (more : xs <+: ys) : Sound limit ys s := by
  obtain ⟨suffix,rfl⟩ := more
  exact InterningBypass.extended ok suffix

/-- Exact agreement between the generic positional store and the
shifted binding-tree representation at the point of interning. -/
theorem intern_agrees (canon : Canonical xs) (n : Node H) :
    InterningBypass.intern (xs.length + 1) xs n = some (intern xs n) := by
  rcases (intern_spec xs n).2.2 with ⟨i,same,atI,read⟩ | ⟨missing,same,atI⟩
  · have mem := List.mem_of_getElem? read
    have pos := id_eq_of_getElem?_eq canon.nodup (List.getElem?_idxOf mem) read
    rw [InterningBypass.intern,ite_eq_left mem,pos]
    exact congrArg some (Prod.ext same atI).symm
  · rw [InterningBypass.intern,ite_eq_right missing,ite_eq_left (Nat.lt_succ_self _)]
    exact congrArg some (Prod.ext same atI).symm

def edges (n : Node H) := n.children.map Ref.id

omit [DecidableEq H] in
theorem issuance (topo : Topo xs) : FrozenTermReuse.Older edges xs := by
  intro i n hit j child
  obtain ⟨r,there,rfl⟩ := List.mem_map.mp child
  exact topo i n hit r there

theorem absent (topo : Topo xs) (ok : Sound limit xs s) (n : Node H) (child : Ref)
    (inside : child ∈ n.children) (fresh : xs.length ≤ child.id) (slot : Option (Stripe × Offset)) :
    InterningBypass.probe s n slot = none :=
  InterningBypass.miss ok (issuance topo).closed fresh (List.mem_map_of_mem inside) slot

variable [DecidableEq Stripe] [DecidableEq Offset]

def plain (hint : Policy Stripe Offset H) (xs : Store H) (s : Table Stripe Offset H) (n : Node H) :
    (Store H × Nat) × Table Stripe Offset H :=
  match InterningBypass.request (xs.length + 1) xs s n (hint xs s n) with
  | none => (intern xs n,s)
  | some out => out

theorem plain_spec (hint : Policy Stripe Offset H) (canon : Canonical xs)
    (ok : Sound limit xs s) (n : Node H) :
    (plain hint xs s n).1 = intern xs n ∧
    Sound limit (plain hint xs s n).1.1 (plain hint xs s n).2 := by
  have eq := (InterningBypass.result (capacity := xs.length+1) ok n
    (hint xs s n)).trans (intern_agrees canon n)
  unfold plain
  cases h : InterningBypass.request (xs.length+1) xs s n (hint xs s n) with
  | none => rw [h] at eq; cases eq
  | some pair =>
    obtain ⟨⟨ys,i⟩,s'⟩ := pair
    rw [h] at eq
    exact ⟨Option.some.inj eq,InterningBypass.preserved ok h⟩

def make (hint : Policy Stripe Offset H) (xs : Store H) (s : Table Stripe Offset H)
    (head : H) (fields : List (Nat × Ref)) : (Store H × Ref) × Table Stripe Offset H :=
  match listAbove (aboveRef xs) 0 fields with
  | some (_+1) => (mkNode xs head fields,s)
  | _ =>
    let got := plain hint xs s (.node head fields)
    ((got.1.1,⟨0,got.1.2⟩),got.2)

theorem make_spec (hint : Policy Stripe Offset H) (canon : Canonical xs)
    (ok : Sound limit xs s) (head : H) {fields : List (Nat × Ref)}
    (children : ∀ x ∈ fields, CanonRef xs x.2) :
    (make hint xs s head fields).1 = mkNode xs head fields ∧
    Sound limit (make hint xs s head fields).1.1 (make hint xs s head fields).2 := by
  have usual := plain_spec hint canon ok (.node head fields)
  have prefixOK := (mkNode_spec canon head children).1
  unfold make
  rcases h : listAbove (aboveRef xs) 0 fields with _ | _ | n
  · refine ⟨?_,usual.2⟩
    simp only [mkNode,h,usual.1]
  · refine ⟨?_,usual.2⟩
    simp only [mkNode,h,usual.1]
  · exact ⟨rfl,extend ok prefixOK⟩


mutual
  def build (hint : Policy Stripe Offset H) (σ : Nat → Term H) (xs : Store H)
      (s : Table Stripe Offset H) : Plan H → (Store H × Ref) × Table Stripe Offset H
    | .keep t => (encode xs t,s)
    | .argument i d => (encode xs (Term.lift 0 d (σ i)),s)
    | .rebuild head parts =>
      let work := buildFields hint σ xs s parts
      make hint work.1.1 work.2 head work.1.2

  def buildFields (hint : Policy Stripe Offset H) (σ : Nat → Term H) (xs : Store H)
      (s : Table Stripe Offset H) :
      Parts H → (Store H × List (Nat × Ref)) × Table Stripe Offset H
    | .nil => ((xs,[]),s)
    | .cons n body more =>
      let first := build hint σ xs s body
      let rest := buildFields hint σ first.1.1 first.2 more
      ((rest.1.1, (n,first.1.2)::rest.1.2),rest.2)
end

mutual
  theorem build_spec (hint : Policy Stripe Offset H) (σ : Nat → Term H)
      {xs : Store H} {s : Table Stripe Offset H} (canon : Canonical xs)
      (ok : Sound limit xs s) (p : Plan H) :
      (build hint σ xs s p).1 = encode xs (Plans.run σ p) ∧
      Sound limit (encode xs (Plans.run σ p)).1 (build hint σ xs s p).2 := by
    cases p with
    | keep t => exact ⟨rfl,extend ok (encode_spec xs canon t).1⟩
    | argument i d => exact ⟨rfl,extend ok (encode_spec xs canon (Term.lift 0 d (σ i))).1⟩
    | rebuild head parts =>
      obtain ⟨_,valid,children,_⟩ := encodeFields_spec xs canon (Plans.runFields σ parts)
      have made := buildFields_spec hint σ canon ok parts
      obtain ⟨equal,sound⟩ := make_spec hint valid made.2 head children
      rw [equal] at sound
      simp only [build,Plans.run,encode,made.1]
      exact ⟨equal,sound⟩

  theorem buildFields_spec (hint : Policy Stripe Offset H) (σ : Nat → Term H)
      {xs : Store H} {s : Table Stripe Offset H} (canon : Canonical xs)
      (ok : Sound limit xs s) (ps : Parts H) :
      (buildFields hint σ xs s ps).1 = encodeFields xs (Plans.runFields σ ps) ∧
      Sound limit (encodeFields xs (Plans.runFields σ ps)).1 (buildFields hint σ xs s ps).2 := by
    cases ps with
    | nil => exact ⟨rfl,ok⟩
    | cons n p ps =>
      have first := build_spec hint σ canon ok p
      have valid := (encode_spec xs canon (Plans.run σ p)).2.1
      have more := buildFields_spec hint σ valid first.2 ps
      simp only [buildFields,Plans.runFields,encodeFields,first.1,more.1]
      exact ⟨trivial,more.2⟩
end

/-- Fixed preparation limits restrict which plans are made. They do
not restrict which substitutions are possible. -/
def applyPlan (hint : Policy Stripe Offset H) (words stack depth : Nat)
    (xs : Store H) (s : Table Stripe Offset H) (args : List (Term H)) (t : Term H) :=
  match Plans.admit words stack depth t with
  | none => (encode xs (fill args depth t),s)
  | some p => build hint (slots args) xs s p

theorem apply_exact (hint : Policy Stripe Offset H) (canon : Canonical xs) (ok : Sound limit xs s)
    (words stack depth : Nat) (args : List (Term H)) (t : Term H) :
    let out := applyPlan hint words stack depth xs s args t
    out.1 = encode xs (fill args depth t) ∧ Sound limit out.1.1 out.2 := by
  unfold applyPlan
  cases h : Plans.admit words stack depth t with
  | none => exact ⟨rfl,extend ok (encode_spec xs canon _).1⟩
  | some p =>
    obtain ⟨rfl,_⟩ := (Plans.admit_iff _ _ _ _ _).mp h
    obtain ⟨agree,sound⟩ := build_spec hint (slots args) canon ok (Plans.prepare depth t)
    rw [Plans.correct] at agree sound
    exact ⟨agree,agree.symm ▸ sound⟩

/-- In particular, decoding in the final store recovers the actual
scope-sensitive operation, and its answer can be used again. -/
theorem faithful (hint : Policy Stripe Offset H) (canon : Canonical xs) (ok : Sound limit xs s)
    (words stack depth : Nat) (args : List (Term H)) (t : Term H) :
    let out := applyPlan hint words stack depth xs s args t
    Canonical out.1.1 ∧ Sound limit out.1.1 out.2 ∧ CanonRef out.1.1 out.1.2 ∧
      unfold out.1.1 out.1.2 = fill args depth t := by
  have step := apply_exact hint canon ok words stack depth args t
  have data := (encode_spec xs canon (fill args depth t)).2
  rw [← step.1] at data
  exact ⟨data.1,step.2,data.2⟩


/-- Two plans need neither the same hint nor the same preparation
limits. The second runs in the store and cache left by the first.
Equality of the complete references reflects equality of the two
substituted binding trees, in both directions. -/
theorem compare (left right : Policy Stripe Offset H) (canon : Canonical xs)
    (ok : Sound limit xs s) (w₁ h₁ d₁ w₂ h₂ d₂ : Nat) (a b : List (Term H)) (p q : Term H) :
    let first := applyPlan left w₁ h₁ d₁ xs s a p
    let later := applyPlan right w₂ h₂ d₂ first.1.1 first.2 b q
    (first.1.2 = later.1.2 ↔ fill a d₁ p = fill b d₂ q) := by
  let first := applyPlan left w₁ h₁ d₁ xs s a p
  have initial := (apply_exact left canon ok w₁ h₁ d₁ a p).1
  obtain ⟨stable,safe,_⟩ := faithful left canon ok w₁ h₁ d₁ a p
  have second := (apply_exact right stable safe w₂ h₂ d₂ b q).1
  change first.1.2 = (applyPlan right w₂ h₂ d₂ first.1.1 first.2 b q).1.2 ↔ _
  rw [second]
  unfold first
  rw [initial]
  exact (encode_eq_iff canon _ _).symm

section Controls

open SharingControls

/-- Two edges into the same node need not denote the same open term.
The offset is part of every cached operand and every returned value. -/
theorem shift_matters :
    (encode [] t1).2.id = (encode (encode [] t1).1 t2).2.id ∧
    (encode [] t1).2 ≠ (encode (encode [] t1).1 t2).2 ∧ t1 ≠ t2 := by
  decide +kernel

/-- Replacing an index below a binder lifts the free variable. Using
the same index above the binder leaves it in the ambient context. -/
theorem capture :
    fill [(.idx 0 : Term SharingControls.H)] 0 (lam (.idx 1)) = lam (.idx 1) ∧
    fill [(.idx 0 : Term SharingControls.H)] 0 (lam (.idx 1)) ≠ lam (.idx 0) := by
  decide +kernel

end Controls

end Mettapedia.Machines.CachedBinderPlans
