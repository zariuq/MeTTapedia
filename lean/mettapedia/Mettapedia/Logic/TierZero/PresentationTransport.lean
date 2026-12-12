module

public import Mettapedia.Logic.TierZero.Extension
public import Mettapedia.Logic.Derivation

/-!
# Translations of tier-zero presentations

Judgments and rule names may change. A source primitive may expand to an entire target
derivation. The required interface of a source instance consists of its ordered non-side
premises. Preservation in every finite context is equivalent to implementing these local
interfaces, and to pulling back closed theories. Reflection has a different test:
each source closed theory must be the exact inverse image of a target closed theory.
Here a closed theory is a set of judgments closed under the installed rules.

A rule system with an independently specified exact witness check gives a presentation
of this form. Its target walks accept exactly its original consequences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.PresentationTransport

universe u v w

variable {P : Presentation.{u}} {Q : Presentation.{v}}

/-- Preserve order and duplicate premises; the source checker discharges the others. -/
def obligations (P : Presentation) (ps : List P.J) : List P.J :=
  ps.filter (fun p => !(P.side p))

@[simp] theorem mem_obligations {ps : List P.J} {j : P.J} :
    j ∈ obligations P ps ↔ j ∈ ps ∧ P.side j = false := by simp [obligations]

def Implements (P : Presentation.{u}) (Q : Presentation.{v}) (f : P.J → Q.J) : Prop :=
  ∀ r a ps c, P.inst r a = some (ps, c) →
    Derivable Q ((obligations P ps).map f) (f c)

def Preserves (P : Presentation.{u}) (Q : Presentation.{v}) (f : P.J → Q.J) : Prop :=
  ∀ Γ j, Derivable P Γ j → Derivable Q (Γ.map f) (f j)

def Reflects (P : Presentation.{u}) (Q : Presentation.{v}) (f : P.J → Q.J) : Prop :=
  ∀ Γ j, Derivable Q (Γ.map f) (f j) → Derivable P Γ j

theorem implements_iff_preserves (f : P.J → Q.J) :
    Implements P Q f ↔ Preserves P Q f := by
  constructor
  · intro localRule Γ j d
    induction d with
    | hyp mem => exact .hyp (List.mem_map.mpr ⟨_, mem, rfl⟩)
    | rule hi _ ih =>
      apply (localRule _ _ _ _ hi).cut
      intro _ mem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      obtain ⟨m, side⟩ := mem_obligations.mp hp
      exact ih p m side
  · intro h r a ps c hi
    apply h
    exact .rule hi fun p m side => .hyp (mem_obligations.mpr ⟨m, side⟩)

def Closed (P : Presentation) (T : Set P.J) : Prop :=
  ∀ r a ps c, P.inst r a = some (ps, c) → (∀ p ∈ obligations P ps, p ∈ T) → c ∈ T

theorem Closed.contains {T : Set P.J} (closed : Closed P T) {Γ : List P.J} {j : P.J}
    (hyps : ∀ p ∈ Γ, p ∈ T) (d : Derivable P Γ j) : j ∈ T := by
  induction d with
  | hyp mem => exact hyps _ mem
  | rule hi _ ih =>
    apply closed _ _ _ _ hi
    intro p hp
    obtain ⟨m, side⟩ := mem_obligations.mp hp
    exact ih p m side

theorem derived_closed (P : Presentation) (Γ : List P.J) : Closed P {j | Derivable P Γ j} := by
  intro r a ps c hi h
  exact .rule hi fun p m s => h p (mem_obligations.mpr ⟨m, s⟩)

theorem preserves_iff_closed_preimage (f : P.J → Q.J) :
    Preserves P Q f ↔ ∀ T, Closed Q T → Closed P (f ⁻¹' T) := by
  constructor
  · intro h T closed r a ps c instanceOk hyps
    apply closed.contains _ ((implements_iff_preserves f).mpr h _ _ _ _ instanceOk)
    intro _ mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    exact hyps p hp
  · intro h Γ j d
    exact (h _ (derived_closed Q (Γ.map f))).contains
      (fun p hp => Derivable.hyp (List.mem_map.mpr ⟨p, hp, rfl⟩)) d

/-- Target consequences supported by finitely many translated members of a source theory. -/
def imageTheory (Q : Presentation.{v}) {J : Type u} (f : J → Q.J) (S : Set J) : Set Q.J :=
  {y | ∃ Γ : List J, (∀ x ∈ Γ, x ∈ S) ∧ Derivable Q (Γ.map f) y}

private theorem gather {J : Type u} (f : J → Q.J) (S : Set J) (ps : List Q.J)
    (each : ∀ p ∈ ps, p ∈ imageTheory Q f S) :
    ∃ Γ : List J, (∀ x ∈ Γ, x ∈ S) ∧ ∀ p ∈ ps, Derivable Q (Γ.map f) p := by
  induction ps with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons p tail ih =>
    obtain ⟨Γ, hΓ, dp⟩ := each p (by simp)
    obtain ⟨Δ, hΔ, ds⟩ := ih (fun q hq => each q (List.mem_cons_of_mem _ hq))
    refine ⟨Γ ++ Δ, fun x hx => (List.mem_append.mp hx).elim (hΓ x) (hΔ x), ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | inTail
    · exact dp.cut fun x hx => .hyp (by simp [hx])
    · exact (ds q inTail).cut fun x hx => .hyp (by simp [hx])

theorem imageTheory_closed {J : Type u} (f : J → Q.J) (S : Set J) :
    Closed Q (imageTheory Q f S) := by
  intro r a ps c hi each
  obtain ⟨Γ, hΓ, proofs⟩ := gather f S _ each
  exact ⟨Γ, hΓ, .rule hi fun p m s => proofs p (mem_obligations.mpr ⟨m, s⟩)⟩

theorem mem_imageTheory {J : Type u} (f : J → Q.J) {S : Set J} {x : J} (h : x ∈ S) :
    f x ∈ imageTheory Q f S :=
  ⟨[x], by simpa using h, .hyp (by simp)⟩

/-- Extension along the judgment map is left adjoint to restriction on closed theories
whenever restriction preserves closedness. The order is inclusion. -/
theorem imageTheory_le_iff {J : Type u} (f : J → Q.J) (S : Set J)
    {T : Set Q.J} (closed : Closed Q T) :
    imageTheory Q f S ⊆ T ↔ S ⊆ f ⁻¹' T := by
  constructor
  · intro h x hx
    exact h (mem_imageTheory f hx)
  · intro h y hy
    obtain ⟨Γ, hΓ, d⟩ := hy
    apply closed.contains _ d
    intro _ member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    exact h (hΓ x hx)

/-- Every source closed theory has an exact expansion iff translated proofs can be
reflected in every context. These are syntactic theories, not arbitrary Henkin models. -/
theorem reflects_iff_theory_expansion (f : P.J → Q.J) :
    Reflects P Q f ↔ ∀ S, Closed P S → ∃ T, Closed Q T ∧ f ⁻¹' T = S := by
  constructor
  · intro reflects S closed
    refine ⟨imageTheory Q f S, imageTheory_closed f S, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨Γ, hΓ, proof⟩
      exact closed.contains hΓ (reflects Γ x proof)
    · exact mem_imageTheory f
  · intro expand Γ j proof
    obtain ⟨T, closed, eq⟩ := expand _ (derived_closed P Γ)
    change j ∈ ({k | Derivable P Γ k} : Set P.J)
    rw [← eq]
    apply closed.contains _ proof
    intro _ member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    have mem : x ∈ ({k | Derivable P Γ k} : Set P.J) := .hyp hx
    rwa [← eq] at mem

/-- Use a finitary source's existing rule witness at each node. The argument supplies
the ordered child judgments and the claimed result; the witness validates both. -/
def ofWitness {J : Type u} {rules : List J → J → Prop} (w : RuleWitness.{u,u} rules) :
    Presentation.{u} where
  J := J
  R := w.W
  A := List J × J
  inst tag args := if w.isInstance tag args.1 args.2 then some args else none
  side _ := false

instance {J : Type u} [DecidableEq J] {rules : List J → J → Prop} (w : RuleWitness.{u,u} rules) :
    DecidableEq (ofWitness w).J := inferInstanceAs (DecidableEq J)

theorem ofWitness_closed_iff {J : Type u} {rules : List J → J → Prop}
    (w : RuleWitness.{u,u} rules) (T : Set J) :
    Closed (ofWitness w) T ↔
      ∀ ps c, rules ps c → (∀ p ∈ ps, p ∈ T) → c ∈ T := by
  constructor
  · intro h ps c inst children
    obtain ⟨r, valid⟩ := w.complete _ _ inst
    apply h r (ps,c) ps c (by simp [ofWitness, valid])
    exact fun p hp => children p (mem_obligations.mp hp).1
  · rintro h tag ⟨xs,y⟩ ps c hi children
    change (if w.isInstance tag xs y then some (xs,y) else none) = some (ps,c) at hi
    split at hi
    · next accepted =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hi)
        apply h _ _ (w.sound _ _ _ accepted)
        exact fun p hp => children p (mem_obligations.mpr ⟨hp,rfl⟩)
    · contradiction

/-- At the empty context the tier-zero walk presents precisely the independently given
source rules. Completeness uses the source's completeness for primitive witnesses. -/
theorem ofWitness_derives_iff {J : Type u} {rules : List J → J → Prop}
    (w : RuleWitness.{u,u} rules) (j : J) :
    Derivable (ofWitness w) [] j ↔ Derives rules j := by
  constructor
  · intro d
    have closed : Closed (ofWitness w) {x | Derives rules x} :=
      (ofWitness_closed_iff w _).mpr (fun ps c h ds => .node ps c h ds)
    exact closed.contains (by simp) d
  · intro d
    apply d.least (Derivable (ofWitness w) [])
    exact (ofWitness_closed_iff w _).mp (derived_closed (ofWitness w) [])

/-- The target checker's walk accepts precisely the source consequence relation. -/
theorem ofWitness_accepts_iff {J : Type u} [DecidableEq J] {rules : List J → J → Prop}
    (w : RuleWitness.{u,u} rules) (j : J) :
    (∃ proof root, check (P := ofWitness w) [] proof root j = true) ↔ Derives rules j :=
  (check_iff_derivable (P := ofWitness w) [] j).trans (ofWitness_derives_iff w j)

/-- For the reverse reading, a presentation's witness names an installed rule and its
arguments. Its independent premises are exactly the list left by side discharge. -/
def externalRules (P : Presentation) (children : List P.J) (j : P.J) : Prop :=
  ∃ r a ps, P.inst r a = some (ps, j) ∧ obligations P ps = children

def externalWitness (P : Presentation) [DecidableEq P.J] : RuleWitness (externalRules P) where
  W := P.R × P.A
  isInstance tag children result :=
    match P.inst tag.1 tag.2 with
    | none => false
    | some (ps, j) => decide (obligations P ps = children ∧ j = result)
  sound := by
    rintro ⟨r,a⟩ children result check
    cases hi : P.inst r a with
    | none => simp [hi] at check
    | some pair =>
      rcases pair with ⟨ps, j⟩
      simp only [hi, decide_eq_true_eq] at check
      obtain ⟨exactChildren, rfl⟩ := check
      exact ⟨r, a, ps, hi, exactChildren⟩
  complete := by
    rintro children j ⟨r, a, ps, hi, rfl⟩
    exact ⟨⟨r, a⟩, by simp [hi]⟩

/-- Returning through the rule-witness representation preserves and reflects even
open derivations. In particular it cannot grant a side premise as a public theorem. -/
theorem roundTrip_iff (P : Presentation.{u}) [DecidableEq P.J] (Γ : List P.J) (j : P.J) :
    Derivable (ofWitness (externalWitness P)) Γ j ↔ Derivable P Γ j := by
  have theories (T : Set P.J) : Closed (ofWitness (externalWitness P)) T ↔ Closed P T := by
    rw [ofWitness_closed_iff]
    constructor
    · intro h r a ps c ok children
      exact h (obligations P ps) c ⟨r,a,ps,ok,rfl⟩ children
    · rintro h _ c ⟨r,a,ps,ok,rfl⟩ children
      exact h r a ps c ok children
  constructor
  · intro d
    exact ((theories _).mpr (derived_closed P Γ)).contains (fun _ m => Derivable.hyp m) d
  · intro d
    exact ((theories _).mp (derived_closed (ofWitness (externalWitness P)) Γ)).contains
      (fun _ m => Derivable.hyp m) d

end Mettapedia.Logic.TierZero.PresentationTransport
