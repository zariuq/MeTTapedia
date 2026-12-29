module

public import Mettapedia.OSLF.Syntax.ScopedObserverLiteral

/-!
# Closed instantiation can lose the identity of a bound variable

The language has a single closed name and a constructor binding two names.
The bodies returning the first and second names are distinct and each probe
has an actual answer. All closed probes agree, even with arbitrary ambient
substitution actions available. One probe in the fresh telescope separates
the terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ScopedObservers

open ArgumentSlots ScopedEncoding
open Mettapedia.GSLT.HigherOrderBisimulation
open Mettapedia.GSLT.HigherOrderModal

variable {S : Signature} {K : List (MetaArity S)} {E : List (EqAxiom S K)}
  {Γ Δ : Ctx S} {s : S.Srt} {o : S.Op s} {i j : Scope S}

namespace BinderControls

inductive Srt where
  | name
  | process
  deriving DecidableEq

inductive Op : Srt → Type where
  | mark : Op .name
  | pairBinder : Op .process
  deriving DecidableEq

abbrev sig : Signature where
  Srt := Srt
  Op := Op
  arity := fun {_} o => match o with
    | .mark => []
    | .pairBinder => [([.name,.name],.name)]

abbrev eqs := Literal.free sig
abbrev D := substitutions eqs

def args (Γ : Ctx sig) (left : Bool) : Args sig (sig.arity Op.pairBinder) Γ :=
  .cons (if left then .var .zero else .var (.succ .zero)) .nil

def choose (Γ : Ctx sig) (left : Bool) : Term sig Γ Srt.process :=
  .op Op.pairBinder (args Γ left)

def term (Γ : Ctx sig) (left : Bool) : Value eqs (Γ, Srt.process) :=
  Quotient.mk _ (choose Γ left)

theorem choices_distinct (Γ : Ctx sig) : term Γ true ≠ term Γ false :=
  fun eq => by
    have e : choose Γ true = choose Γ false := eqClosure_empty_eq (Quotient.exact eq)
    cases e

theorem single_name (t : Term sig [] Srt.name) : t = .op Op.mark .nil := by
  cases t with
  | var i => nomatch i
  | op o a =>
    cases o
    cases a
    rfl

theorem closed_names {Γ : Ctx sig} (h : Γ = []) (x y : TermQ eqs Γ Srt.name) :
    x = y := by
  subst Γ
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => rw [single_name x, single_name y]

def closed : Policy sig := fun _ q => ∀ f, q.target f = []

def supply : Sub sig [Srt.name,Srt.name] []
  | _, .zero => .op Op.mark .nil
  | _, .succ .zero => .op Op.mark .nil
  | _, .succ (.succ w) => nomatch w

def question : Request sig ([], Srt.process) where
  head := Op.pairBinder
  target _ := []
  supply f := by
    obtain ⟨_, v⟩ := f
    cases v with
    | zero => exact supply
    | succ w => cases w

theorem closed_actual (left : Bool) :
    responds (system D closed) (opening D question) (term [] left)
      (bundle D question (term [] left) (args [] left)) :=
  (responds_iff _ _ _ _).mpr ⟨fun _ => rfl, _, rfl, rfl⟩

inductive Tied : (k : Scope sig) → Value eqs k → Value eqs k → Prop where
  | same {i : Scope sig} (x : Value eqs i) : Tied i x x
  | choices (Γ : Ctx sig) (l r : Bool) :
    Tied (Γ, Srt.process) (term Γ l) (term Γ r)

theorem tied_of_eq {i : Scope sig} {x y : Value eqs i} (h : x = y) : Tied i x y := by
  subst y
  exact .same _

theorem move_choice {Γ Δ : Ctx sig} (σ : Sub sig Γ Δ) (l : Bool) :
    move (Reindex.apply σ) (term Γ l) = term Δ l := by
  cases l <;> rfl

theorem closed_bundle (Γ : Ctx sig) (l r : Bool) (q : Request sig (Γ, Srt.process))
    (z : Reply (Value eqs) (opening D q))
    (h : responds (system D closed) (opening D q) (term Γ l) z) :
    ∃ b, responds (system D closed) (opening D q) (term Γ r) b ∧ agree Tied z b := by
  obtain ⟨o, fields, substitution⟩ := q
  cases o
  let q : Request sig (Γ, Srt.process) := ⟨Op.pairBinder, fields, substitution⟩
  obtain ⟨permission, a, head, rfl⟩ := (responds_iff closed q _ _).mp h
  refine ⟨bundle D q (term Γ r) (args Γ r),
    (responds_iff _ _ _ _).mpr ⟨permission, _, rfl, rfl⟩, ?_⟩
  intro p
  cases p with
  | none => exact .choices Γ l r
  | some f =>
    apply tied_of_eq
    change Fields (S := sig) Op.pairBinder at f
    obtain ⟨d, v⟩ := f
    cases v with
    | zero => exact closed_names (permission ⟨_, .zero⟩) _ _
    | succ w => cases w

theorem tied_atoms {i : Scope sig} {x y : Value eqs i} (h : Tied i x y)
    (v : Atoms sig i) : (system D closed).observes v x ↔ (system D closed).observes v y := by
  cases h with
  | same => rfl
  | choices Γ l r =>
    have impossible (a : Bool) : ¬ (system D closed).observes v (term Γ a) := by
      intro e
      have hh : Term.var (S := sig) v = choose Γ a := eqClosure_empty_eq (Quotient.exact e)
      contradiction
    exact iff_of_false (impossible l) (impossible r)

theorem tied_bisimilar : Tied ≤ (system D closed).Bisimilar := by
  apply coinduction _ Tied _ (fun h => tied_atoms h)
  · intro i j x y related k z h
    cases related with
    | same => exact ⟨z, h, fun _ => .same _⟩
    | choices Γ l r =>
      change Shape D (Γ, Srt.process) j at k
      cases k with
      | inspect q => exact closed_bundle Γ l r q z h
      | step a =>
        change Reindex sig (Γ, Srt.process) _ at a
        cases a with
        | apply σ =>
          refine ⟨Search.next (D := D) (.apply σ) (move (.apply σ) (term Γ r)), rfl, ?_⟩
          intro p
          cases p with
          | none =>
            change Tied _ (z none) (move (.apply σ) (term Γ r))
            change move (Reindex.apply σ) (term Γ l) = z none at h
            rw [← h]
            erw [move_choice, move_choice]
            exact .choices _ _ _
          | some f => nomatch f
  · intro i x y h
    cases h with
    | same => exact .same _
    | choices => exact .choices _ _ _

theorem closed_but_not_fresh :
    (system D closed).Bisimilar ([], Srt.process) (term [] true) (term [] false) ∧
    ¬ (system D (fun i r => Literal.bounded i r = true)).Bisimilar
      ([], Srt.process) (term [] true) (term [] false) :=
  ⟨tied_bisimilar _ _ _ (.choices _ _ _),
    fun h => choices_distinct [] ((Probe.localNames sig).reconstruction (D := D)
      (allow := fun i r => Literal.bounded i r = true)
      (Literal.bounded_exposes sig) (Probe.localNames_reflects eqs) _ _ |>.mp h)⟩

def compare (l r : Bool) :=
  (Literal.search (S := sig) Literal.bounded).reader.eval
    ((Probe.localNames sig).describe D (choose [] l)) (term [] r)

theorem executable : compare true true = true ∧ compare true false = false := by
  decide +kernel

end BinderControls

end Mettapedia.OSLF.Binding.ScopedObservers

