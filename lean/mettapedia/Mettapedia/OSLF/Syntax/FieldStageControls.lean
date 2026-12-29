module

public import Mettapedia.OSLF.Syntax.FieldPath
public import Mettapedia.OSLF.Syntax.FieldRevision
public import Mettapedia.OSLF.Syntax.SealedCodePresentation

/-!
# Stage changes that matter

A hidden key need not have a value. A stage appearing two levels
back, on the other hand, is still present in the hypothesis list.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes.Stages

open TypeModel

namespace Hidden
open Vault

def value : K → Type
  | .key => Empty
  | .term => Nat

def model : TypeModel sig where
  value := value
  operation
    | .lit, _ => (1 : Nat)
    | .pair, args => Nat.add (args.1 Valuation.nil) (args.2.1 Valuation.nil)
    | .lock, args => nomatch args.1 Valuation.nil

abbrev ctx := [K.key, K.term]

def locals : Locals ctx := Valuation.cons 2 (constant [K.term] 7)

def input (n : Nat) : Inputs value locals 7
  | _, .zero, h => by contradiction
  | _, .succ .zero, _ => n

theorem no_completion (ρ : Valuation value ctx) : False := nomatch ρ _ .zero

def sum : Term sig ctx K.term :=
  .op .pair (.cons (.var (.succ .zero)) (.cons (.op .lit .nil) .nil))

def proof : Visit (policy true false) fresh locals 7 K.term :=
  .node .pair (fun _ => 7) (fun _ => rfl) fun _ i =>
    match i with
    | .zero => .read (.succ .zero) rfl
    | .succ .zero => .node .lit Fin.elim0 (fun j => Fin.elim0 j) (fun _ j => nomatch j)

theorem use_visible {P : Policy sig} (n : Nat)
    (d : Visit P fresh locals 7 K.term) (h : subject d = sum) :
    run model d (input n) = n + 1 := by
  have same : subject d = subject proof := h
  exact common_meaning model d proof same
    (ρ := input n) (σ := input n) (fun _ _ _ _ => rfl)

end Hidden

namespace Quotation
open SealedCodePresentation Mettapedia.TypeTheory.Calculi

abbrev Root (n j : Nat) := Visit policy fresh (constant (ctx n) j) j K.tm

/-- Compare with the separate source calculus in which the type of the
quotation constructor itself requires a closed body. -/
theorem source_iff {n : Nat} (j : Nat) (t : Raw n) :
    (∃ d : Root n j, subject d = t) ↔ ∃! u : SealedCode.Term n, encode u = t := by
  rw [at_root]
  constructor
  · intro ok
    obtain ⟨u, rfl⟩ := covers t ok
    exact ⟨u, rfl, fun v h => encode_injective h⟩
  · rintro ⟨u, rfl, _⟩
    exact accepted u

def wrong : Raw 0 :=
  .op Op.lam (.cons (.op Op.quote (.cons capture .nil)) .nil)

/-- A bad allocation policy: insist only on changing the current stage. -/
def changes : Rule K := fun _ n k => k ≠ n

def counterfeit : Visit policy changes (constant (ctx 0) 0) 0 K.tm :=
  .node Op.lam (fun _ => 0) (fun _ => rfl) fun _ i =>
    match i with
    | .zero =>
      .node Op.quote (fun _ => 1) (fun _ => Nat.one_ne_zero) fun _ j =>
        match j with
        | .zero =>
          .node Op.quote (fun _ => 0) (fun _ => Nat.zero_ne_one) fun _ k =>
            match k with
            | .zero => .read .zero rfl

theorem two_resets :
    subject counterfeit = wrong ∧ ¬ ∃ d : Root 0 0, subject d = wrong := by
  refine ⟨rfl, ?_⟩
  rw [at_root]
  exact Bool.false_ne_true

theorem inner_binder (n j : Nat) :
    ∃ d : Root n j, subject d = encode (.quote (.lam (.var 0)) : SealedCode.Term n) :=
  (at_root j _).mpr (own_binder n)

open CompatibleDerivations Footprint

/-- Drop a single wrapper. This root contract is uniform in the
contents, even when the surrounding context binds variables. -/
inductive Unwrap : RootFamily sig where
  | strip {Γ : Ctx sig} {s : sig.Srt} (t : Term sig Γ s) :
      Unwrap (.op Op.drop (.cons t .nil)) t

theorem unwrap_safe : Nonexpanding Unwrap := by
  intro Γ s a b e
  cases e with
  | strip _ =>
    apply (smaller_iff _ _).mpr
    intro P p
    rw [correct, correct]
    simp only [check, checkArgs, Bool.and_true, under]
    split
    · intro valid
      have incl : Maps (S := sig) shut p (fun _ x => x) := fun _ _ h => nomatch h
      simpa only [rename_id] using map_ok incl _ valid
    · exact id

def ink : Raw 0 := .op (Op.sym "Ink") .nil
def paper : Raw 0 := .op (Op.sym "Paper") .nil

inductive Letter : RootFamily sig where
  | print : Letter ink paper
  | write : Letter ink wrong
  | forget : Letter wrong paper

def direct : Path Letter ink paper := .single (.root .print)
def detour : Path Letter ink paper := .cons (.root .write) (.single (.root .forget))

theorem same_endpoints :
    admitted policy full direct ∧ ¬ admitted policy full detour := by
  refine ⟨⟨rfl, rfl⟩, fun h => ?_⟩
  exact Bool.false_ne_true h.2.1

end Quotation

end Mettapedia.OSLF.Binding.FieldScopes.Stages

