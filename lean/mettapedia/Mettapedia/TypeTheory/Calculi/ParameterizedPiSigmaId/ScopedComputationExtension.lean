module

public import Mettapedia.GSLT.Dynamics.FocusedHandlers
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationPreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationProjection

/-!
# Conservative extension of scoped operations

Disjoint sums of signatures give two injections of raw scoped programs.
Both commute with substitution under the sequencing binders and preserve
native typing. A focused realization preserves the whole ordered list of
results including the state not owned by the embedded operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation

open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.Algebra.FocusedAccess

variable {H O P Q : Type} {n m : ℕ}

def Code.relabel (f : O → P) {n : ℕ} : Code H O n → Code H P n
  | .returnValue x => .returnValue x
  | .sequence p q => .sequence (p.relabel f) (q.relabel f)
  | .sequenceSigma p q => .sequenceSigma (p.relabel f) (q.relabel f)
  | .choose p q => .choose (p.relabel f) (q.relabel f)
  | .call op x => .call (f op) x

theorem Code.relabel_subst (f : O → P) (σ : Sub H n m) (p : Code H O n) :
    (p.relabel f).substitute σ = (p.substitute σ).relabel f := by
  induction p generalizing m <;> simp only [relabel, substitute, *]

theorem Code.relabel_comp (f : O → P) (g : P → Q) (p : Code H O n) :
    (p.relabel f).relabel g = p.relabel (g ∘ f) := by
  induction p <;> simp only [relabel, Function.comp_apply, *]

def OperationSignature.merge (s : OperationSignature H O)
    (t : OperationSignature H P) : OperationSignature H (O ⊕ P) where
  input := Sum.elim s.input t.input
  output := Sum.elim s.output t.output

variable {R : Rules H} {Γ : Ctx H n} {p : Code H O n} {A : Tm H n}
  {sig : OperationSignature H O}

theorem Typing.relabel (typed : Typing R sig Γ p A)
    {tgt : OperationSignature H P} (f : O → P)
    (ins : ∀ o, tgt.input (f o) = sig.input o) (outs : ∀ o, tgt.output (f o) = sig.output o) :
    Typing R tgt Γ (p.relabel f) A := by
  induction typed with
  | returnValue value => exact .returnValue value
  | sequence a u b v _ _ left right => exact .sequence a u b v left right
  | sequenceSigma form u _ _ left right => exact .sequenceSigma form u left right
  | choose _ _ left right => exact .choose left right
  | @call n Γ op arg formed supplied =>
    have ok : OperationFormation R tgt (f op) :=
      ⟨by rw [ins]; exact formed.input_formed, by rw [ins, outs]; exact formed.output_formed⟩
    have result : tgt.result (f op) arg = sig.result op arg := by simp [OperationSignature.result, outs]
    rw [← result]
    exact .call ok (by rw [ins]; exact supplied)
  | conv _ form u eq ih => exact .conv ih form u eq

theorem typing_relabel_iff {tgt : OperationSignature H P} (f : O → P)
    (ins : ∀ o, tgt.input (f o) = sig.input o) (outs : ∀ o, tgt.output (f o) = sig.output o) :
    Typing R tgt Γ (p.relabel f) A ↔ Typing R sig Γ p A := by
  refine ⟨?_, fun typed => typed.relabel f ins outs⟩
  generalize eq : p.relabel f = q
  intro typed
  induction typed with
  | returnValue value =>
    cases p <;> cases eq
    exact .returnValue value
  | sequence a u b v _ _ left right =>
    cases p <;> cases eq
    exact .sequence a u b v (left rfl) (right rfl)
  | sequenceSigma form u _ _ left right =>
    cases p <;> cases eq
    exact .sequenceSigma form u (left rfl) (right rfl)
  | choose _ _ left right =>
    cases p <;> cases eq
    exact .choose (left rfl) (right rfl)
  | call formed supplied =>
    cases p <;> cases eq
    rename_i op x
    obtain ⟨i,o⟩ := formed
    simp only [OperationSignature.result, ins, outs] at i o supplied ⊢
    exact .call ⟨i,o⟩ supplied
  | conv _ form u cv ih => exact .conv (ih eq) form u cv

variable {S T I J : Type*}

theorem Code.interpret_focus (part : Lens T S) (emit : I → J)
    (fromOp : O → Tm H m → Program S (Tm H m) I)
    (toOp : P → Tm H m → Program T (Tm H m) J)
    (f : O → P) (same : ∀ o x, toOp (f o) x = (fromOp o x).focus part emit)
    (σ : Sub H n m) (program : Code H O n) :
    (program.relabel f).interpret toOp σ = (program.interpret fromOp σ).focus part emit := by
  induction program with
  | returnValue => rfl
  | call => exact same ..
  | choose p q ip iq => simp only [relabel, interpret, ip, iq, Program.focus]
  | sequence p q ip iq => simp only [relabel, interpret, ip, iq, focus_bind]
  | sequenceSigma p q ip iq => simp only [relabel, interpret, ip, iq, Program.map,
      focus_bind, Program.focus]

def framed (part : Lens T S) (emit : I → J)
    (primitive : Worlds H O S I m) : Worlds H O T J m :=
  fun op x s b => (primitive op x (part.get s) b).map (WorldResult.frame part emit s)

theorem Code.worlds_focus (part : Lens T S) (emit : I → J)
    (src : Worlds H O S I m) (tgt : Worlds H P T J m)
    (f : O → P) (same : ∀ o, tgt (f o) = framed part emit src o)
    (σ : Sub H n m) (program : Code H O n) (s : T) (b : BranchTrace) :
    (program.relabel f).worlds tgt σ s b =
      (program.worlds src σ (part.get s) b).map (WorldResult.frame part emit s) := by
  induction program generalizing s b with
  | returnValue =>
    simp [relabel, worlds, WorldResult.frame, part.put_get]
  | call =>
    simp only [relabel, worlds, same, framed]
  | choose p q ip iq =>
    simp only [relabel, worlds, ip, iq, List.map_append]
  | sequence p q ip iq | sequenceSigma p q ip iq =>
    simp only [relabel, worlds, ip, iq, List.map_flatMap, List.flatMap_map,
      List.map_map, Function.comp_def, WorldResult.frame, part.get_put, part.put_put, List.map_append]

theorem PrimitivePreserves.frame {primitive : Worlds H O S I n}
    (keep : PrimitivePreserves R sig Γ primitive) (part : Lens T S) (emit : I → J) :
    PrimitivePreserves R sig Γ (framed part emit primitive) := by
  intro o x s b w formed typed member
  obtain ⟨prior,returned,rfl⟩ := List.mem_map.mp member
  exact keep o x _ b prior formed typed returned

theorem primitive_merge_iff {sig' : OperationSignature H P}
    (a : Worlds H O S I n) (b : Worlds H P S I n) :
    PrimitivePreserves R (sig.merge sig') Γ (Sum.elim a b) ↔
      PrimitivePreserves R sig Γ a ∧ PrimitivePreserves R sig' Γ b := by
  constructor
  · intro law
    exact ⟨fun op x s p w typed => law (.inl op) x s p w
      ⟨typed.input_formed,typed.output_formed⟩,
      fun op x s p w typed => law (.inr op) x s p w
      ⟨typed.input_formed,typed.output_formed⟩⟩
  · rintro ⟨left,right⟩ (op | op) x s p w typed
    · exact left op x s p w ⟨typed.input_formed,typed.output_formed⟩
    · exact right op x s p w ⟨typed.input_formed,typed.output_formed⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation
