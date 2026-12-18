module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionTrace
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedProduction
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedSubstitution

/-!
# Recording selected primitive calls in the native embedding

The translation retains all native binders and substitutions. An omitted
label emits no action. With no labels this is the existing embedding
through scoped need computations, constructor by constructor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace

open PolarizedNeed

variable {H O E : Type} {n m v k : ℕ} (tag : O → Option E)

def compile : {n : ℕ} → ScopedComputation.Code H O n → Computation H O E n v k
  | _, .returnValue x => .returnValue (.native x)
  | _, .call o x => match tag o with
    | none => .call o x
    | some e => .emit e (.call o x)
  | _, .choose l r => .choose (compile l) (compile r)
  | _, .sequence p q => .bindNative (compile p) (compile q)
  | _, .sequenceSigma p q => .sequenceSigma (compile p) (compile q)

theorem no_tags (p : ScopedComputation.Code H O n) :
    compile (v := v) (k := k) (fun _ => (none : Option E)) p =
      Computation.ofScopedNeed (ScopedNeedComputation.Code.embed p) := by
  induction p <;> simp [compile, ScopedNeedComputation.Code.embed, Computation.ofScopedNeed, *]

theorem typed {R : Rules H} {sig : ScopedComputation.OperationSignature H O}
    {Γ : Ctx H n} {p : ScopedComputation.Code H O n} {B : Tm H n}
    (h : ScopedComputation.Typing R sig Γ p B) :
    ∀ (Δ : Fin v → VTy H n) (Ξ : Fin k → CTy H n),
      ComputationTyping R sig Γ Δ Ξ (compile tag p) (.returns (.native B)) := by
  induction h with
  | returnValue a => exact fun _ _ => .returnValue (.native a)
  | choose _ _ l r => exact fun Δ Ξ => .choose (l Δ Ξ) (r Δ Ξ)
  | sequence a u b z _ _ p q =>
    exact fun Δ Ξ => .bindNative ⟨_,u,a⟩ (.returns (.native ⟨_,z,b⟩)) (p Δ Ξ) (q _ _)
  | sequenceSigma a u _ _ p q =>
    exact fun Δ Ξ => .sequenceSigma ⟨_,u,a⟩ (p Δ Ξ) (q _ _)
  | @call n Γ o x declared a =>
    intro Δ Ξ
    rw [compile]
    cases tag o
    · exact .call declared a
    · exact .emit (.call declared a)
  | conv _ a u e ih => exact fun Δ Ξ => .nativeConv (ih Δ Ξ) ⟨_,u,a⟩ e

theorem substitute {u l : ℕ} (p : ScopedComputation.Code H O n)
    (σ : Substitution H O E n v k m u l) :
    (compile tag p).substitute σ = compile tag (p.substitute σ.native) := by
  induction p generalizing m with
  | returnValue => rfl
  | call o x =>
    simp only [compile, ScopedComputation.Code.substitute]
    cases tag o <;> rfl
  | choose p q ip iq =>
    simp only [compile, Computation.substitute, ScopedComputation.Code.substitute,ip,iq]
  | sequence p q ip iq | sequenceSigma p q ip iq =>
    simp only [compile, Computation.substitute, ScopedComputation.Code.substitute,ip,iq]
    rfl

/-- Partial readback; it does not pretend a suspended need binding
or a function is one of the source constructs. -/
def strip : {n k : ℕ} → ScopedNeedComputation.Code H O E n k →
    Option (ScopedComputation.Code H O n)
  | _,_,.returnValue x => some (.returnValue x)
  | _,_,.call o x => some (.call o x)
  | _,_,.choose p q => return .choose (← strip p) (← strip q)
  | _,_,.sequence p q => return .sequence (← strip p) (← strip q)
  | _,_,.sequenceSigma p q => return .sequenceSigma (← strip p) (← strip q)
  | _,_,.emit _ p => strip p
  | _,_,_ => none

def recover (q : Computation H O E n v k) : Option (ScopedComputation.Code H O n) :=
  q.toScopedNeed?.bind strip

theorem recover_compile (p : ScopedComputation.Code H O n) :
    recover (compile (v := v) (k := k) tag p) = some p := by
  induction p with
  | returnValue => rfl
  | call o x => cases h : tag o <;> simp [h,compile,recover,Computation.toScopedNeed?,strip]
  | choose p q ip iq | sequence p q ip iq | sequenceSigma p q ip iq =>
    simp only [recover, Option.bind_eq_some_iff] at ip iq
    obtain ⟨_, a, ha⟩ := ip
    obtain ⟨_, b, hb⟩ := iq
    simp [recover,compile,Computation.toScopedNeed?,strip,a,b,ha,hb]

theorem compile_injective : Function.Injective (compile (v := v) (k := k) (H := H) (n := n) tag) := by
  intro p q eq
  have same := congrArg recover eq
  simpa only [recover_compile, Option.some.injEq] using same

private theorem recover_bind {p : Computation H O E n v k}
    {q : Computation H O E (n+1) v k} :
    recover (.bindNative p q) = (do return .sequence (← recover p) (← recover q)) := by
  cases a : p.toScopedNeed? <;> cases b : q.toScopedNeed? <;>
    simp [recover,Computation.toScopedNeed?,strip,a,b]

private theorem recover_sigma {p : Computation H O E n v k}
    {q : Computation H O E (n+1) v k} :
    recover (.sequenceSigma p q) = (do return .sequenceSigma (← recover p) (← recover q)) := by
  cases a : p.toScopedNeed? <;> cases b : q.toScopedNeed? <;>
    simp [recover,Computation.toScopedNeed?,strip,a,b]

private theorem recover_choose {p : Computation H O E n v k}
    {q : Computation H O E n v k} :
    recover (.choose p q) = (do return .choose (← recover p) (← recover q)) := by
  cases a : p.toScopedNeed? <;> cases b : q.toScopedNeed? <;>
    simp [recover,Computation.toScopedNeed?,strip,a,b]

private theorem recover_emit {e : E} {p : Computation H O E n v k} :
    recover (.emit e p) = recover p := by
  cases a : p.toScopedNeed? <;> simp [recover,Computation.toScopedNeed?,strip,a]

private theorem recover_let {p : Computation H O E n v k}
    {q : Computation H O E n v (k+1)} :
    recover (.letNeed p q) = none := by
  cases a : p.toScopedNeed? <;> cases b : q.toScopedNeed? <;>
    simp [recover,Computation.toScopedNeed?,strip,a,b]

private theorem pair_ok {X Y Z : Type} {x : Option X} {y : Option Y} {z : Z}
    (join : X → Y → Z) (ok : (do return join (← x) (← y)) = some z) :
    ∃ a b, x = some a ∧ y = some b ∧ join a b = z := by
  cases x <;> cases y <;> simp_all

variable {R : Rules H} {sig : ScopedComputation.OperationSignature H O}

theorem readback_typed {n v k : ℕ} {Γ : Ctx H n}
    {Δ : Fin v → VTy H n} {Ξ : Fin k → CTy H n}
    {code : Computation H O E n v k} {T : CTy H n}
    (typing : ComputationTyping R sig Γ Δ Ξ code T) :
    ∀ {p : ScopedComputation.Code H O n} {B : Tm H n},
      recover code = some p → T = .returns (.native B) → ScopedComputation.Typing R sig Γ p B := by
  match typing with
  | @ComputationTyping.returnValue _ _ _ _ _ _ _ _ _ _ _ value _ h =>
    intro p B ok eq
    cases value <;> simp [recover,Computation.toScopedNeed?,strip] at ok
    cases eq
    cases ok
    exact .returnValue h.native_payload

  | .bindNative formedA formedB h k =>
    intro p B ok eq
    rw [recover_bind] at ok
    obtain ⟨_,_,a,b,rfl⟩ := pair_ok ScopedComputation.Code.sequence ok
    have left := readback_typed h a rfl
    have right := readback_typed k b (congrArg (fun t => CTy.rename wk t) eq)
    cases eq
    obtain ⟨_,u,f⟩ := formedA
    cases formedB with
    | returns val =>
      cases val with
      | native g =>
        obtain ⟨_,v,g⟩ := g
        exact .sequence f u g v left right
  | .sequenceSigma formed h k =>
    intro p B ok eq
    cases eq
    rw [recover_sigma] at ok
    obtain ⟨_,_,a,b,rfl⟩ := pair_ok ScopedComputation.Code.sequenceSigma ok
    obtain ⟨_,u,f⟩ := formed
    exact .sequenceSigma f u (readback_typed h a rfl) (readback_typed k b rfl)

  | .choose l r =>
    intro p B ok eq
    rw [recover_choose] at ok
    obtain ⟨_,_,a,b,rfl⟩ := pair_ok ScopedComputation.Code.choose ok
    exact .choose (readback_typed l a eq) (readback_typed r b eq)
  | .call op h =>
    intro p B ok eq
    cases eq
    cases Option.some.inj ok
    exact .call op h
  | .emit inner =>
    intro p B ok eq
    rw [recover_emit] at ok
    exact readback_typed inner ok eq
  | .nativeConv inner formed eq =>
    intro p B ok shape
    cases shape
    obtain ⟨_,u,f⟩ := formed
    exact .conv (readback_typed inner ok rfl) f u eq
  | .letNeed _ _ _ _ =>
    intro p B ok
    rw [recover_let] at ok
    contradiction
  | .bindValue _ _ _ _ => intro p B ok; cases ok
  | .nativeLambda _ _ _ => intro p B ok; cases ok
  | .nativeApply _ _ => intro p B ok; cases ok
  | .valueLambda _ _ _ => intro p B ok; cases ok
  | .valueApply _ _ => intro p B ok; cases ok
  | .forceThunk _ => intro p B ok; cases ok
  | .unpackNative _ _ _ _ _ => intro p B ok; cases ok
  | .forceNeed _ => intro p B ok; cases ok
termination_by structural typing

theorem typed_iff (Γ : Ctx H n) (Δ : Fin v → VTy H n) (Ξ : Fin k → CTy H n)
    (p : ScopedComputation.Code H O n) (B : Tm H n) :
    ComputationTyping R sig Γ Δ Ξ (compile tag p) (.returns (.native B)) ↔
      ScopedComputation.Typing R sig Γ p B :=
  ⟨fun h => readback_typed h (recover_compile tag p) rfl, fun h => typed tag h Δ Ξ⟩

section Controls

/-- A new first-class function is not silently projected to its body. -/
theorem no_lambda (p : Computation H O E n (v+1) k) :
    recover (.valueLambda p) = none := rfl

/-- Retraction proves injectivity, not surjectivity of the compiler. -/
theorem no_lambda_source (p : Computation H O E n (v+1) k) :
    ¬ ∃ q, compile tag q = .valueLambda p := by
  rintro ⟨q,h⟩
  have eq := congrArg recover h
  rw [recover_compile, no_lambda] at eq
  cases eq

theorem variable_typing (Γ : Ctx H n) (Δ : Fin v → VTy H n) (Ξ : Fin k → CTy H n)
    (i : Fin n) : ComputationTyping R sig Γ Δ Ξ (compile tag (.returnValue (.var i)))
      (.returns (.native (Γ.lookup i))) :=
  (typed_iff ..).mpr (.returnValue (.var i))

end Controls

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace
