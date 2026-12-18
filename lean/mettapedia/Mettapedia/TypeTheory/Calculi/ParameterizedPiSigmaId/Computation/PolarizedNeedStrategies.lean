module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedTyping

/-!
# Passing a demand policy to an arbitrary typed client

A client receives a thunk. A policy takes a suspended producer and a
suspended client and decides what the client's thunk does. The client
controls how often it is forced. No policy tag, external dispatch, or
inspection of the client's code is involved.

The same terms type at each admissible pair of computation types, including
function-producing computations. This is a family of typing derivations,
not object-language quantification over all computation types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeed.Strategies

variable {Head Operation Effect : Type} {n v k : Nat}

def client (B C : CTy Head n) : CTy Head n := .arrow (.thunk B) C

def policy (B C : CTy Head n) : CTy Head n :=
  .arrow (.thunk B) (.arrow (.thunk (client B C)) C)

/-- Re-evaluate the producer on each demand, including no evaluations
when the client discards it. -/
def byName : Computation Head Operation Effect n v k :=
  .valueLambda (.valueLambda
    (.valueApply (.forceThunk (.variable 0)) (.variable 1)))

/-- Each invocation allocates one private cell, even when two invocations
reuse the same policy function. Its contents are forced by the client. -/
def byNeed : Computation Head Operation Effect n v k :=
  .valueLambda (.valueLambda
    (.letNeed (.forceThunk (.variable 1))
      (.valueApply (.forceThunk (.variable 0)) (.thunk (.forceNeed 0)))))

/-- Returners also admit a strict policy: first bind the produced value,
then give the client a thunk that returns that value. -/
def byValue : Computation Head Operation Effect n v k :=
  .valueLambda (.valueLambda
    (.bindValue (.forceThunk (.variable 1))
      (.valueApply (.forceThunk (.variable 1)) (.thunk (.returnValue (.variable 0))))))

/-- The selected function receives two thunks. Neither argument has
access to the selected function unless the caller explicitly supplies it. -/
def usePolicy (selector producer consumer : Computation Head Operation Effect n v k) :
    Computation Head Operation Effect n v k :=
  .valueApply (.valueApply selector (.thunk producer)) (.thunk consumer)

def menu : Computation Head Operation Effect n v k := .choose byNeed byName

variable {R : Rules Head} {sig : ScopedComputation.OperationSignature Head Operation}
  {Γ : Ctx Head n} {B C : CTy Head n}
  {Δ : Fin v → VTy Head n} {Ξ : Fin k → CTy Head n}

theorem client_formed (b : ComputationFormation R Γ B) (c : ComputationFormation R Γ C) :
    ComputationFormation R Γ (client B C) :=
  .arrow (.thunk b) c

theorem policy_formed (b : ComputationFormation R Γ B) (c : ComputationFormation R Γ C) :
    ComputationFormation R Γ (policy B C) :=
  .arrow (.thunk b) (.arrow (.thunk (client_formed b c)) c)

theorem byName_typed (b : ComputationFormation R Γ B) (c : ComputationFormation R Γ C) :
    ComputationTyping R sig Γ Δ Ξ (byName (Effect := Effect)) (policy B C) :=
  .valueLambda (.thunk b) (.arrow (.thunk (client_formed b c)) c)
    (.valueLambda (.thunk (client_formed b c)) c
      (.valueApply (A := .thunk B) (.forceThunk (.variable 0)) (.variable 1)))

theorem byNeed_typed (b : ComputationFormation R Γ B) (c : ComputationFormation R Γ C) :
    ComputationTyping R sig Γ Δ Ξ (byNeed (Effect := Effect)) (policy B C) :=
  .valueLambda (.thunk b) (.arrow (.thunk (client_formed b c)) c)
    (.valueLambda (.thunk (client_formed b c)) c
      (.letNeed b c (.forceThunk (.variable 1))
        (.valueApply (A := .thunk B) (.forceThunk (.variable 0)) (.thunk (.forceNeed 0)))))

theorem byValue_typed {A : VTy Head n}
    (a : ValueFormation R Γ A) (c : ComputationFormation R Γ C) :
    ComputationTyping R sig Γ Δ Ξ (byValue (Effect := Effect)) (policy (.returns A) C) :=
  .valueLambda (.thunk (.returns a)) (.arrow (.thunk (client_formed (.returns a) c)) c)
    (.valueLambda (.thunk (client_formed (.returns a) c)) c
      (.bindValue a c (.forceThunk (.variable 1))
        (.valueApply (A := .thunk (.returns A)) (.forceThunk (.variable 1))
          (.thunk (.returnValue (.variable 0))))))

theorem menu_typed (b : ComputationFormation R Γ B) (c : ComputationFormation R Γ C) :
    ComputationTyping R sig Γ Δ Ξ (menu (Effect := Effect)) (policy B C) :=
  .choose (byNeed_typed b c) (byName_typed b c)

theorem usePolicy_typed {selector producer consumer : Computation Head Operation Effect n v k}
    (s : ComputationTyping R sig Γ Δ Ξ selector (policy B C))
    (p : ComputationTyping R sig Γ Δ Ξ producer B)
    (q : ComputationTyping R sig Γ Δ Ξ consumer (client B C)) :
    ComputationTyping R sig Γ Δ Ξ (usePolicy selector producer consumer) C :=
  .valueApply (.valueApply s (.thunk p)) (.thunk q)

private theorem not_native_thunk {x : Tm Head n} {T : CTy Head n} :
    VTy.native x ≠ .thunk T := by intro h; cases h

/-- Two inversion facts needed even when native conversions intervene:
forcing a slot as a returner, or binding such a force, requires a thunk
of a returner. -/
private theorem slot_inversion {p : Computation Head Operation Effect n v k}
    (h : ComputationTyping R sig Γ Δ Ξ p C) :
    ∀ i, ((p = .forceThunk (.variable i) ∧ ∃ A, C = .returns A) ∨
      (∃ body, p = .bindValue (.forceThunk (.variable i)) body)) →
      ∃ X, Δ i = .thunk (.returns X) := by
  induction h using ComputationTyping.rec
    (motive_1 := fun _ slots _ x T _ =>
      ∀ i B, x = .variable i → T = .thunk B → slots i = .thunk B)
    (nativeConv := fun _ _ _ _ _ _ _ impossible => (not_native_thunk impossible).elim)
  case «variable» =>
    rename_i eq typed
    cases eq
    exact typed
  case forceThunk ih =>
    rintro i (⟨eq, X, rfl⟩ | ⟨_, eq⟩)
    · cases eq
      exact ⟨X, ih i _ rfl rfl⟩
    · cases eq
  case bindValue ih _ =>
    rintro i (⟨eq, _⟩ | ⟨_, eq⟩)
    · cases eq
    · cases eq
      exact ih i (.inl ⟨rfl, _, rfl⟩)
  case nativeConv ih =>
    rintro i (⟨eq, _⟩ | eq)
    · exact ih i (.inl ⟨eq, _, rfl⟩)
    · exact ih i (.inr eq)
  all_goals first
    | rintro _ (⟨eq, _⟩ | ⟨_, eq⟩) <;> cases eq
    | rename_i eq _; cases eq

private theorem byValue_requires_returner
    (typed : ComputationTyping R sig Γ Δ Ξ (byValue (Effect := Effect)) (policy B C)) :
    ∃ X, B = .returns X := by
  cases typed with
  | valueLambda _ _ body =>
    cases body with
    | valueLambda _ _ inner =>
      obtain ⟨x, e⟩ := slot_inversion inner 1 (.inr ⟨_, rfl⟩)
      exact ⟨x, VTy.thunk.inj e⟩

/-- Exact boundary of this implementation of strictness, not a ban on
other encodings. In particular the producer may return an explicit thunk. -/
theorem byValue_typed_iff (b : ComputationFormation R Γ B) (c : ComputationFormation R Γ C) :
    ComputationTyping R sig Γ Δ Ξ (byValue (Effect := Effect)) (policy B C) ↔
      ∃ X, B = .returns X := by
  refine ⟨byValue_requires_returner, ?_⟩
  rintro ⟨X, rfl⟩
  cases b with
  | returns a => exact byValue_typed a c

/-- Adapt a client of B to a producer that returns a suspended B. This
does not specify when the producer boxed its result. -/
def unboxClient (q : Computation Head Operation Effect n v k) :
    Computation Head Operation Effect n v k :=
  .valueApply
    (.valueLambda (.valueLambda
      (.valueApply (.forceThunk (.variable 1))
        (.thunk (.bindValue (.forceThunk (.variable 0)) (.forceThunk (.variable 0)))))))
    (.thunk q)

theorem unboxClient_typed {q : Computation Head Operation Effect n v k}
    (b : ComputationFormation R Γ B) (c : ComputationFormation R Γ C)
    (typed : ComputationTyping R sig Γ Δ Ξ q (client B C)) :
    ComputationTyping R sig Γ Δ Ξ (unboxClient q) (client (.returns (.thunk B)) C) := by
  refine .valueApply (.valueLambda (.thunk (client_formed b c))
    (client_formed (.returns (.thunk b)) c) ?_) (.thunk typed)
  exact .valueLambda (.thunk (.returns (.thunk b))) c
    (.valueApply (A := .thunk B) (.forceThunk (.variable 1))
      (.thunk (.bindValue (.thunk b) b (.forceThunk (.variable 0)) (.forceThunk (.variable 0)))))

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeed.Strategies
