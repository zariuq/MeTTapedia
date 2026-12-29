module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ScopedPrefix

/-!
# Late arguments of a prepared equality

A method can return a product by computation. The reader chooses how
to expose the next product. For fixed exposure only the operands need
rechecking; after an edit the questions themselves can change.
A negative test includes exhaustion:
it stops this reader, not all possible ways of typing the application.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.LateArguments

open Mettapedia.TypeTheory.UniverseLevel

variable {H : Type} {n m : Nat}

abbrev Need (H : Type) (n : Nat) := ATm H n × ATm H n

abbrev Exposure (H : Type) (n : Nat) :=
  ATm H n → Option (ATm H n × ATm H (n+1))

def written : Exposure H n
  | .pi A B => some (A,B)
  | _ => none

variable {see : Exposure H n}

/-- All the tests, in order, even when two domains coincide.
An argument is entered into the remaining family before reading it. -/
inductive Domains (see : Exposure H n) : ATm H n → List (ATm H n) → List (Need H n) → ATm H n → Prop where
  | nil (A) : Domains see A [] [] A
  | pi {T A B x xs ds U} : see T = some (A,B) → Domains see (ATm.inst0 x B) xs ds U →
      Domains see T (x::xs) ((x,A)::ds) U

def advance (see : Exposure H n) (ok : Need H n → Bool) : ATm H n → List (ATm H n) → ATm H n × List (ATm H n)
  | A, [] => (A, [])
  | T, x::xs =>
    match see T with
    | some (A,B) => if ok (x,A) then advance see ok (ATm.inst0 x B) xs else (T,x::xs)
    | _ => (T,x::xs)

variable {T U V x : ATm H n} {xs ys rest : List (ATm H n)}
    {ds es : List (Need H n)} {ok : Need H n → Bool}

theorem Domains.unique (p : Domains see T xs ds U) (q : Domains see T xs es V) :
    ds = es ∧ U = V := by
  induction p generalizing es V with
  | nil => cases q; exact ⟨rfl,rfl⟩
  | pi h _ ih =>
    cases q with
    | pi e tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans e))
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem Domains.append (p : Domains see T xs ds U) (q : Domains see U ys es V) :
    Domains see T (xs ++ ys) (ds ++ es) V := by
  induction p with
  | nil => exact q
  | pi h _ ih => exact .pi h (ih q)

theorem Domains.resume (p : Domains see T xs ds U) (passed : ∀ i ∈ ds, ok i = true)
    (tail : List (ATm H n)) : advance see ok T (xs ++ tail) = advance see ok U tail := by
  induction p with
  | nil => rfl
  | pi h _ ih =>
    simp only [List.cons_append,advance,h,passed _ List.mem_cons_self,ite_true]
    exact ih fun i hi => passed i (List.mem_cons_of_mem _ hi)

theorem Domains.recheck_iff (p : Domains see T xs ds U) (test : Need H n → Bool) :
    advance see test T xs = (U, []) ↔ ∀ i ∈ ds, test i = true := by
  induction p with
  | nil => simp [advance]
  | pi h _ ih =>
    simp only [advance,h]
    split <;> simp [*]

/-- At the boundary the list is empty, the product is not exposed,
or the next actual operand failed its own test. -/
def Stuck (see : Exposure H n) (test : Need H n → Bool) (T : ATm H n) (xs : List (ATm H n)) :=
  ∀ A B x tail, see T = some (A,B) → xs = x::tail → test (x,A) = false

theorem Stuck.stop (h : Stuck see ok T xs) : advance see ok T xs = (T,xs) := by
  cases xs with
  | nil => rfl
  | cons x tail =>
    cases e : see T with
    | none => simp [advance,e]
    | some ab =>
      obtain ⟨A,B⟩ := ab
      simp [advance,e,h A B x tail e rfl]

/-- Exact location of a pause. The consumed prefix has a whole
derivation, and there is no further permitted application. -/
theorem boundary :
    advance see ok T xs = (U,rest) ↔
      ∃ initial ds, xs = initial ++ rest ∧ Domains see T initial ds U ∧
        (∀ i ∈ ds, ok i = true) ∧ Stuck see ok U rest := by
  constructor
  · induction xs generalizing T with
    | nil =>
      intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨[],[],rfl,.nil _,by simp,by simp [Stuck]⟩
    | cons x tail ih =>
      by_cases stuck : Stuck see ok T (x::tail)
      · rw [stuck.stop]
        intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨[],[],rfl,.nil _,by simp,stuck⟩
      simp only [Stuck,not_forall] at stuck
      obtain ⟨A,B,y,ys,e,h,hit⟩ := stuck
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      have yes := Bool.eq_true_of_not_eq_false hit
      simp only [advance,e,yes,ite_true]
      intro later
      obtain ⟨before,needs,eq,path,passes,halt⟩ := ih later
      exact ⟨_::before,_::needs,congrArg (List.cons _) eq,.pi e path,
        fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ yes) (passes i),halt⟩
  · rintro ⟨initial,needs,rfl,path,passes,halt⟩
    rw [path.resume passes,halt.stop]

theorem complete :
    advance see ok T xs = (U,[]) ↔ ∃ ds, Domains see T xs ds U ∧ ∀ i ∈ ds, ok i = true := by
  rw [boundary]
  simp [Stuck]

/-- A decision at a later point is independent of whether the
accepted arguments were supplied at once, incrementally or shared. -/
theorem extend (first : advance see ok T xs = (U,[])) (tail : List (ATm H n)) :
    advance see ok T (xs ++ tail) = advance see ok U tail := by
  obtain ⟨_,path,passes⟩ := complete.mp first
  exact path.resume passes tail

theorem paused (cut : advance see ok T xs = (U,x::rest)) (tail : List (ATm H n)) :
    advance see ok T (xs ++ tail) = (U,x::(rest ++ tail)) := by
  obtain ⟨prev,ds,rfl,path,passed,stuck⟩ := boundary.mp cut
  rw [List.append_assoc,path.resume passed]
  apply Stuck.stop
  intro A B y rest' e h
  obtain ⟨rfl,_⟩ := List.cons.inj h
  exact stuck A B _ _ e rfl

/-- Exactly the old tests, not the old answers, suffice to decide
whether an already accepted list still goes through. -/
theorem reuse_iff (done : advance see ok T xs = (U,[])) (test : Need H n → Bool) :
    ∃ ds, Domains see T xs ds U ∧
      (advance see test T xs = (U,[]) ↔ ∀ i ∈ ds, test i = true) := by
  obtain ⟨ds,path,_⟩ := complete.mp done
  exact ⟨ds,path,path.recheck_iff test⟩

variable {Q : Rules H} {Γ : Ctx H m} {σ : Sub H n m} {f g : Tm H m}

/-- This list may contain fresh names at the receiving site. The
prepared proof might not even have the same number of names. -/
def inputs (σ : Sub H n m) (args : List (ATm H n)) :=
  args.map fun x => subst σ x.erase

def Sound (Q : Rules H) (Γ : Ctx H m) (σ : Sub H n m) (ok : Need H n → Bool) :=
  ∀ x A, ok (x,A) = true → Typed Q Γ (subst σ x.erase) (subst σ A.erase)

/-- Each revealed product must be justified at the receiver. This
condition is independent of the two methods and their arguments. -/
def Exposes (Q : Rules H) (Γ : Ctx H m) (σ : Sub H n m) (see : Exposure H n) :=
  ∀ T A B, see T = some (A,B) → IsType Q Γ (subst σ T.erase) →
    TypeEq Q Γ (subst σ T.erase) (subst σ (ATm.pi A B).erase)

section TypedApplications

variable {L : Type} [LevelOrder L] {S : Setting H L}
    (formed : CtxFormed S.R Γ) (valid : Exposes S.R Γ σ see)

include formed valid

/-- Congruence checks only the late arguments, including any that the
functions will ignore. The two sides need not both synthesize. -/
theorem Domains.congr (path : Domains see T xs ds U) (passes : ∀ i ∈ ds, ok i = true)
    (test : Sound S.R Γ σ ok) (heads : Equal S.R Γ f g (subst σ T.erase)) :
    Equal S.R Γ (appSpine f (inputs σ xs)) (appSpine g (inputs σ xs)) (subst σ U.erase) := by
  induction path generalizing f g with
  | nil => exact heads
  | @pi T A B x xs ds U h _ ih =>
    obtain ⟨u,hu,change⟩ := valid T A B h (Typed.isType (Equal.typed heads formed).1 formed)
    have exposed := Derivable.convEq heads change hu
    have arg := test x A (passes _ List.mem_cons_self)
    have step := Derivable.appCong exposed (.refl arg)
    rw [← subst_inst0,← ATm.erase_inst0] at step
    exact ih (fun i hi => passes i (List.mem_cons_of_mem _ hi)) step

theorem apply_checked (done : advance see ok T xs = (U,[])) (test : Sound S.R Γ σ ok)
    (heads : Equal S.R Γ f g (subst σ T.erase)) :
    Equal S.R Γ (appSpine f (inputs σ xs)) (appSpine g (inputs σ xs)) (subst σ U.erase) := by
  obtain ⟨_,path,passes⟩ := complete.mp done
  exact path.congr formed valid passes test heads

/-- Even when advancing stops, the saved state compares the
partially applied methods at the very type needed to resume. -/
theorem retained (cut : advance see ok T xs = (U,rest)) (test : Sound S.R Γ σ ok)
    (heads : Equal S.R Γ f g (subst σ T.erase)) :
    ∃ used, xs = used ++ rest ∧ Stuck see ok U rest ∧
      Equal S.R Γ (appSpine f (inputs σ used)) (appSpine g (inputs σ used)) (subst σ U.erase) ∧
      ∀ tail, advance see ok T (used ++ tail) = advance see ok U tail := by
  obtain ⟨used,_,eq,path,passes,halt⟩ := boundary.mp cut
  exact ⟨used,eq,halt,path.congr formed valid passes test heads,path.resume passes⟩

end TypedApplications

theorem remainder (cut : advance see ok T xs = (U,rest)) : rest <:+ xs := by
  obtain ⟨used,_,eq,_⟩ := boundary.mp cut
  exact ⟨used,eq.symm⟩

/-- No accepted initial segment can pass the stopping point. This
also rules out skipping an invalid argument that is never forced. -/
theorem longest (cut : advance see ok T (xs ++ ys) = (U,rest))
    (initial : advance see ok T xs = (V,[])) : rest <:+ ys := by
  rw [extend initial] at cut
  exact remainder cut

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.LateArguments
