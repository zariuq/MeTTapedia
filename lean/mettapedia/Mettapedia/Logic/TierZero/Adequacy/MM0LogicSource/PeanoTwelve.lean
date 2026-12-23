module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoLeibniz

/-!
# `ax_12` for any number

MM0's axiom `ax_12` is `x = a -> p -> A. x (x = a -> p)` for a bound variable `x`. The Peano page has an unknown
number in place of the first `x`: `x = a -> p[x] -> A. y (y = a -> p[y])` (`pageTwelve`). `twelve_holds` derives this from
the axioms of the table, for all terms that are written with the operations of the table.

If `z` is a new variable, `z = x -> (p[x] <-> p[z])` holds because every operation respects equality
(`interchangeable_bind`, by induction on `p`). With `ax_12` for the variable `z` this gives the statement under the
hypothesis `z = x`, and every number is the value of a variable (`Arithmetic.witness`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (Instances Equality equation equations writtenAt writtenAtVar writtenBelow writtenAt_eq
  writtenAtVar_eq writtenBelow_eq written_eq two three)

/-! ## The arguments of a normal term -/

section
variable {signature : TermSignature} {defs : List (Nat × Definition.Body)} {W : Type} {e : W → List Nat × Nat}

/-- The argument of an operation of the table for one of its regular variables. -/
def argumentAt (arguments : Context) {Γ : List Nat} : (us : List Nat) →
    Args (ContextualFamily.signature (tableSignature signature) e) (us.map (argumentArity arguments)) Γ →
      (i : Fin us.length) → TableTerm signature e ((nameArity arguments us i).1 ++ Γ) (nameArity arguments us i).2
  | _ :: _, .cons x _, ⟨0, _⟩ => x
  | _ :: us, .cons _ xs, ⟨i + 1, h⟩ => argumentAt arguments us xs ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem each_argumentAt {P : {Γ : List Nat} → {s : Nat} → TableTerm signature e Γ s → Prop} (arguments : Context)
    {Γ : List Nat} : ∀ (us : List Nat)
      (xs : Args (ContextualFamily.signature (tableSignature signature) e) (us.map (argumentArity arguments)) Γ),
      EachArgument (S := ContextualFamily.signature (tableSignature signature) e) P xs → ∀ i, P (argumentAt arguments us xs i)
  | _ :: _, .cons _ _, each, ⟨0, _⟩ => each.1
  | _ :: us, .cons _ xs, each, ⟨i + 1, h⟩ => each_argumentAt arguments us xs each.2 ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem args_none {S : Signature} {as : List (List S.Srt × S.Srt)} (none : as = []) {Γ : List S.Srt} (xs ys : Args S as Γ) :
    xs = ys := by
  subst none
  cases xs
  cases ys
  rfl

variable {H : Sorts} {V : Type} {cs : List (Scheme H Constructor)} (L : Layout signature cs V) {Γ : List Nat}
  {Ω Δ : List (Ty H V)}

theorem Layout.bind_normal_arguments (arguments : Context) (σ : PageSub (L.names e) Ω Δ) (μ : VarMap L.map.sortMap Γ Ω) :
    ∀ (us : List Nat) (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e)
        (us.map (argumentArity arguments)) Γ),
      bindArgs (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) σ
          (mapArgs ((L.primitive defs).withFamily e) μ xs) =
        L.arguments arguments us fun i => bind (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (liftSub σ _)
          (L.normal (liftVarMap L.map.sortMap μ _) (argumentAt arguments us xs i))
  | [], .nil => rfl
  | _ :: us, .cons _ xs => congrArg (Args.cons _) (Layout.bind_normal_arguments arguments σ μ us xs)

/-- Terms for the variables of a normal operation, as the operation at what this gives for its arguments. -/
theorem Layout.bind_normal_operation (σ : PageSub (L.names e) Ω Δ) (μ : VarMap L.map.sortMap Γ Ω) {n : Nat}
    (o : Operation (primitives signature defs) n)
    (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e)
      ((regularPositions o.declaration.arguments).map (argumentArity o.declaration.arguments)) Γ) :
    bind (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) σ (L.normal μ (.op (.inl o) xs)) =
      L.applied (toTable o) fun i => bind (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (liftSub σ _)
        (L.normal (liftVarMap L.map.sortMap μ _) (argumentAt o.declaration.arguments _ xs i)) :=
  congrArg (Term.op (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (.inl (L.map.opMap (toTable o))))
    ((bindArgs_castArgsArity (T := ParametricSource.ParameterTerms (Terms cs) (L.names e)) _ σ _).trans
      (congrArg _ (L.bind_normal_arguments o.declaration.arguments σ μ _ xs)))

/-- A name without arguments mentions no variables. -/
theorem Layout.bind_normal_name (σ τ : PageSub (L.names e) Ω Δ) (μ : VarMap L.map.sortMap Γ Ω) {i : W} (none : (e i).1 = [])
    (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e)
      ((e i).1.map fun b => (([] : List Nat), b)) Γ) :
    bind (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) σ (L.normal μ (.op (.inr (.mk i)) xs)) =
      bind (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) τ (L.normal μ (.op (.inr (.mk i)) xs)) :=
  congrArg (Term.op (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (.inr (.mk i)))
    (args_none (show (((e i).1.map L.map.sortMap).map fun b => (([] : List (Ty H V)), b)) = [] by rw [none]; rfl) _ _)
end

namespace Peano
variable {V : Type} {B : Frame (Constructor.signature (Terms constructors) V)} {Ω Δ : List (Ty H V)}
  {D : Query Judged B → Prop}

/-! ## Operations respect equality -/

/-- A term below new variables. -/
def under : (bs : List (Ty H V)) → {s : Nat} → E B Ω s → E B (bs ++ Ω) s
  | [], _, t => t
  | _ :: bs, _, t => weaken (S := Sg B) (under bs t)

/-- **Every primitive operation of the table respects equality.** -/
theorem applied_congr (s : Arithmetic D) {h : E B Ω wff} {n : Nat} (o : Operation peano.termSignature n)
    (primitive : peano.definitions.lookup o.symbol = none) {θ θ' : Supply Λ o.declaration.arguments B Ω}
    (each : ∀ i, Interchangeable D (under ((unknowns o.declaration.arguments i).1.map Λ.map.sortMap) h)
      (unknowns o.declaration.arguments i).2 (θ i) (θ' i)) :
    Interchangeable D h n (Λ.applied o θ) (Λ.applied o θ') := by
  obtain ⟨f, d, known, rfl⟩ := o
  have small : f < 18 := terms_inside _ (lookup_mem known)
  replace primitive : peano.definitions.lookup f = none := primitive
  interval_cases f
  · obtain rfl : (⟨[may wff, may wff], wff, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    exact kernel! Interchangeable.im s (h := h) (p := kernel! θ (0 : Fin 2)) (p' := kernel! θ' (0 : Fin 2))
      (q := kernel! θ (1 : Fin 2)) (q' := kernel! θ' (1 : Fin 2)) (kernel! each (0 : Fin 2)) (kernel! each (1 : Fin 2))
  · obtain rfl : (⟨[may wff], wff, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    exact kernel! Interchangeable.no s (h := h) (p := kernel! θ (0 : Fin 1)) (p' := kernel! θ' (0 : Fin 1))
      (kernel! each (0 : Fin 1))
  · exact absurd primitive (by decide +kernel)
  · exact absurd primitive (by decide +kernel)
  · obtain rfl : (⟨[], wff, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    obtain rfl : θ = θ' := funext fun i => (show Fin 0 from i).elim0
    exact Interchangeable.refl s _ _
  · obtain rfl : (⟨[.bound nat, may wff {0}], wff, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    exact kernel! Interchangeable.al s (h := h) (p := kernel! θ (0 : Fin 1)) (p' := kernel! θ' (0 : Fin 1))
      (kernel! each (0 : Fin 1))
  · exact absurd primitive (by decide +kernel)
  · obtain rfl : (⟨[may nat, may nat], wff, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    exact kernel! Interchangeable.eq s (h := h) (a := kernel! θ (0 : Fin 2)) (a' := kernel! θ' (0 : Fin 2))
      (b := kernel! θ (1 : Fin 2)) (b' := kernel! θ' (1 : Fin 2)) (kernel! each (0 : Fin 2)) (kernel! each (1 : Fin 2))
  · exact absurd primitive (by decide +kernel)
  · exact absurd primitive (by decide +kernel)
  · obtain rfl : (⟨[.bound nat, may wff {0}], set, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    exact kernel! Interchangeable.ab s (h := h) (p := kernel! θ (0 : Fin 1)) (p' := kernel! θ' (0 : Fin 1))
      (kernel! each (0 : Fin 1))
  · obtain rfl : (⟨[may nat, may set], wff, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    exact kernel! Interchangeable.el s (h := h) (a := kernel! θ (0 : Fin 2)) (a' := kernel! θ' (0 : Fin 2))
      (A := kernel! θ (1 : Fin 2)) (A' := kernel! θ' (1 : Fin 2)) (kernel! each (0 : Fin 2)) (kernel! each (1 : Fin 2))
  · exact absurd primitive (by decide +kernel)
  · obtain rfl : (⟨[], nat, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    obtain rfl : θ = θ' := funext fun i => (show Fin 0 from i).elim0
    exact Interchangeable.refl s _ _
  · obtain rfl : (⟨[may nat], nat, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    exact kernel! Interchangeable.suc s (h := h) (a := kernel! θ (0 : Fin 1)) (a' := kernel! θ' (0 : Fin 1))
      (kernel! each (0 : Fin 1))
  · obtain rfl : (⟨[may set], nat, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    exact kernel! Interchangeable.the s (h := h) (A := kernel! θ (0 : Fin 1)) (A' := kernel! θ' (0 : Fin 1))
      (kernel! each (0 : Fin 1))
  · obtain rfl : (⟨[may nat, may nat], nat, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    exact kernel! Interchangeable.add s (h := h) (a := kernel! θ (0 : Fin 2)) (a' := kernel! θ' (0 : Fin 2))
      (b := kernel! θ (1 : Fin 2)) (b' := kernel! θ' (1 : Fin 2)) (kernel! each (0 : Fin 2)) (kernel! each (1 : Fin 2))
  · obtain rfl : (⟨[may nat, may nat], nat, ∅⟩ : TermDecl) = d := Option.some.inj ((by kernel_rfl : _ = _).trans known)
    exact kernel! Interchangeable.mul s (h := h) (a := kernel! θ (0 : Fin 2)) (a' := kernel! θ' (0 : Fin 2))
      (b := kernel! θ (1 : Fin 2)) (b' := kernel! θ' (1 : Fin 2)) (kernel! each (0 : Fin 2)) (kernel! each (1 : Fin 2))

/-! ## Equal numbers can replace each other -/

theorem lift_interchangeable (s : Arithmetic D) {Γ : List Nat} {μ : VarMap Λ.map.sortMap Γ Ω} {σ τ : PageSub B Ω Δ}
    {h : E B Δ wff} (each : ∀ k (v : Var Γ k), Interchangeable D h k (σ _ (μ k v)) (τ _ (μ k v))) :
    ∀ (bs : List Nat) (k : Nat) (v : Var (bs ++ Γ) k), Interchangeable D (under (bs.map Λ.map.sortMap) h) k
      (liftSub σ (bs.map Λ.map.sortMap) _ (liftVarMap Λ.map.sortMap μ bs k v))
      (liftSub τ (bs.map Λ.map.sortMap) _ (liftVarMap Λ.map.sortMap μ bs k v))
  | [], k, v => each k v
  | _ :: _, _, .zero => Interchangeable.refl s _ _
  | _ :: bs, k, .succ v => (lift_interchangeable s each bs k v).renamed fun _ v => .succ v

/-- **Replacing equals by equals in a term** that is written with the primitive operations of the table: if what is put
for its variables is equal under a hypothesis, the results are. The names of the frame have no arguments. -/
theorem interchangeable_bind {W : Type} {e : W → List Nat × Nat} {D : Query Judged (Λ.names (V := V) e) → Prop}
    (s : Arithmetic D) (ground : ∀ i, (e i).1 = []) {Γ : List Nat} {n : Nat}
    (t : TableTerm (primitives peano.termSignature peano.definitions) e Γ n) :
    ∀ {Ω Δ : List (Ty H V)} (μ : VarMap Λ.map.sortMap Γ Ω) (σ τ : PageSub (Λ.names e) Ω Δ) (h : E (Λ.names e) Δ wff),
      (∀ k (v : Var Γ k), Interchangeable D h k (σ _ (μ k v)) (τ _ (μ k v))) →
        Interchangeable D h n (bind (S := Sg (Λ.names e)) σ (Λ.normal μ t)) (bind (S := Sg (Λ.names e)) τ (Λ.normal μ t)) := by
  refine termInduction (S := ContextualFamily.signature (tableSignature (primitives peano.termSignature peano.definitions)) e)
    (P := fun {Γ n} t => ∀ {Ω Δ : List (Ty H V)} (μ : VarMap Λ.map.sortMap Γ Ω) (σ τ : PageSub (Λ.names e) Ω Δ)
      (h : E (Λ.names e) Δ wff), (∀ k (v : Var Γ k), Interchangeable D h k (σ _ (μ k v)) (τ _ (μ k v))) →
        Interchangeable D h n (bind (S := Sg (Λ.names e)) σ (Λ.normal μ t)) (bind (S := Sg (Λ.names e)) τ (Λ.normal μ t)))
    (fun v _ _ _ _ _ _ hyp => hyp _ v) (fun {Γ n} o xs each _ _ μ σ τ h hyp => ?_) t
  match n, o, xs, each with
  | _, .inl o, xs, each =>
    refine cast (congrArg₂ (Interchangeable D h _) (Λ.bind_normal_operation σ μ o xs).symm
      (Λ.bind_normal_operation τ μ o xs).symm) ?_
    exact applied_congr s (toTable o) (primitives_iff.mp o.known).1 fun i =>
      each_argumentAt o.declaration.arguments _ xs each i (liftVarMap Λ.map.sortMap μ _) _ _ _
        (lift_interchangeable s hyp _)
  | _, .inr (.mk i), xs, _ =>
    refine cast (congrArg (Interchangeable D h _ _) (Λ.bind_normal_name σ τ μ (ground i) xs)) ?_
    exact Interchangeable.refl s _ _

/-! ## The axiom -/

open Arithmetic (next inner)

/-- The new variable, for the bound variable of `ax_12`. -/
def newOnly : VarMap (Λ.map (V := V)).sortMap ([nat] ++ []) (sortOf nat :: Ω)
  | _, .zero => .zero

theorem miss_next {n : Nat} (t : E B Ω n) : countVar (S := Sg B) (.zero : Var (sortOf nat :: Ω) (sortOf nat)) (up t) = 0 :=
  countVar_rename_of_miss (S := Sg B) (next (B := B)) .zero (fun _ _ => rfl) t

theorem miss_inner (p : E B (sortOf nat :: Ω) wff) :
    countVar (S := Sg B) (.succ .zero : Var (sortOf nat :: sortOf nat :: Ω) (sortOf nat)) (inner p) = 0 :=
  countVar_rename_of_miss (S := Sg B) (liftRen (next (B := B)) [sortOf nat]) (.succ .zero)
    (fun _ v => by cases v <;> rfl) p

/-- A number and a formula with an argument for the unknowns of `ax_12`. -/
def twelveSupply (a : E B Ω nat) (p : E B (sortOf nat :: Ω) wff) : Supply Λ [.bound nat, may nat, may wff {0}] B Ω :=
  two (kernel! a) (kernel! p)

/-- What is supplied to `ax_12` does not mention the variable that it binds. -/
theorem twelve_disjoint (a : E B Ω nat) (p : E B (sortOf nat :: Ω) wff) :
    Disjoint (arguments := [.bound nat, may nat, may wff {0}]) (parameters := [0]) Λ
      (twelveSupply (up a) (inner p)) (newOnly (Ω := Ω)) where
  different v v' := by
    cases v with
    | zero => cases v' with
      | zero => kernel_rfl
      | succ v => exact nomatch v
    | succ v => exact nomatch v
  absent i _ v := by
    cases v with
    | zero =>
      have both : ∀ i : Fin 2, (match i with
          | 0 => countVar (S := Sg B) (.zero : Var (sortOf nat :: Ω) (sortOf nat)) (up a) = 0
          | 1 => countVar (S := Sg B) (.succ .zero : Var (sortOf nat :: sortOf nat :: Ω) (sortOf nat)) (inner p) = 0) := by
        intro i
        match i with
        | 0 => exact miss_next a
        | 1 => exact miss_inner p
      match i with
      | (0 : Fin 2) => exact kernel! both 0
      | (1 : Fin 2) => exact kernel! both 1
    | succ v => exact nomatch v

theorem inst_inner (p : E B (sortOf nat :: Ω) wff) : inst (S := Sg B) (c := sortOf nat) (inner p) (.var .zero) = p :=
  (bind_rename (S := Sg B) (liftRen (next (B := B)) [sortOf nat]) _ p).trans
    ((congrArg (fun σ => bind (S := Sg B) σ p) (funext fun _ => funext fun v => by cases v <;> rfl)).trans
      (bind_id (S := Sg B) p))

/-- MM0's `ax_12` for a new variable. -/
theorem ax_12 (written : (tablePage.Written Λ B).Holds D) (a : E B Ω nat) (p : E B (sortOf nat :: Ω) wff) :
    Holds D (Im (Eq new (up a)) (Im p (Al (Im (Eq new (up (up a))) (inner p))))) := fun hs => by
  have found : (axiomOf 12).isSome = true := by kernel_rfl
  have premises : ((axiomOf 12).get found).premises = [] := by kernel_rfl
  have h := written _ _ (.axiom (c := (axiomOf 12).get found) (Ω := sortOf nat :: Ω)
    (mem_table_axioms.mpr ⟨12, (Option.some_get _).symm⟩) hs
    (kernel! twelveSupply (up a) (inner p)) (kernel! newOnly (Ω := Ω)) (kernel! twelve_disjoint a p))
    (by rw [premises]; simp)
  have h : D ⟨sortOf nat :: Ω, hs, theoremOf (Im (Eq new (FamilyFormation.written (up a)))
    (Im (writtenAt (a := sortOf nat) (.var .zero) (inner p)) (Al (Im (Eq new (writtenBelow (sortOf nat) (up a))) (writtenAtVar (inner p))))))⟩ :=
    kernel! h
  rw [written_eq, writtenAt_eq, writtenBelow_eq, writtenAtVar_eq, inst_inner] at h
  exact h

/-- A formula about a number, at a number. -/
abbrev instanceAt (p : E B (sortOf nat :: Ω) wff) (x : E B Ω nat) : E B Ω wff :=
  inst (S := Sg B) (c := sortOf nat) p x

/-- A term for the first of the variables. -/
def first (x : E B Ω nat) : PageSub B (sortOf nat :: Ω) (sortOf nat :: Ω)
  | _, .zero => up x
  | _, .succ v => .var (.succ v)

theorem bind_first (x : E B Ω nat) (p : E B (sortOf nat :: Ω) wff) :
    bind (S := Sg B) (first x) p = up (instanceAt p x) :=
  Eq.trans (congrArg (fun σ => bind (S := Sg B) σ p) (funext fun _ => funext fun v => by cases v <;> rfl))
    (rename_bind (S := Sg B) (extend (S := Sg B) (c := sortOf nat) x) (next (B := B)) p).symm

theorem twelve_of_replaced (s : Arithmetic D) {p : E B (sortOf nat :: Ω) wff} {x : E B Ω nat} (a : E B Ω nat)
    (replaced : Holds D (Im (Eq new (up x)) (Iff (bind (S := Sg B) (first x) p) p))) :
    Holds D (Im (Eq x a) (Im (instanceAt p x) (Al (Im (Eq new (up a)) p)))) := by
  rw [bind_first] at replaced
  refine s.witness (a := x) (s.taut fun e t => ?_)
  have above : up (Im (Eq x a) (Im (instanceAt p x) (Al (Im (Eq new (up a)) p)))) =
      Im (Eq (up x) (up a)) (Im (up (instanceAt p x)) (Al (Im (Eq new (up (up a))) (inner p)))) := by
    rw [up, weaken, rename_Im, rename_Im, rename_Eq, rename_Al, rename_Im, rename_Eq, rename_up]
    rfl
  rw [above]
  have h₁ := t.of (ax_12 s.written a p)
  have h₂ := t.of replaced
  have h₃ := t.of (s.eq_trans new (up x) (up a))
  simp only [t.im, s.iff t] at *
  exact fun same equal holds => h₁ (h₃ same equal) ((h₂ same).mp holds)

/-- The formula is written with the primitive operations of the table. -/
def Primitive {W : Type} {e : W → List Nat × Nat} (p : E (Λ.names (V := V) e) (sortOf nat :: Ω) wff) : Prop :=
  ∃ (Γ : List Nat) (μ : VarMap Λ.map.sortMap Γ Ω)
    (t : TableTerm (primitives peano.termSignature peano.definitions) e (nat :: Γ) wff),
      Λ.normal (liftVarMap Λ.map.sortMap μ [nat]) t = p

/-- **`ax_12` for any number**: `x = a -> p[x] -> A. y (y = a -> p[y])`, if `p` is written with the primitive
operations of the table. -/
theorem twelve_holds {W : Type} {e : W → List Nat × Nat} {D : Query Judged (Λ.names (V := V) e) → Prop}
    (s : Arithmetic D) (ground : ∀ i, (e i).1 = []) {p : E (Λ.names (V := V) e) (sortOf nat :: Ω) wff}
    (primitive : Primitive p) (x a : E (Λ.names e) Ω nat) :
    Holds D (Im (Eq x a) (Im (instanceAt p x) (Al (Im (Eq new (up a)) p)))) := by
  obtain ⟨Γ, μ, t, rfl⟩ := primitive
  have each : ∀ k (v : Var (nat :: Γ) k), Interchangeable D (Eq new (up x)) k
      (first x _ (liftVarMap Λ.map.sortMap μ [nat] k v)) (.var (liftVarMap Λ.map.sortMap μ [nat] k v)) := fun k v => by
    cases v with
    | zero =>
      intro _ ρ
      have h : Holds D (Im (Eq (rename ρ new) (rename ρ (up x))) (Eq (rename ρ (up x)) (rename ρ new))) := s.eq_symm _ _
      rw [← rename_Eq] at h
      exact h
    | succ v => exact Interchangeable.refl s _ _
  have replaced : Holds D _ := interchangeable_bind s ground t (Ω := sortOf nat :: Ω) (liftVarMap Λ.map.sortMap μ [nat])
    (first x) (fun _ v => .var v) (Eq new (up x)) each _ fun _ v => v
  rw [rename_id, rename_id, rename_id, bind_id] at replaced
  exact twelve_of_replaced s a replaced

end Peano

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
