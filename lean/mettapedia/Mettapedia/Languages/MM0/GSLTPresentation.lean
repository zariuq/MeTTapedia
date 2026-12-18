module

public import Mettapedia.GSLT.Compilation.Correctness.Presentation
public import Mettapedia.Languages.MM0.Kernel.ProofChecking
public import Mettapedia.Languages.MM0.Kernel.DefinitionFreeConversion
public import Mettapedia.Languages.MM0.Kernel.TheoryAdmission

/-!
# MM0 theories as GSLT presentations

Every definition-free well-formed MM0 table `T : Kernel.Theory` (with no return-type
dependencies on term declarations) induces a second-order GSLT `Presentation`:

* **Sorts (`MM0Sort T`)**: the declared sorts of `T`.
* **Operations (`MM0Op T`)**: the declared term constructors of `T`, with MM0 `.bound`
  arguments turned into **native GSLT binders** on every `.regular` argument whose
  dependency set lists them (so `lam` and `pi` have GSLT arity `[([], expr), ([expr], expr)]`,
  and `subst` has `[([], expr), ([expr], expr), ([], expr)]`).
* **Judgments (`MM0Head T`)**: the declared provable sorts of `T`, each taking one
  expression of that sort in an ambient object context `Γ` (target bound variables)
  and an ambient `Frame` `B` (target regular variables with their declared bound
  dependencies).
* **Rules (`mm0Presentation T`)**:
  - each declared axiom of `T`, instantiated at every ambient object context `Γ` and
    every injective assignment of its bound formals into `Γ`, with its regular formals
    as `Frame` unknowns whose parameter contexts exclude forbidden bound variables
    (enforcing MM0's disjoint-variable condition intrinsically);
  - MM0's dummy-variable elimination rule for every non-strict, non-free sort `s`
    (matching `Kernel.Admission.proofContext`);
  - optional local hypothesis rules (`withHypotheses`) for theorem hypotheses.

Why literal `Kernel.Derives ↔ Presentation.Holds` fails in general when MM0 bound
arguments become native GSLT binders: MM0's `Preterm` does not alpha-equate binders
and `Kernel.Preterm.HasVar` counts syntactic occurrences *including* bound occurrences
(`Occurs.hasVar_of_bound`). Two concrete counterexamples are formalized alongside the
concrete `core.mm0 + alpha.mm0` equivalence in
`Mettapedia/Languages/MM0/LeanLogic/GSLTEquivalence.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.GSLTPresentation

open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity Ren Sub
  rename renameArgs weaken weakenVar liftRen liftSub argsToSub
  rename_id rename_comp bind_id bind_rename rename_bind bind_comp sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator
  instantiate instantiateArgs instantiate_rename instantiate_generator instantiate_identity
  instantiate_comp Judgment Operator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.Languages.MM0.Kernel

/-! ## Decidable well-formedness of an MM0 table for GSLT reading -/

/-- Check that every declared sort, term, and theorem in `T` is well-formed,
`T` is definition-free, and no term declaration leaks a bound variable into its
return-type dependencies. -/
def tableWF (T : Theory) : Bool :=
  T.definitions.isEmpty &&
  (T.sorts.map Prod.fst).Nodup &&
  (T.terms.map Prod.fst).Nodup &&
  (T.theorems.map Prod.fst).Nodup &&
  T.terms.all (fun p => TermDecl.check T.sortSignature p.2 && decide (p.2.dependencies = ∅)) &&
  T.theorems.all (fun p => TheoremDecl.check T.sortSignature T.termSignature p.2)

/-- Every term in `T` has no `.bound` arguments (first-order / binder-free MM0 table). -/
def isBinderFree (T : Theory) : Bool :=
  T.terms.all fun p => p.2.arguments.all fun b => match b with
    | .bound _ => false
    | .regular _ _ => true

/-! ## Sorts, bound-position indexing, and binding signature -/

/-- A declared sort of an MM0 table `T`. -/
abbrev MM0Sort (T : Theory) : Type := { s : Nat // (T.sortSignature s).isSome = true }

/-- Look up a sort index as a declared `MM0Sort T`. -/
def mkSort? (T : Theory) (s : Nat) : Option (MM0Sort T) :=
  if h : (T.sortSignature s).isSome = true then some ⟨s, h⟩ else none

theorem mkSort?_eq_some {T : Theory} {s : Nat} {ms : MM0Sort T}
    (h : mkSort? T s = some ms) : ms.val = s := by
  unfold mkSort? at h
  split at h
  · cases h; rfl
  · cases h

theorem mkSort?_of_isSome {T : Theory} {s : Nat} (h : (T.sortSignature s).isSome = true) :
    mkSort? T s = some ⟨s, h⟩ := by
  simp [mkSort?, h]

/-- Positions of `.bound` binders in a context, in ascending order. -/
def boundPositions (ctx : Context) : List Nat :=
  (List.range ctx.length).filter (Context.isBound ctx)

/-- Positions of `.regular` binders in a context, in ascending order. -/
def regularPositions (ctx : Context) : List Nat :=
  (List.range ctx.length).filter (fun i => !Context.isBound ctx i)

/-- Bound positions of `ctx` belonging to `deps`, in ascending order. -/
def boundDeps (ctx : Context) (deps : Finset Nat) : List Nat :=
  (boundPositions ctx).filter (fun i => decide (i ∈ deps))

/-- Sorts of a list of context positions. -/
def positionsSorts? (T : Theory) (ctx : Context) (ps : List Nat) : Option (List (MM0Sort T)) :=
  ps.mapM fun i => (ctx[i]?).bind fun b => mkSort? T b.sort

/-- GSLT argument arities of an MM0 term declaration: one entry `(bs, s)` per
`.regular s deps` argument, where `bs` lists the sorts of `boundDeps td.arguments deps`. -/
def termArity? (T : Theory) (td : TermDecl) : Option (List (List (MM0Sort T) × MM0Sort T)) :=
  td.arguments.foldr
    (fun b acc =>
      match b with
      | .bound _ => acc
      | .regular s deps => do
          let bs ← positionsSorts? T td.arguments (boundDeps td.arguments deps)
          let ms ← mkSort? T s
          let rest ← acc
          pure ((bs, ms) :: rest))
    (some [])

/-- A declared MM0 term constructor of result sort `s`. -/
structure MM0Op (T : Theory) (s : MM0Sort T) where
  id : Nat
  decl : TermDecl
  found : T.termSignature id = some decl
  retSort : decl.resultSort = s.val
  arity : List (List (MM0Sort T) × MM0Sort T)
  arityOk : termArity? T decl = some arity

theorem MM0Op.ext {T : Theory} {s : MM0Sort T} {o₁ o₂ : MM0Op T s}
    (h : o₁.id = o₂.id) : o₁ = o₂ := by
  cases o₁ with
  | mk id₁ d₁ f₁ r₁ a₁ ao₁ =>
    cases o₂ with
    | mk id₂ d₂ f₂ r₂ a₂ ao₂ =>
      dsimp only at h
      subst h
      have hd : d₁ = d₂ := Option.some.inj (f₁.symm.trans f₂)
      subst hd
      have ha : a₁ = a₂ := Option.some.inj (ao₁.symm.trans ao₂)
      subst ha
      rfl

/-- **The GSLT binding signature of an MM0 table**: declared sorts go to sorts,
declared term constructors go to operations with MM0 bound arguments as native binders. -/
def mm0Sig (T : Theory) : Signature where
  Srt := MM0Sort T
  Op := MM0Op T
  arity o := o.arity

instance instDecidableEqMM0SigSrt (T : Theory) : DecidableEq (mm0Sig T).Srt :=
  inferInstanceAs (DecidableEq (MM0Sort T))

/-- A declared provable sort of `T` (a judgment head of `mm0Presentation T`). -/
abbrev MM0Head (T : Theory) : Type :=
  { s : MM0Sort T // ∃ info, T.sortSignature s.val = some info ∧ info.provable = true }

/-- Each provable sort is a unary judgment taking a term of that sort. -/
def mm0JudgeArity (T : Theory) (h : MM0Head T) : List (MetaArity (mm0Sig T)) :=
  [([], h.val)]

/-- A non-strict, non-free declared sort (eligible for MM0 dummy variables). -/
def DummyAllowed (T : Theory) (s : MM0Sort T) : Prop :=
  ∃ info, T.sortSignature s.val = some info ∧ info.strict = false ∧ info.free = false

/-! ## General variable environments -/

/-- A partial map from MM0 context variable indices to intrinsically-typed GSLT variables. -/
abbrev VarEnv (S : Signature) (Γ : Ctx S) : Type :=
  Nat → Option (Σ s : S.Srt, Var Γ s)

namespace VarEnv

variable {S : Signature}

def empty : VarEnv S [] := fun _ => none

def mapRen {Γ Δ : Ctx S} (r : Ren S Γ Δ) (ρ : VarEnv S Γ) : VarEnv S Δ :=
  fun i => (ρ i).map fun ⟨s, v⟩ => ⟨s, r s v⟩

/-- Push a single bound variable `(x, s)` onto `ρ`. -/
def cons {Γ : Ctx S} (x : Nat) (s : S.Srt) (ρ : VarEnv S Γ) : VarEnv S (s :: Γ) :=
  fun i => if i = x then some ⟨s, .zero⟩ else (ρ i).map fun ⟨s', v⟩ => ⟨s', .succ v⟩

/-- Push a list of newly bound MM0 variables `(x, s)` onto `ρ`, innermost-first matching
`xs.map Prod.snd ++ Γ`. -/
def extend {Γ : Ctx S} :
    (xs : List (Nat × S.Srt)) → VarEnv S Γ → VarEnv S (xs.map Prod.snd ++ Γ)
  | [], ρ => ρ
  | (x, s) :: xs, ρ => cons x s (extend xs ρ)

theorem mapRen_id {Γ : Ctx S} (ρ : VarEnv S Γ) :
    mapRen (fun _ v => v) ρ = ρ := by
  funext i
  unfold mapRen
  cases ρ i <;> rfl

theorem mapRen_comp {Γ Δ Θ : Ctx S} (r₁ : Ren S Γ Δ) (r₂ : Ren S Δ Θ) (ρ : VarEnv S Γ) :
    mapRen r₂ (mapRen r₁ ρ) = mapRen (fun s v => r₂ s (r₁ s v)) ρ := by
  funext i
  unfold mapRen
  cases ρ i <;> rfl

theorem mapRen_cons {Γ Δ : Ctx S} (r : Ren S Γ Δ) (x : Nat) (s : S.Srt) (ρ : VarEnv S Γ) :
    mapRen (liftRen r [s]) (cons x s ρ) = cons x s (mapRen r ρ) := by
  funext i
  simp only [cons, mapRen]
  split
  · rfl
  · cases ρ i <;> rfl

theorem mapRen_extend {Γ Δ : Ctx S} (r : Ren S Γ Δ) (ρ : VarEnv S Γ) :
    ∀ (xs : List (Nat × S.Srt)),
      mapRen (liftRen r (xs.map Prod.snd)) (extend xs ρ) = extend xs (mapRen r ρ)
  | [] => rfl
  | (x, s) :: xs => by
      funext i
      simp only [extend, cons, mapRen]
      split
      · rfl
      · have ih := congrFun (mapRen_extend r ρ xs) i
        simp only [mapRen] at ih
        rw [← ih]
        cases extend xs ρ i <;> rfl

end VarEnv

/-! ## Spine decomposition of MM0 preterms -/

/-- Decompose a curried application spine `applyArgs head args` into `(head, args)`. -/
def spineAux : Preterm → List Preterm → Preterm × List Preterm
  | .app f a, acc => spineAux f (a :: acc)
  | h, acc => (h, acc)

def spine (e : Preterm) : Preterm × List Preterm := spineAux e []

theorem spineAux_applyArgs (h : Preterm) (args acc : List Preterm) :
    spineAux (Preterm.applyArgs h args) acc = spineAux h (args ++ acc) := by
  induction args generalizing h acc with
  | nil => rfl
  | cons a rest ih =>
      simp only [Preterm.applyArgs, ih, spineAux, List.cons_append]

theorem spine_applyArgs_term (tid : Nat) (args : List Preterm) :
    spine (Preterm.applyArgs (.term tid) args) = (.term tid, args) := by
  unfold spine
  rw [spineAux_applyArgs]
  simp [spineAux]

theorem spine_var (i : Nat) : spine (.var i) = (.var i, []) := rfl

/-- Computable node count of a `Preterm` (avoids `sizeOf` in executable definitions). -/
def pretermSize : Preterm → Nat
  | .var _ => 1
  | .term _ => 1
  | .app f a => pretermSize f + pretermSize a + 1

theorem spineAux_pretermSize_lt (n : Nat) (e : Preterm) (acc : List Preterm)
    (he : pretermSize e ≤ n) (hacc : ∀ a ∈ acc, pretermSize a < n) :
    ∀ a ∈ (spineAux e acc).2, pretermSize a < n := by
  induction e generalizing acc with
  | var _ => exact hacc
  | term _ => exact hacc
  | app f x ihf _ =>
      simp only [spineAux]
      apply ihf
      · simp only [pretermSize] at he; omega
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hmem
        · simp only [pretermSize] at he; omega
        · exact hacc a hmem

theorem spine_arg_pretermSize_lt (e a : Preterm) (ha : a ∈ (spine e).2) :
    pretermSize a < pretermSize e :=
  spineAux_pretermSize_lt (pretermSize e) e [] (Nat.le_refl _) (by simp) a ha

/-! ## Reading MM0 preterms into `Term (signature (mm0Sig T) B.arity) Γ s` -/

/-- Target regular-variable table: maps an MM0 context index of a `.regular` binder
to a `Frame` unknown in `B` together with the exact list of MM0 bound-variable
indices supplying `(B.arity name).1`. -/
abbrev RegMap (T : Theory) (B : Frame (mm0Sig T)) : Type :=
  Nat → Option (Σ _ : B.Names, List Nat)

/-- Look up a list of MM0 bound-variable indices in `env` and check that their sorts
match `bs`, producing a GSLT argument list `Args _ (bs.map (([], ·))) Γ`. -/
def lookupVarArgs {S : Signature} {V : Type} {decl : V → MetaArity S} {Γ : Ctx S}
    [DecidableEq S.Srt] (env : VarEnv S Γ) :
    (bs : List S.Srt) → List Nat → Option (Args (signature S decl) (bs.map fun s => ([], s)) Γ)
  | [], [] => some .nil
  | s :: bs, i :: is => do
      let ⟨s', v⟩ ← env i
      if h : s' = s then
        let rest ← lookupVarArgs env bs is
        some (.cons (h ▸ Term.var v) rest)
      else none
  | _, _ => none

theorem renameArgs_lookupVarArgs {S : Signature} {V : Type} {decl : V → MetaArity S}
    {Γ Δ : Ctx S} [DecidableEq S.Srt] (r : Ren S Γ Δ) (env : VarEnv S Γ) :
    ∀ (bs : List S.Srt) (is : List Nat)
      (args : Args (signature S decl) (bs.map fun s => ([], s)) Γ),
      lookupVarArgs env bs is = some args →
      lookupVarArgs (VarEnv.mapRen r env) bs is =
        some (renameArgs (S := signature S decl) r args)
  | [], [], args, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | s :: bs, i :: is, args, h => by
      simp only [lookupVarArgs, Bind.bind, Option.bind] at h
      cases he : env i with
      | none => simp [he] at h
      | some sv =>
          rcases sv with ⟨s', v⟩
          simp only [he] at h
          by_cases hs : s' = s
          · subst hs
            simp only [↓reduceDIte] at h
            cases hrest : lookupVarArgs (S := S) (decl := decl) env bs is with
            | none => rw [hrest] at h; cases h
            | some rest =>
                rw [hrest] at h
                cases h
                have ih := renameArgs_lookupVarArgs r env bs is rest hrest
                simp [lookupVarArgs, VarEnv.mapRen, he, ih, renameArgs, rename, liftRen]
          · simp [hs] at h

/-- Extract the supplied MM0 bound variables `k ↦ (x_k, s_k)` for `.bound` slots of a term. -/
def collectBoundArgs (T : Theory) :
    Nat → Context → List Preterm → Option (List (Nat × Nat × MM0Sort T))
  | _, [], [] => some []
  | pos, .bound s :: bs, .var x :: args => do
      let ms ← mkSort? T s
      let rest ← collectBoundArgs T (pos + 1) bs args
      some ((pos, x, ms) :: rest)
  | pos, .regular _ _ :: bs, _ :: args =>
      collectBoundArgs T (pos + 1) bs args
  | _, _, _ => none

/-- Extract the regular-slot arguments paired with their `boundDeps` lists. -/
def collectRegularArgs (td : TermDecl) :
    Context → List Preterm → Option (List (Finset Nat × Preterm))
  | [], [] => some []
  | .bound _ :: bs, _ :: args => collectRegularArgs td bs args
  | .regular _ deps :: bs, a :: args => do
      let rest ← collectRegularArgs td bs args
      some ((deps, a) :: rest)
  | _, _ => none

theorem collectRegularArgs_mem (td : TermDecl) :
    ∀ {bs : Context} {args : List Preterm} {out : List (Finset Nat × Preterm)},
      collectRegularArgs td bs args = some out →
      ∀ p ∈ out, p.2 ∈ args := by
  intro bs
  induction bs with
  | nil =>
      intro args out h p hp
      cases args with
      | nil => cases h; cases hp
      | cons _ _ => cases h
  | cons b bs ih =>
      intro args out h p hp
      cases args with
      | nil => cases b <;> cases h
      | cons a args =>
          cases b with
          | bound _ =>
              exact List.mem_cons_of_mem _ (ih h p hp)
          | regular _ deps =>
              simp only [collectRegularArgs, Bind.bind, Option.bind] at h
              cases hr : collectRegularArgs td bs args with
              | none => simp [hr] at h
              | some rest =>
                  simp only [hr, Option.some.injEq] at h
                  subst out
                  rcases List.mem_cons.mp hp with rfl | hmem
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ih hr p hmem)

/-- Match `boundDeps td.arguments deps` against the collected bound arguments, checking
that the resulting sort list equals the declared `bs`. -/
def buildBinderList {T : Theory} (bargs : List (Nat × Nat × MM0Sort T)) :
    (bs : List (MM0Sort T)) → List Nat → Option (List (Nat × MM0Sort T))
  | [], [] => some []
  | s :: bs, k :: ks => do
      let (x, s') ← bargs.lookup k
      if s' = s then
        let rest ← buildBinderList bargs bs ks
        some ((x, s) :: rest)
      else none
  | _, _ => none

theorem buildBinderList_map_snd {T : Theory} (bargs : List (Nat × Nat × MM0Sort T)) :
    ∀ {bs : List (MM0Sort T)} {ks : List Nat} {xs : List (Nat × MM0Sort T)},
      buildBinderList bargs bs ks = some xs → xs.map Prod.snd = bs
  | [], [], _, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | s :: bs, k :: ks, xs, h => by
      simp only [buildBinderList, Bind.bind, Option.bind] at h
      cases hl : bargs.lookup k with
      | none => simp [hl] at h
      | some p =>
          rcases p with ⟨x, s'⟩
          simp only [hl] at h
          by_cases hs : s' = s
          · subst hs
            simp only [↓reduceIte] at h
            cases hr : buildBinderList bargs bs ks with
            | none => simp [hr] at h
            | some rest =>
                simp only [hr, Option.some.injEq] at h
                subst xs
                simp [buildBinderList_map_snd bargs hr]
          · simp [hs] at h

/-! ### Declarative reading relation `ReadsTerm` and computable `readTerm` -/

mutual

/-- Independent structural relation: MM0 `Preterm` `e` reads in `(regMap, env)` as
the GSLT term `t` of sort `s`. -/
inductive ReadsTerm {T : Theory} {B : Frame (mm0Sig T)} (regMap : RegMap T B) :
    {Γ : Ctx (mm0Sig T)} → VarEnv (mm0Sig T) Γ → Preterm →
    (s : MM0Sort T) → Term (signature (mm0Sig T) B.arity) Γ s → Prop where
  | bvar {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {i : Nat} {s : MM0Sort T}
      {v : Var Γ s} :
      env i = some ⟨s, v⟩ →
      ReadsTerm regMap env (.var i) s (.var v)
  | rvar {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {i : Nat}
      {name : B.Names} {depIdxs : List Nat}
      {vargs : Args (signature (mm0Sig T) B.arity) ((B.arity name).1.map fun s => ([], s)) Γ} :
      env i = none →
      regMap i = some ⟨name, depIdxs⟩ →
      lookupVarArgs (S := mm0Sig T) (decl := B.arity) env (B.arity name).1 depIdxs = some vargs →
      ReadsTerm regMap env (.var i) (B.arity name).2 (.op (.inr (.mk name)) vargs)
  | term {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {s : MM0Sort T}
      (op : MM0Op T s) {args : List Preterm}
      {bargs : List (Nat × Nat × MM0Sort T)} {rargs : List (Finset Nat × Preterm)}
      {gargs : Args (signature (mm0Sig T) B.arity) op.arity Γ} :
      collectBoundArgs T 0 op.decl.arguments args = some bargs →
      collectRegularArgs op.decl op.decl.arguments args = some rargs →
      ReadsArgs regMap env op.decl bargs op.arity rargs gargs →
      ReadsTerm regMap env (Preterm.applyArgs (.term op.id) args) s (.op (.inl op) gargs)

/-- Reading the regular arguments of an MM0 term constructor under their native binders. -/
inductive ReadsArgs {T : Theory} {B : Frame (mm0Sig T)} (regMap : RegMap T B) :
    {Γ : Ctx (mm0Sig T)} → VarEnv (mm0Sig T) Γ →
    (td : TermDecl) → List (Nat × Nat × MM0Sort T) →
    (as : List (List (MM0Sort T) × MM0Sort T)) → List (Finset Nat × Preterm) →
    Args (signature (mm0Sig T) B.arity) as Γ → Prop where
  | nil {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
      {td : TermDecl} {bargs : List (Nat × Nat × MM0Sort T)} :
      ReadsArgs regMap env td bargs [] [] .nil
  | cons {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
      {td : TermDecl} {bargs : List (Nat × Nat × MM0Sort T)}
      {bs : List (MM0Sort T)} {s : MM0Sort T} {as : List (List (MM0Sort T) × MM0Sort T)}
      {deps : Finset Nat} {arg : Preterm} {rs : List (Finset Nat × Preterm)}
      {xs : List (Nat × MM0Sort T)}
      {t : Term (signature (mm0Sig T) B.arity) ((xs.map Prod.snd : Ctx (mm0Sig T)) ++ Γ) s}
      {rest : Args (signature (mm0Sig T) B.arity) as Γ}
      (hbl : buildBinderList bargs bs (boundDeps td.arguments deps) = some xs)
      (hhead : ReadsTerm regMap (VarEnv.extend xs env) arg s t)
      (htail : ReadsArgs regMap env td bargs as rs rest) :
      ReadsArgs regMap env td bargs ((bs, s) :: as) ((deps, arg) :: rs)
        (.cons (buildBinderList_map_snd bargs hbl ▸ t) rest)

end

mutual

/-- Fuel-indexed executable preterm reader matching `ReadsTerm`. -/
def readTermFuel {T : Theory} {B : Frame (mm0Sig T)} (regMap : RegMap T B) :
    Nat → {Γ : Ctx (mm0Sig T)} → VarEnv (mm0Sig T) Γ → Preterm →
    Option (Σ s : MM0Sort T, Term (signature (mm0Sig T) B.arity) Γ s)
  | 0, _, _, _ => none
  | fuel + 1, _, env, e =>
      match spine e with
      | (.var i, []) =>
          match env i with
          | some ⟨s, v⟩ => some ⟨s, .var v⟩
          | none =>
              match regMap i with
              | some ⟨name, depIdxs⟩ => do
                  let vargs ← lookupVarArgs (S := mm0Sig T) (decl := B.arity) env (B.arity name).1 depIdxs
                  some ⟨(B.arity name).2, .op (.inr (.mk name)) vargs⟩
              | none => none
      | (.term tid, args) =>
          match htd : T.termSignature tid with
          | none => none
          | some td =>
              match hret : mkSort? T td.resultSort, har : termArity? T td with
              | some retSort, some ar =>
                  match collectBoundArgs T 0 td.arguments args,
                        collectRegularArgs td td.arguments args with
                  | some bargs, some rargs => do
                      let gargs ← readArgsFuel regMap fuel env td bargs ar rargs
                      let op : MM0Op T retSort :=
                        ⟨tid, td, htd, (mkSort?_eq_some hret).symm, ar, har⟩
                      some ⟨retSort, .op (.inl op) gargs⟩
                  | _, _ => none
              | _, _ => none
      | _ => none

def readArgsFuel {T : Theory} {B : Frame (mm0Sig T)} (regMap : RegMap T B) :
    Nat → {Γ : Ctx (mm0Sig T)} → VarEnv (mm0Sig T) Γ →
    (td : TermDecl) → (bargs : List (Nat × Nat × MM0Sort T)) →
    (as : List (List (MM0Sort T) × MM0Sort T)) → List (Finset Nat × Preterm) →
    Option (Args (signature (mm0Sig T) B.arity) as Γ)
  | _, _, _, _, _, [], [] => some .nil
  | 0, _, _, _, _, _ :: _, _ :: _ => none
  | fuel + 1, _, env, td, bargs, (bs, s) :: as', (deps, arg) :: rs' =>
      match hbl : buildBinderList bargs bs (boundDeps td.arguments deps) with
      | none => none
      | some xs =>
          match readTermFuel regMap fuel (VarEnv.extend xs env) arg with
          | none => none
          | some ⟨s', t⟩ =>
              if hs : s' = s then
                match readArgsFuel regMap fuel env td bargs as' rs' with
                | none => none
                | some rest =>
                    some (.cons (buildBinderList_map_snd bargs hbl ▸ (hs ▸ t)) rest)
              else none
  | _, _, _, _, _, _, _ => none

end

/-- Computable reading of an MM0 `Preterm` using `2 * pretermSize e + 2` fuel. -/
def readTerm {T : Theory} {B : Frame (mm0Sig T)} (regMap : RegMap T B)
    {Γ : Ctx (mm0Sig T)} (env : VarEnv (mm0Sig T) Γ) (e : Preterm) :
    Option (Σ s : MM0Sort T, Term (signature (mm0Sig T) B.arity) Γ s) :=
  readTermFuel regMap (2 * pretermSize e + 2) env e

/-- Check that `readTerm` succeeds at an expected sort `s`. -/
def readTermAt {T : Theory} {B : Frame (mm0Sig T)} (regMap : RegMap T B)
    {Γ : Ctx (mm0Sig T)} (env : VarEnv (mm0Sig T) Γ) (s : MM0Sort T) (e : Preterm) :
    Option (Term (signature (mm0Sig T) B.arity) Γ s) := do
  let ⟨s', t⟩ ← readTerm regMap env e
  if h : s' = s then some (h ▸ t) else none

/-- Read an MM0 statement `e` of provable sort `h : MM0Head T` as a GSLT `Judgment`. -/
def readJudgment {T : Theory} {B : Frame (mm0Sig T)} (regMap : RegMap T B)
    {Γ : Ctx (mm0Sig T)} (env : VarEnv (mm0Sig T) Γ) (h : MM0Head T) (e : Preterm) :
    Option (Judgment (mm0JudgeArity T) B) := do
  let t ← readTermAt regMap env h.val e
  some ⟨h, Γ, .cons t .nil⟩

/-! ### Renaming naturality of `ReadsTerm` -/

theorem cast_rename {S : Signature} {Γ₁ Γ₂ Δ₁ Δ₂ : Ctx S} {s : S.Srt}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (r₁ : Ren S Γ₁ Δ₁) (r₂ : Ren S Γ₂ Δ₂)
    (hr : ∀ (s' : S.Srt) (v : Var Γ₁ s'), hΔ ▸ r₁ s' v = r₂ s' (hΓ ▸ v))
    (t : Term S Γ₁ s) :
    hΔ ▸ rename r₁ t = rename r₂ (hΓ ▸ t) := by
  subst hΓ; subst hΔ
  have hfun : r₁ = r₂ := funext fun s' => funext fun v => hr s' v
  subst hfun
  rfl

/-- **Renaming naturality of `ReadsTerm`**: moving `env` along any GSLT renaming `r`
renames the read term by `r`. -/
theorem ReadsTerm.rename_env {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {e : Preterm} {s : MM0Sort T}
    {t : Term (signature (mm0Sig T) B.arity) Γ s}
    (h : ReadsTerm regMap env e s t) :
    ∀ {Δ : Ctx (mm0Sig T)} (r : Ren (mm0Sig T) Γ Δ),
      ReadsTerm regMap (VarEnv.mapRen r env) e s
        (rename (S := signature (mm0Sig T) B.arity) r t) := by
  induction h using ReadsTerm.rec
      (motive_2 := fun {Γ} env td bargs as rs gargs _ =>
        ∀ {Δ : Ctx (mm0Sig T)} (r : Ren (mm0Sig T) Γ Δ),
          ReadsArgs regMap (VarEnv.mapRen r env) td bargs as rs
            (renameArgs (S := signature (mm0Sig T) B.arity) r gargs)) with
  | bvar hv =>
      intro Δ r
      exact .bvar (by simp [VarEnv.mapRen, hv])
  | rvar hnone hreg hargs =>
      intro Δ r
      exact .rvar (by simp [VarEnv.mapRen, hnone]) hreg
        (renameArgs_lookupVarArgs r _ _ _ _ hargs)
  | term op hb hr _ ih =>
      intro Δ r
      exact .term op hb hr (ih r)
  | nil => exact .nil
  | @cons Γ env td bargs bs s as' deps arg rs' xs t rest hbl _ _ ihHead ihTail Δ r =>
      have hsnd : xs.map Prod.snd = bs := buildBinderList_map_snd bargs hbl
      have hhead' := ihHead (liftRen r (xs.map Prod.snd))
      have hren : VarEnv.mapRen (S := mm0Sig T) (liftRen r (xs.map Prod.snd)) (VarEnv.extend xs env) =
          VarEnv.extend xs (VarEnv.mapRen r env) := VarEnv.mapRen_extend (S := mm0Sig T) r env xs
      rw [hren] at hhead'
      have hcast :
          rename (S := signature (mm0Sig T) B.arity) (liftRen r bs) (hsnd ▸ t) =
            hsnd ▸ rename (S := signature (mm0Sig T) B.arity) (liftRen r (xs.map Prod.snd)) t := by
        subst hsnd; rfl
      change ReadsArgs regMap (VarEnv.mapRen r env) td bargs ((bs, s) :: as') ((deps, arg) :: rs')
        (.cons (rename (S := signature (mm0Sig T) B.arity) (liftRen r bs) (hsnd ▸ t))
          (renameArgs (S := signature (mm0Sig T) B.arity) r rest))
      rw [hcast]
      exact .cons hbl hhead' (ihTail r)

/-! ## Target context `(ctx : Kernel.Context)` → GSLT `(Γ, Frame, env, regMap)` -/

/-- Build the GSLT object context `Γ` and bound-variable environment from a `Kernel.Context`. -/
def ctxBoundDataGo (T : Theory) (ctx : Context) :
    List Nat → Option (Σ Γ : Ctx (mm0Sig T), VarEnv (mm0Sig T) Γ)
  | [] => some ⟨[], VarEnv.empty⟩
  | i :: rest => do
      let b : Binder ← ctx[i]?
      let s ← mkSort? T b.sort
      let ⟨Γ, env⟩ ← ctxBoundDataGo T ctx rest
      some ⟨s :: Γ, VarEnv.cons i s env⟩

/-- Build the GSLT object context `Γ` and bound-variable environment from a `Kernel.Context`.
Innermost (latest) bound variables sit at the head of `Γ`, so appending a dummy `.bound s`
to `ctx` prepends `s` to `Γ` (`s :: Γ`) directly matching `dummyRule`. -/
def ctxBoundData (T : Theory) (ctx : Context) :
    Option (Σ Γ : Ctx (mm0Sig T), VarEnv (mm0Sig T) Γ) :=
  ctxBoundDataGo T ctx (boundPositions ctx).reverse

/-- Build the GSLT ambient `Frame` and `RegMap` for the `.regular` binders of `ctx`. -/
def ctxRegularFrame (T : Theory) (ctx : Context) :
    Option (Σ B : Frame (mm0Sig T), RegMap T B) :=
  let entries? : Option (List (Nat × MetaArity (mm0Sig T) × List Nat)) :=
    (regularPositions ctx).mapM fun j => do
      let b : Binder ← ctx[j]?
      match b with
      | Binder.bound _ => none
      | Binder.regular s deps => do
          let ms ← mkSort? T s
          let depIdxs := boundDeps ctx deps
          let bs ← positionsSorts? T ctx depIdxs
          pure (j, (bs, ms), depIdxs)
  match entries? with
  | none => none
  | some entries =>
      let B : Frame (mm0Sig T) :=
        ⟨Fin entries.length, fun k => (entries.get k).2.1⟩
      let regMap : RegMap T B := fun j =>
        match entries.findFinIdx? (fun e => e.1 == j) with
        | none => none
        | some k => some ⟨k, (entries.get k).2.2⟩
      some ⟨B, regMap⟩

/-! ## The GSLT `Presentation` of an MM0 table -/

/-- All positions of `Γ` in order as `Σ s, Var Γ s`. -/
def ctxVars {S : Signature} : (Γ : Ctx S) → List (Σ s : S.Srt, Var Γ s)
  | [] => []
  | s :: Γ => ⟨s, .zero⟩ :: (ctxVars Γ).map fun ⟨s', v⟩ => ⟨s', .succ v⟩

/-- All ambient variables in `Γ` with their 0-based position, except those listed in `forbid`. -/
def allowedVarsIdx {S : Signature} {Γ : Ctx S}
    (forbid : List (Σ s : S.Srt, Var Γ s)) : List ((Σ s : S.Srt, Var Γ s) × Nat) :=
  ((ctxVars Γ).zipIdx).filter fun p => !(forbid.any fun f => sameVar f.2 p.1.2)

/-- Build the `ContextualInference` for an axiom `ax` at ambient context `Γ`,
given an injective assignment `bMap` of `ax`'s bound formals to variables in `Γ`. -/
def axiomRule? (T : Theory) (ax : TheoremDecl) (Γ : Ctx (mm0Sig T))
    (bMap : List (Nat × Σ s : MM0Sort T, Var Γ s)) (hHead : MM0Head T) :
    Option (ContextualInference (mm0JudgeArity T)) :=
  let regEntries? : Option (List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)) :=
    (regularPositions ax.arguments).mapM fun j => do
      let b : Binder ← ax.arguments[j]?
      match b with
      | Binder.bound _ => none
      | Binder.regular s deps => do
          let ms ← mkSort? T s
          let forbid : List (Σ s : (mm0Sig T).Srt, Var Γ s) :=
            (boundPositions ax.arguments).filterMap fun u =>
              if u ∈ deps then none else bMap.lookup u
          let allowed := allowedVarsIdx (S := mm0Sig T) forbid
          pure (j, allowed, ms)
  match regEntries? with
  | none => none
  | some regEntries =>
      let F : Frame (mm0Sig T) :=
        ⟨Fin regEntries.length,
         fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
      let ambient := ctxVars Γ
      let env0 : VarEnv (mm0Sig T) Γ := fun i =>
        if i < ax.arguments.length then
          bMap.lookup i
        else
          ambient[i - ax.arguments.length]?
      let regMap : RegMap T F := fun j =>
        match regEntries.findFinIdx? (fun e => e.1 == j) with
        | none => none
        | some k =>
            let allowed := (regEntries.get k).2.1
            let depIdxs := allowed.map fun (v, pos) =>
              match bMap.find? (fun p => sameVar p.2.2 v.2) with
              | some (u, _) => u
              | none => ax.arguments.length + pos
            some ⟨k, depIdxs⟩
      let body? : Option (Judgment (mm0JudgeArity T) F × List (Judgment (mm0JudgeArity T) F)) := do
        let concl ← readJudgment regMap env0 hHead ax.conclusion
        let prems ← ax.hypotheses.mapM fun h => do
          let ⟨s, t⟩ ← readTerm regMap env0 h
          match hs : T.sortSignature s.val with
          | none => none
          | some info =>
              if hp : info.provable = true then
                some (⟨⟨s, ⟨info, hs, hp⟩⟩, Γ, .cons t .nil⟩ : Judgment (mm0JudgeArity T) F)
              else none
        pure (concl, prems)
      match body? with
      | none => none
      | some (concl, prems) => some ⟨F, prems, concl⟩

/-- Dummy-variable elimination rule for a non-strict, non-free sort `s` at context `Γ`:
if `weaken P` holds in `s :: Γ`, then `P` holds in `Γ`. -/
def dummyRule (T : Theory) (Γ : Ctx (mm0Sig T)) (s : MM0Sort T) (h : MM0Head T) :
    ContextualInference (mm0JudgeArity T) where
  frame := ⟨Unit, fun () => (Γ, h.val)⟩
  premises :=
    [⟨h, s :: Γ, .cons (weaken (generator (S := mm0Sig T) (fun () => (Γ, h.val)) ())) .nil⟩]
  conclusion :=
    ⟨h, Γ, .cons (generator (S := mm0Sig T) (fun () => (Γ, h.val)) ()) .nil⟩

/-- Valid injective bound-variable assignment of `ax`'s bound formals into `Γ`. -/
structure BoundAssign (T : Theory) (ax : TheoremDecl) (Γ : Ctx (mm0Sig T)) where
  bMap : List (Nat × Σ s : MM0Sort T, Var Γ s)
  nodup : (bMap.map Prod.fst).Nodup
  onlyBound : ∀ u, (bMap.lookup u).isSome = true → u ∈ boundPositions ax.arguments
  covers : ∀ u ∈ boundPositions ax.arguments, ∃ s v, bMap.lookup u = some ⟨s, v⟩ ∧
    (ax.arguments[u]?).map Binder.sort = some s.val
  inj : ∀ u₁ u₂ s₁ s₂ v₁ v₂,
    bMap.lookup u₁ = some ⟨s₁, v₁⟩ → bMap.lookup u₂ = some ⟨s₂, v₂⟩ →
    sameVar v₁ v₂ = true → u₁ = u₂

/-- Sites of the GSLT presentation of an MM0 table `T`. -/
inductive MM0Site (T : Theory) where
  | axiomSite (id : Nat) (ax : TheoremDecl) (found : T.theoremSignature id = some ax)
      (Γ : Ctx (mm0Sig T)) (assign : BoundAssign T ax Γ) (hHead : MM0Head T)
      (ruleOk : (axiomRule? T ax Γ assign.bMap hHead).isSome = true)
  | dummySite (Γ : Ctx (mm0Sig T)) (s : MM0Sort T) (allowed : DummyAllowed T s)
      (hHead : MM0Head T)

/-- **The GSLT `Presentation` of any MM0 table `T`**:
axioms become `ContextualInference` rules over native-binder syntax, alongside MM0's
dummy-elimination rule for non-strict, non-free sorts. -/
def mm0Presentation (T : Theory) : Presentation (mm0JudgeArity T) where
  Site := MM0Site T
  rule
    | .axiomSite _ ax _ Γ assign hHead ok => (axiomRule? T ax Γ assign.bMap hHead).get ok
    | .dummySite Γ s _ h => dummyRule T Γ s h

/-- The empty frame (zero schematic unknowns) over any binding signature. -/
def emptyFrame (S : Signature) : Frame S :=
  ⟨PEmpty, PEmpty.elim⟩

section FreezeConstants

variable {S : Signature} {B : Frame S}

mutual

/-- Freeze ambient frame `B` into fixed signature operators (`signature S B.arity`)
under the empty ambient frame. -/
def freezeTerm :
    {Γ : Ctx S} → {s : S.Srt} →
    Term (signature S B.arity) Γ s →
    Term (signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity) Γ s
  | _, _, .var v => .var v
  | _, _, .op o args => .op (.inl o) (freezeArgs args)

def freezeArgs :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args (signature S B.arity) as Γ →
    Args (signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity) as Γ
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (freezeTerm h) (freezeArgs t)

end

mutual

/-- Inverse of `freezeTerm`: drop the vacuous `PEmpty` metavariable branch. -/
def unfreezeTerm :
    {Γ : Ctx S} → {s : S.Srt} →
    Term (signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity) Γ s →
    Term (signature S B.arity) Γ s
  | _, _, .var v => .var v
  | _, _, .op (.inl o) args => .op o (unfreezeArgs args)
  | _, _, .op (.inr (.mk p)) _ => PEmpty.elim p

def unfreezeArgs :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args (signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity) as Γ →
    Args (signature S B.arity) as Γ
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (unfreezeTerm h) (unfreezeArgs t)

end

mutual

theorem unfreezeTerm_freezeTerm :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S B.arity) Γ s),
      unfreezeTerm (freezeTerm t) = t
  | _, _, .var _ => rfl
  | _, _, .op _ args => congrArg _ (unfreezeArgs_freezeArgs args)

theorem unfreezeArgs_freezeArgs :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S B.arity) as Γ),
      unfreezeArgs (freezeArgs args) = args
  | _, _, .nil => rfl
  | _, _, .cons h t => congrArg₂ Args.cons (unfreezeTerm_freezeTerm h) (unfreezeArgs_freezeArgs t)

end

mutual

theorem freezeTerm_unfreezeTerm :
    ∀ {Γ : Ctx S} {s : S.Srt}
      (t : Term (signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity) Γ s),
      freezeTerm (unfreezeTerm t) = t
  | _, _, .var _ => rfl
  | _, _, .op (.inl _) args => congrArg _ (freezeArgs_unfreezeArgs args)
  | _, _, .op (.inr (.mk p)) _ => PEmpty.elim p

theorem freezeArgs_unfreezeArgs :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      (args : Args (signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity) as Γ),
      freezeArgs (unfreezeArgs args) = args
  | _, _, .nil => rfl
  | _, _, .cons h t => congrArg₂ Args.cons (freezeTerm_unfreezeTerm h) (freezeArgs_unfreezeArgs t)

end

mutual

theorem freezeTerm_rename :
    ∀ {Γ Δ : Ctx S} {s : S.Srt} (r : Ren S Γ Δ) (t : Term (signature S B.arity) Γ s),
      freezeTerm (rename (S := signature S B.arity) r t) =
        rename (S := signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity) r (freezeTerm t)
  | _, _, _, _, .var _ => rfl
  | _, _, _, r, .op _ args => congrArg _ (freezeArgs_rename r args)

theorem freezeArgs_rename :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (r : Ren S Γ Δ)
      (args : Args (signature S B.arity) as Γ),
      freezeArgs (renameArgs (S := signature S B.arity) r args) =
        renameArgs (S := signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity) r (freezeArgs args)
  | _, _, _, _, .nil => rfl
  | _, _, _, r, .cons h t => congrArg₂ Args.cons (freezeTerm_rename _ h) (freezeArgs_rename r t)

end

theorem freezeTerm_liftSub {Γ Δ : Ctx S} (σ : Sub (signature S B.arity) Γ Δ) :
    ∀ (bs : List S.Srt) (s : S.Srt) (v : Var (bs ++ Γ) s),
      freezeTerm (liftSub (S := signature S B.arity) σ bs s v) =
        liftSub (S := signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity)
          (fun s' w => freezeTerm (σ s' w)) bs s v
  | [], _, _ => rfl
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ v => by
      simp only [liftSub, weaken]
      rw [freezeTerm_rename, freezeTerm_liftSub σ bs s v]

mutual

theorem freezeTerm_bind :
    ∀ {Γ Δ : Ctx S} {s : S.Srt} (σ : Sub (signature S B.arity) Γ Δ) (t : Term (signature S B.arity) Γ s),
      freezeTerm (OSLF.Binding.bind (S := signature S B.arity) σ t) =
        OSLF.Binding.bind (S := signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity)
          (fun s' v => freezeTerm (σ s' v)) (freezeTerm t)
  | _, _, _, _, .var _ => rfl
  | _, _, _, σ, .op _ args => congrArg _ (freezeArgs_bind σ args)

theorem freezeArgs_bind :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (σ : Sub (signature S B.arity) Γ Δ)
      (args : Args (signature S B.arity) as Γ),
      freezeArgs (OSLF.Binding.bindArgs (S := signature S B.arity) σ args) =
        OSLF.Binding.bindArgs (S := signature (signature S B.arity) (emptyFrame (signature S B.arity)).arity)
          (fun s' v => freezeTerm (σ s' v)) (freezeArgs args)
  | _, _, _, _, .nil => rfl
  | _, _, _, σ, .cons (bs := bs) h t => by
      simp only [OSLF.Binding.bindArgs, freezeArgs]
      refine congrArg₂ Args.cons ?_ (freezeArgs_bind σ t)
      rw [freezeTerm_bind]
      congr 1
      funext s' v
      exact freezeTerm_liftSub σ bs s' v

end

theorem freezeTerm_argsToSub {Γ : Ctx S} :
    ∀ {bs : List S.Srt} (args : Args (signature S B.arity) (bs.map fun s => ([], s)) Γ)
      (s : S.Srt) (v : Var bs s),
      freezeTerm (argsToSub args s v) = argsToSub (freezeArgs args) s v
  | [], _, _, v => nomatch v
  | _ :: _, .cons _ _, _, .zero => rfl
  | _ :: _, .cons _ t, s, .succ v => freezeTerm_argsToSub t s v

mutual

/-- Embed a rule term over `(S, F)` into `(signature S B.arity, F)` keeping schematic unknowns `F`. -/
def liftRuleTerm {F : Frame S} :
    {Γ : Ctx S} → {s : S.Srt} →
    Term (signature S F.arity) Γ s →
    Term (signature (signature S B.arity) F.arity) Γ s
  | _, _, .var v => .var v
  | _, _, .op (.inl o) args => .op (.inl (.inl o)) (liftRuleArgs args)
  | _, _, .op (.inr (.mk k)) args => .op (.inr (.mk k)) (liftRuleArgs args)

def liftRuleArgs {F : Frame S} :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args (signature S F.arity) as Γ →
    Args (signature (signature S B.arity) F.arity) as Γ
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (liftRuleTerm h) (liftRuleArgs t)

end

mutual

theorem instantiate_liftRuleTerm {F : Frame S} (σ : Assignment F.arity B.arity) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S F.arity) Γ s),
      instantiate (S := signature S B.arity) (fun k => freezeTerm (σ k)) (liftRuleTerm t) =
        freezeTerm (instantiate σ t)
  | _, _, .var _ => rfl
  | _, _, .op (.inl _) args => by
      simp only [liftRuleTerm, instantiate, freezeTerm, instantiateArgs_liftRuleArgs σ args]
  | _, _, .op (.inr (.mk k)) args => by
      simp only [liftRuleTerm, instantiate, freezeTerm_bind]
      rw [instantiateArgs_liftRuleArgs σ args]
      congr 1
      funext s' v
      exact (freezeTerm_argsToSub (instantiateArgs σ args) s' v).symm

theorem instantiateArgs_liftRuleArgs {F : Frame S} (σ : Assignment F.arity B.arity) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S F.arity) as Γ),
      instantiateArgs (S := signature S B.arity) (fun k => freezeTerm (σ k)) (liftRuleArgs args) =
        freezeArgs (instantiateArgs σ args)
  | _, _, .nil => rfl
  | _, _, .cons h t =>
      congrArg₂ Args.cons (instantiate_liftRuleTerm σ h) (instantiateArgs_liftRuleArgs σ t)

end

mutual

/-- Instantiate a frozen term under the empty frame: always a no-op since `PEmpty` has no unknowns. -/
theorem instantiate_freezeTerm_empty
    (σ : Assignment (S := signature S B.arity)
      (emptyFrame (signature S B.arity)).arity (emptyFrame (signature S B.arity)).arity) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S B.arity) Γ s),
      instantiate σ (freezeTerm t) = freezeTerm t
  | _, _, .var _ => rfl
  | _, _, .op _ args => congrArg _ (instantiateArgs_freezeArgs_empty σ args)

theorem instantiateArgs_freezeArgs_empty
    (σ : Assignment (S := signature S B.arity)
      (emptyFrame (signature S B.arity)).arity (emptyFrame (signature S B.arity)).arity) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S B.arity) as Γ),
      instantiateArgs σ (freezeArgs args) = freezeArgs args
  | _, _, .nil => rfl
  | _, _, .cons h t =>
      congrArg₂ Args.cons (instantiate_freezeTerm_empty σ h) (instantiateArgs_freezeArgs_empty σ t)

end

variable {Head : Type} {arity : Head → List (MetaArity S)}

/-- View a frame over `S` as a frame over `signature S B.arity` (identical sorts and arities). -/
abbrev liftFrame (B : Frame S) (F : Frame S) : Frame (signature S B.arity) :=
  ⟨F.Names, F.arity⟩

def freezeJudgment (j : Judgment arity B) :
    Judgment (S := signature S B.arity) arity (emptyFrame (signature S B.arity)) :=
  ⟨j.head, j.context, freezeArgs j.arguments⟩

def unfreezeJudgment
    (j : Judgment (S := signature S B.arity) arity (emptyFrame (signature S B.arity))) :
    Judgment arity B :=
  ⟨j.head, j.context, unfreezeArgs j.arguments⟩

theorem unfreezeJudgment_freezeJudgment (j : Judgment arity B) :
    unfreezeJudgment (freezeJudgment j) = j := by
  cases j; simp [unfreezeJudgment, freezeJudgment, unfreezeArgs_freezeArgs]

theorem freezeJudgment_unfreezeJudgment
    (j : Judgment (S := signature S B.arity) arity (emptyFrame (signature S B.arity))) :
    freezeJudgment (unfreezeJudgment j) = j := by
  cases j; simp [unfreezeJudgment, freezeJudgment, freezeArgs_unfreezeArgs]

def liftRuleJudgment {F : Frame S} (j : Judgment arity F) :
    Judgment (S := signature S B.arity) arity (liftFrame B F) :=
  ⟨j.head, j.context, liftRuleArgs j.arguments⟩

theorem instantiate_liftRuleJudgment {F : Frame S} (σ : Assignment F.arity B.arity)
    (j : Judgment arity F) :
    (liftRuleJudgment (B := B) j).instantiate (fun k => freezeTerm (σ k)) =
      freezeJudgment (j.instantiate σ) := by
  cases j
  simp [liftRuleJudgment, Judgment.instantiate, freezeJudgment, instantiateArgs_liftRuleArgs]

/-- Lift a `ContextualInference` over `S` to `signature S B.arity`, keeping its unknowns schematic. -/
def liftRule (B : Frame S) (r : ContextualInference arity) :
    ContextualInference (S := signature S B.arity) arity where
  frame := liftFrame B r.frame
  premises := r.premises.map (liftRuleJudgment (B := B))
  conclusion := liftRuleJudgment (B := B) r.conclusion

/-- Weakening renaming adding `Δ` at the front of `Γ`. -/
def weakenBy {S : Signature} : (Δ : Ctx S) → {Γ : Ctx S} → Ren S Γ (Δ ++ Γ)
  | [], _, _, v => v
  | _ :: Δ, _, s, v => .succ (weakenBy Δ s v)

/-- Weaken a judgment's object context by prepending `Δ`. -/
def weakenJudgment {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    {F : Frame S} (Δ : Ctx S) (j : Judgment arity F) : Judgment arity F :=
  ⟨j.head, Δ ++ j.context, renameArgs (S := signature S F.arity) (weakenBy Δ) j.arguments⟩

theorem weakenJudgment_nil {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    {F : Frame S} (j : Judgment arity F) :
    weakenJudgment [] j = j := by
  cases j
  simp [weakenJudgment, weakenBy, OSLF.Binding.renameArgs_id]

/-- Extend a presentation with local hypotheses at fixed ambient constants `B`:
`B`'s regular variables are frozen into signature constants (`signature S B.arity`) so
hypothesis rules carry the empty unknown frame (preventing schematic instantiation of target
regular variables), and each hypothesis may be cited under any dummy-context weakening `Δ`. -/
def withHypotheses {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    (G : Presentation arity) (B : Frame S) (hyps : List (Judgment arity B)) :
    Presentation (S := signature S B.arity) arity where
  Site := G.Site ⊕ (Fin hyps.length × Ctx S)
  rule
    | .inl s => liftRule B (G.rule s)
    | .inr (i, Δ) => ⟨emptyFrame (signature S B.arity), [],
        weakenJudgment (S := signature S B.arity) Δ (freezeJudgment (hyps.get i))⟩

/-- Citing a local hypothesis at any weakened context `Δ ++ j.context`. -/
theorem withHypotheses_hyp {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    (G : Presentation arity) (B : Frame S) (hyps : List (Judgment arity B))
    (i : Fin hyps.length) (Δ : Ctx S) :
    (withHypotheses G B hyps).Holds (B := emptyFrame (signature S B.arity))
      (weakenJudgment (S := signature S B.arity) Δ (freezeJudgment (hyps.get i))) := by
  let emptyAssign : Assignment (S := signature S B.arity)
      (emptyFrame (signature S B.arity)).arity (emptyFrame (signature S B.arity)).arity :=
    fun p => PEmpty.elim p
  have hid :
      (weakenJudgment (S := signature S B.arity) Δ (freezeJudgment (hyps.get i))).instantiate emptyAssign =
        weakenJudgment (S := signature S B.arity) Δ (freezeJudgment (hyps.get i)) := by
    cases hyps.get i with
    | mk hd ctx args =>
        simp only [weakenJudgment, freezeJudgment, Judgment.instantiate]
        congr 1
        rw [← freezeArgs_rename, instantiateArgs_freezeArgs_empty]
  rw [← hid]
  exact Presentation.Holds.rule (G := withHypotheses G B hyps) (.inr (i, Δ)) emptyAssign
    (fun _ hm => by cases hm)

/-- With no local hypotheses, `withHypotheses G B []` derives exactly `G.Holds (B := B)`. -/
theorem withHypotheses_nil_iff {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    (G : Presentation arity) (B : Frame S) (j : Judgment arity B) :
    (withHypotheses G B []).Holds (B := emptyFrame (signature S B.arity)) (freezeJudgment j) ↔
      G.Holds (B := B) j := by
  constructor
  · intro h
    suffices ∀ j', (withHypotheses G B []).Holds (B := emptyFrame (signature S B.arity)) j' →
        G.Holds (B := B) (unfreezeJudgment j') by
      simpa [unfreezeJudgment_freezeJudgment] using this _ h
    intro j' hj'
    induction hj' with
    | rule site τ _ ih =>
        cases site with
        | inr p => exact Fin.elim0 p.1
        | inl s =>
            let σ : Assignment (G.rule s).frame.arity B.arity := fun k => unfreezeTerm (τ k)
            have hτ : τ = fun k => freezeTerm (σ k) := by
              funext k; exact (freezeTerm_unfreezeTerm (τ k)).symm
            have hconcl :
                unfreezeJudgment (((withHypotheses G B []).rule (.inl s)).conclusion.instantiate τ) =
                  (G.rule s).conclusion.instantiate σ := by
              rw [hτ]
              change unfreezeJudgment ((liftRuleJudgment (B := B) (G.rule s).conclusion).instantiate
                (fun k => freezeTerm (σ k))) = _
              rw [instantiate_liftRuleJudgment, unfreezeJudgment_freezeJudgment]
            rw [hconcl]
            refine Presentation.Holds.rule s σ fun prem hprem => ?_
            have hmem : liftRuleJudgment (B := B) prem ∈ ((withHypotheses G B []).rule (.inl s)).premises :=
              List.mem_map.mpr ⟨prem, hprem, rfl⟩
            have hih := ih _ hmem
            rw [hτ] at hih
            change G.Holds (unfreezeJudgment ((liftRuleJudgment (B := B) prem).instantiate
              (fun k => freezeTerm (σ k)))) at hih
            rw [instantiate_liftRuleJudgment, unfreezeJudgment_freezeJudgment] at hih
            exact hih
  · intro h
    induction h with
    | rule s σ _ ih =>
        have hconcl :
            freezeJudgment ((G.rule s).conclusion.instantiate σ) =
              ((withHypotheses G B []).rule (.inl s)).conclusion.instantiate (fun k => freezeTerm (σ k)) :=
          (instantiate_liftRuleJudgment (B := B) σ (G.rule s).conclusion).symm
        rw [hconcl]
        refine Presentation.Holds.rule (G := withHypotheses G B []) (.inl s)
          (fun k => freezeTerm (σ k)) fun prem hprem => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hprem
        have hpremEq :
            (liftRuleJudgment (B := B) p).instantiate (fun k => freezeTerm (σ k)) =
              freezeJudgment (p.instantiate σ) :=
          instantiate_liftRuleJudgment (B := B) σ p
        exact hpremEq.symm ▸ ih p hp

end FreezeConstants

end Mettapedia.Languages.MM0.GSLTPresentation
