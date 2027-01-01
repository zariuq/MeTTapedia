module

public import Mettapedia.Languages.Lean.Spec.Res
public import Mettapedia.Languages.Lean.Spec.BlockCheck
public import Mettapedia.Languages.Lean.Spec.FieldReduction
public import Lean4Lean.Theory.LevelDecide
public import Mettapedia.Languages.Lean.Spec.NatLitArith

/-!
# A typed conversion checker, sound for the specification's definitional equality

`synth ext pg E eqL arithL U safety fuel Γ e₁ e₂` decides, incompletely, a judgment
`Γ ⊢ e₁ ≡ e₂ : A` of the specification and computes its type `A`; on the diagonal, `synth … Γ e e`
is type inference. Every answer is a derivation (`synth_sound`): each premise of the rule an answer
applies comes from an answer to a smaller task, never from inverting a judgment. Where two computed
types differ, the checker compares the types themselves, at a type that converts to a sort, and
retypes the judgment by conversion (`defeqDF`).

The checker is one step `step rec tail` over two tasks, comparing two terms (`Task.synth`) and
bringing a type to a sort or a product (`Task.whnfTy`); `rec` answers the premises of a rule and
`tail` the rest of a chain of steps, a step on one side followed by the task on its result. The step
is sound whenever the answers of `rec` and `tail` are (`step_sound`). The search `run fuel` nests
premises `fuel` levels deep and continues each chain at its own level, for a number of steps that
grows with the fuel (`runChain`, `chainBudget`), as the kernel reduces in a loop: the fuel bounds
the nesting of premises, not the length of a reduction. Alternatives and the parts of a rule are
computed only as they are needed (`Res.orElse`, `Res.bind`), so compiled code does the work that the
kernel's evaluation of the checker does. The search (`run`) answers a task with a result, a refusal
or the end of its fuel; a refusal lets the search try its next alternative, and the end of the fuel
ends the search, so a search that runs out of fuel never continues with another alternative (`Res`).
The checker's answers (`chk`, `synth`, `check`) are its results. More fuel changes nothing but the
end of the fuel: an answer other than the end of the fuel is the answer at every larger fuel
(`run_mono`), so a refusal with fuel to spare is final (`run_no_mono`).

A comparison, after the syntactic fast path, reduces the head of either side by a core step
(`stepJ`: beta, `let`, a local `let` variable, a projection of a constructor application, and
rewriting by an equation of `eqL` whose left side, at universe arguments and applied to
arguments, beta-reduces to the term up to the arguments at a repeated variable); otherwise it
compares the term formers (`cong`: variables, sorts with levels compared by lean4lean's decision
procedure, constants with levels compared pointwise, applications, binders, `let`, literals,
projections) and unfolds a definition or expands a literal on either side (`unfoldJ`), comparing
the formers first when the head constants of the two sides agree and unfolding first when they
differ (`headsDiffer`), as the kernel's lazy delta reduction does; then it tries function eta,
structure eta and proof irrelevance.

As the kernel does before a computation rule, a major premise (the last argument of a rule's
left side, where the rule has a constructor) is reduced with delta and literal expansion; one
that does not reduce is replaced by a constructor application: for a type whose constructor has
no fields, the constructor at the parameters of its type (proof irrelevance, the kernel's `K`),
and for a structure, its expansion by structure eta (`ctorFor`).

Arithmetic on literals is a core step, as in the kernel: an operation of `arithL` (`Nat.add`,
`Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.shiftLeft`, `Nat.beq`, `Nat.ble`; `NatLitArith.NatOp`)
applied to two literals takes the value Lean computes (`arithJ`), and one applied to an argument
that is not a literal first reduces that argument. The step is sound for operations that have their
literal family (`NatOp.Family`), the hypothesis of `synth_sound`. `arithAdmit` admits the operations
whose defining equations the checker decides without arithmetic, and `arithAdmit_sound` derives
their families (`NatOp.family`) in an environment whose stored terms are closed. A literal is typed
from `Nat.zero : Nat` and `Nat.succ : Nat → Nat`, at a cost independent of its value (`natLitOK`).

A projection `s.i` is typed (`projJ`) by bringing the type of `s` to an inductive type with one
constructor applied to its parameters and indices, typing it at the type former's declared sort,
and walking the constructor's declared type literally over the parameters and the earlier
projections. Unless the checker's projection policy rules the structure out of `Prop`
(`neverPropB`), the earlier fields the rest depends on and the projected field must be
propositions. One reader (`structRec?`) gives the records of a structure to projections, to the
projection of a constructor application (`projBetaJ`, which also types the constructor's
arguments along its declared type) and to structure eta (`etaStructL`): the type former's and the
constructor's declared types as literal telescopes, as the kernel's reader declares them. A
record whose declared type only unfolds to a telescope gives none, and all three decline alike.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace Check

open NatLitArith (NatOp natE zeroE succC litE app2 lit_ctor)

/-! ## 1. Decisions the checker reads -/

/-- Pointwise equivalence of two lists of levels, through lean4lean's decision procedure. -/
def levelsEqvB : List VLevel → List VLevel → Bool
  | [], [] => true
  | l :: ls, l' :: ls' => decide (l ≈ l') && levelsEqvB ls ls'
  | _, _ => false

theorem forall₂_of_levelsEqvB : ∀ {ls ls' : List VLevel}, levelsEqvB ls ls' = true →
    List.Forall₂ (· ≈ ·) ls ls'
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
    simp only [levelsEqvB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons h.1 (forall₂_of_levelsEqvB h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [levelsEqvB] at h

/-- Closedness, decided. -/
instance decClosedN : ∀ (e : Expr) (k : Nat), Decidable (e.ClosedN k)
  | .bvar i, k => Nat.decLt i k
  | .sort _, _ | .const _ _, _ | .lit _, _ => isTrue trivial
  | .app f a, k => @instDecidableAnd _ _ (decClosedN f k) (decClosedN a k)
  | .lam A b, k | .forallE A b, k =>
    @instDecidableAnd _ _ (decClosedN A k) (decClosedN b (k + 1))
  | .letE A v b, k =>
    @instDecidableAnd _ _ (decClosedN A k)
      (@instDecidableAnd _ _ (decClosedN v k) (decClosedN b (k + 1)))
  | .proj _ _ s, k => decClosedN s k

/-- The value and the type of the local `let` variable `i`, lifted past the declarations above
it. -/
def localVal? : List LocalDecl → Nat → Option (Expr × Expr)
  | .ldecl ty val :: _, 0 => some (val.lift, ty.lift)
  | .cdecl _ :: _, 0 => none
  | _ :: Γ, i + 1 => (localVal? Γ i).map fun p => (p.1.lift, p.2.lift)
  | [], _ => none

theorem localVal?_sound : ∀ {Γ : List LocalDecl} {i : Nat} {v A : Expr},
    localVal? Γ i = some (v, A) → LocalValLookup Γ i v A
  | .ldecl _ _ :: _, 0, _, _, h => by cases h; exact .zero
  | .cdecl _ :: _, 0, _, _, h => by cases h
  | _ :: _, _ + 1, _, _, h => by
    simp only [localVal?] at h
    obtain ⟨⟨v', A'⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact .succ (localVal?_sound hp)
  | [], _, _, _, h => by cases h

/-- The projection policy's own test that a structure's level rules it out of `Prop`, decided:
the syntactic test under `strictNeverZero`, inequivalence to `0` under `semEqZero`. -/
def neverPropB : ProjGuardPolicy → VLevel → Bool
  | .strictNeverZero, l => levelNeverZero l
  | .semEqZero, l => !decide (l ≈ .zero)

theorem neverPropB_sound : ∀ {pg : ProjGuardPolicy} {l : VLevel},
    neverPropB pg l = true → projStructNeverProp pg l
  | .strictNeverZero, _, h => isNeverZero_of_levelNeverZero h
  | .semEqZero, l, h => show ¬ l ≈ .zero by simpa [neverPropB] using h

/-- The head and the arguments of an application, the arguments accumulated before `acc`. -/
def spine : Expr → List Expr → Expr × List Expr
  | .app f a, acc => spine f (a :: acc)
  | e, acc => (e, acc)

theorem spine_appN : ∀ (e : Expr) (acc : List Expr),
    (spine e acc).1.appN (spine e acc).2 = e.appN acc
  | .app f a, acc => spine_appN f (a :: acc)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lam _ _, _ | .forallE _ _, _ | .letE _ _ _, _
  | .lit _, _ | .proj _ _ _, _ => rfl

theorem spine_eq {e h : Expr} {args : List Expr} (hs : spine e [] = (h, args)) :
    h.appN args = e := by
  have := spine_appN e []
  rw [hs] at this
  exact this

/-- The records of an inductive type with one constructor and of that constructor, with their
declared types read as literal telescopes: the type former's `∀ ΓT, Sort lT` over its `nP + nI`
binders and the constructor's `∀ ΔC, BC` over its `nP + nF` binders. -/
structure StructRec where
  indU : Nat
  nP : Nat
  nI : Nat
  isRec : Bool
  ctorNm : Name
  ctorU : Nat
  nF : Nat
  ΓT : List Expr
  lT : VLevel
  ΔC : List Expr
  BC : Expr

/-- The constructor's declared type. -/
abbrev StructRec.ctorTy (r : StructRec) : Expr := Expr.forallTel r.ΔC r.BC

/-- A telescope peeled off a type is the type's telescope, of the length asked for. -/
theorem peelForall_eq_forallTel : ∀ {n : Nat} {e b : Expr} {Δ : List Expr},
    Expr.peelForall n e = some (Δ, b) → Δ.length = n ∧ e = Expr.forallTel Δ b
  | 0, _, _, _, h => by
    simp only [Expr.peelForall, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, e, b, Δ, h => by
    cases e <;> simp only [Expr.peelForall, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨⟨Δ', b'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hl, rfl⟩ := peelForall_eq_forallTel h'
    exact ⟨congrArg Nat.succ hl, rfl⟩

/-- A type that is read as `n` products over a sort is written so. -/
theorem arityForm_of_arity? {T : Expr} {uvars n : Nat} {Δ : List Expr} {l : VLevel}
    (h : T.arity? n = some (Δ, l)) : T.ArityForm uvars n Δ l := by
  unfold Expr.arity? at h
  split at h
  · next peeled =>
    cases h
    obtain ⟨length, rfl⟩ := peelForall_eq_forallTel peeled
    exact .literal length
  · cases h

/-- The records of `tn`, an inductive type with one constructor, and of its constructor, when
both declared types are literal telescopes of the records' lengths, the former's ending in a
sort. The kernel's reader declares no other; a record that only unfolds to a telescope gives
none, a known decline. -/
def structRec? (E : Env) (tn : Name) : Option StructRec :=
  match E.lookup tn with
  | some (.inductInfo tn' indU indTy nP nI _ _ [ctorNm] isRec _ _) =>
    match E.lookup ctorNm with
    | some (.ctorInfo ctorNm' ctorU ctorTy tn'' cidx nP' nF _) =>
      if nameEqB tn' tn ∧ nameEqB ctorNm' ctorNm ∧ nameEqB tn'' tn ∧ cidx = 0 ∧ nP' = nP then
        match Expr.peelForall (nP + nI) indTy, Expr.peelForall (nP + nF) ctorTy with
        | some (ΓT, .sort lT), some (ΔC, BC) =>
          some ⟨indU, nP, nI, isRec, ctorNm, ctorU, nF, ΓT, lT, ΔC, BC⟩
        | _, _ => none
      else none
    | _ => none
  | _ => none

theorem structRec?_sound {E : Env} {tn : Name} {r : StructRec} (h : structRec? E tn = some r) :
    ∃ nN allNms isRefl uInd uCtor,
      E.lookup tn = some (.inductInfo tn r.indU (Expr.forallTel r.ΓT (.sort r.lT)) r.nP r.nI nN
        allNms [r.ctorNm] r.isRec isRefl uInd) ∧
      E.lookup r.ctorNm =
        some (.ctorInfo r.ctorNm r.ctorU (Expr.forallTel r.ΔC r.BC) tn 0 r.nP r.nF uCtor) ∧
      r.ΓT.length = r.nP + r.nI ∧ r.ΔC.length = r.nP + r.nF := by
  unfold structRec? at h
  split at h
  · next tn' indU indTy nP nI nN allNms ctorNm isRec isRefl uInd hl =>
    split at h
    · next ctorNm' ctorU ctorTy tn'' cidx nP' nF uCtor hc =>
      split at h
      · next hcond =>
        split at h
        · next ΓT lT ΔC BC hT hC =>
          cases h
          obtain ⟨h1, h2, h3, rfl, rfl⟩ := hcond
          obtain rfl := nameEqB_iff.mp h1
          obtain rfl := nameEqB_iff.mp h2
          obtain rfl := nameEqB_iff.mp h3
          obtain ⟨hΓ, rfl⟩ := peelForall_eq_forallTel hT
          obtain ⟨hΔ, rfl⟩ := peelForall_eq_forallTel hC
          exact ⟨nN, allNms, isRefl, uInd, uCtor, hl, hc, hΓ, hΔ⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## 2. Tasks and what their answers assert -/

/-- The checker's tasks. -/
inductive Task where
  /-- Compare `e₁` with `e₂` in `Γ`; an answer is a common type. -/
  | synth (Γ : List LocalDecl) (e₁ e₂ : Expr)
  /-- Reduce the type `T` in `Γ`; an answer is a type `T` converts to. -/
  | whnfTy (Γ : List LocalDecl) (T : Expr)

section Judgment

variable (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : Nat)
  (safety : DefinitionSafety)

/-- `T` converts to `R` in `Γ`: every judgment at the type `T` holds at the type `R`. -/
def Lift (Γ : List LocalDecl) (T R : Expr) : Prop :=
  ∀ a b, TypedDefEq ext pg E eqs U safety Γ a b T → TypedDefEq ext pg E eqs U safety Γ a b R

/-- What an answer to a task asserts. -/
def Task.Holds : Task → Expr → Prop
  | .synth Γ e₁ e₂, A => TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A
  | .whnfTy Γ T, R => Lift ext pg E eqs U safety Γ T R

/-- Every answer of `rec` holds. -/
def Sound (rec : Task → Option Expr) : Prop :=
  ∀ t r, rec t = some r → Task.Holds ext pg E eqs U safety t r

/-- Every result of the search `rec` holds. -/
def ResSound (rec : Task → Res Expr) : Prop :=
  ∀ t r, rec t = .ok r → Task.Holds ext pg E eqs U safety t r

end Judgment

section LiftLemmas

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
  {safety : DefinitionSafety} {Γ : List LocalDecl}

theorem Lift.refl (T : Expr) : Lift ext pg E eqs U safety Γ T T := fun _ _ h => h

theorem Lift.trans {T R S : Expr} (h₁ : Lift ext pg E eqs U safety Γ T R)
    (h₂ : Lift ext pg E eqs U safety Γ R S) : Lift ext pg E eqs U safety Γ T S :=
  fun a b h => h₂ a b (h₁ a b h)

/-- Two types equal at a sort convert into each other (`defeqDF`). -/
theorem Lift.of_sort {T R : Expr} {u : VLevel}
    (h : TypedDefEq ext pg E eqs U safety Γ T R (.sort u)) : Lift ext pg E eqs U safety Γ T R :=
  fun _ _ hab => .defeqDF h hab

end LiftLemmas

/-! ## 3. The step

Each piece takes the answers `rec` to smaller tasks. -/

/-- The sort a type converts to. -/
def toSort (rec : Task → Res Expr) (Γ : List LocalDecl) : Expr → Res VLevel
  | .sort u => .ok u
  | T =>
    match rec (.whnfTy Γ T) with
    | .ok (.sort u) => .ok u
    | .out => .out
    | _ => .no

/-- The product a type converts to: its domain and its body. -/
def toPi (rec : Task → Res Expr) (Γ : List LocalDecl) : Expr → Res (Expr × Expr)
  | .forallE A B => .ok (A, B)
  | T =>
    match rec (.whnfTy Γ T) with
    | .ok (.forallE A B) => .ok (A, B)
    | .out => .out
    | _ => .no

/-- The type `T` converts to the type `T'`: they are the same term, or they compare at a type that
converts to a sort. -/
def conv (rec : Task → Res Expr) (Γ : List LocalDecl) (T T' : Expr) : Res Unit :=
  if T.eqB T' then .ok ()
  else (rec (.synth Γ T T')).bind fun S => (toSort rec Γ S).map fun _ => ()

/-- Two functions compared at the type `T`, applied to the arguments `a` and `a'`: `T` converts to
a product, and the arguments' type converts to its domain. -/
def argJ (rec : Task → Res Expr) (Γ : List LocalDecl) (T a a' : Expr) : Res Expr :=
  (toPi rec Γ T).bind fun AB =>
  (rec (.synth Γ a a')).bind fun A' =>
  (conv rec Γ A' AB.1).map fun _ => AB.2.inst a

/-- A constant at two pointwise equivalent lists of levels, typed by its record. -/
def constJ (E : Env) (U : Nat) (safety : DefinitionSafety) (c : Name) (ls ls' : List VLevel) :
    Option Expr :=
  match E.lookup c with
  | some ci =>
    if constAllowed safety ci ∧ ci.type.LevelWF ci.uvars ∧ (∀ l ∈ ls, l.WF U) ∧
        (∀ l ∈ ls', l.WF U) ∧ ls.length = ci.uvars ∧ levelsEqvB ls ls' = true then
      some (ci.type.instL ls)
    else none
  | none => none

/-- `e : T`: `e` is inferred at a type that converts to `T`. -/
def typedAt (rec : Task → Res Expr) (Γ : List LocalDecl) (e T : Expr) : Res Unit :=
  (rec (.synth Γ e e)).bind fun T' => conv rec Γ T' T

/-- A natural-number literal reads as its constructor form: the extensions are on, the Prelude's
`Nat` is declared, `Nat.zero : Nat` and, for a successor, `Nat.succ : Nat → Nat`. Every literal is
then typed (`NatLitArith.lit_ctor`), with no recursion on its value. -/
def natLitOK (ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) (n : Nat) :
    Res Unit :=
  match E.lookup natName with
  | some ci =>
    if ext && ci.isNatInductB then
      (typedAt rec Γ zeroE natE).bind fun _ =>
        match n with
        | 0 => .ok ()
        | _ + 1 => typedAt rec Γ succC (.forallE natE natE)
    else .no
  | none => .no

/-- A string literal reads as its constructor form: the extensions are on, `String` is declared
and allowed, and the constructor form has type `String`. -/
def strLitOK (ext : Bool) (E : Env) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (s : String) : Res Unit :=
  match E.lookup stringName with
  | some ci =>
    if ext && decide (constAllowed safety ci) then
      (rec (.synth Γ (strLitToConstructor s) (strLitToConstructor s))).bind fun T =>
        conv rec Γ T (.const stringName [])
    else .no
  | none => .no

/-- The type `p` is a proposition: its type converts to `Sort 0`. -/
def isProp (U : Nat) (rec : Task → Res Expr) (Γ : List LocalDecl) (p : Expr) : Res Unit :=
  (rec (.synth Γ p p)).bind fun S =>
  (toSort rec Γ S).bind fun u => .guard (decide (u.WF U ∧ u ≈ .zero))

/-- Walk a declared telescope over values, literally: at each value the type is syntactically a
product, the guard holds of the position, the value, the domain and the body, and the body is
instantiated by the value. The answer lists the types met (the start and the result included),
the domains and the bodies. -/
def walk (guard : Nat → Expr → Expr → Expr → Res Unit) :
    Nat → Expr → List Expr → Res (List Expr × List Expr × List Expr)
  | _, r, [] => .ok ([r], [], [])
  | k, .forallE A B, v :: vs =>
    (guard k v A B).bind fun _ =>
    (walk guard (k + 1) (B.inst v) vs).map fun w =>
      (.forallE A B :: w.1, A :: w.2.1, B :: w.2.2)
  | _, _, _ :: _ => .no

/-- The guard of a projection's walk at position `k`: past the parameters, unless the policy
rules the structure out of `Prop`, a domain on which the rest depends is a proposition. -/
def projGuard (pg : ProjGuardPolicy) (U : Nat) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (nP : Nat) (sl : VLevel) (k : Nat) (dom body : Expr) : Res Unit :=
  if decide (nP ≤ k) && !neverPropB pg sl && body.hasLooseBVar 0 then isProp U rec Γ dom
  else .ok ()

/-- **A projection** `s₁.i ≡ s₂.i`, given `s₁ ≡ s₂ : T`: `T` reduces to an inductive type with
one constructor applied to its parameters and indices, typed at the type former's declared sort
at the use's levels; the constructor's declared type, walked literally over the parameters and
the earlier projections, is a product whose domain is the field's type. Unless the policy rules
the structure out of `Prop`, the earlier fields the rest depends on and the field itself are
propositions. -/
def projAt (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (tn : Name) (i : Nat) (s₁ T : Expr) : Res Expr :=
  if ext = true then
    match structRec? E tn with
    | some r =>
      (rec (.whnfTy Γ T)).bind fun T' =>
      match spine T' [] with
      | (.const tn' ls, args) =>
        if nameEqB tn' tn ∧ i < r.nF ∧ args.length = r.nP + r.nI ∧ ls.length = r.indU ∧
            ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF U) ∧ r.ctorTy.LevelWF r.ctorU then
          (typedAt rec Γ T' (.sort (r.lT.inst ls))).bind fun _ =>
          (walk (fun k _ d b => projGuard pg U rec Γ r.nP (r.lT.inst ls) k d b) 0
              (r.ctorTy.instL ls)
              (args.take r.nP ++ (List.range i).map fun j => .proj tn j s₁)).bind fun w =>
          match w.1.getD (r.nP + i) (.sort .zero) with
          | .forallE fieldTy _ =>
            (rec (.synth Γ fieldTy fieldTy)).bind fun S' =>
            (toSort rec Γ S').bind fun fl =>
            (Res.guard (neverPropB pg (r.lT.inst ls) || decide (fl ≈ .zero))).map fun _ =>
              fieldTy
          | _ => .no
        else .no
      | _ => .no
    | none => .no
  else .no

/-- **A projection** `s₁.i ≡ s₂.i`: `s₁` compares with `s₂`, and the projection is typed at the
type of the comparison (`projAt`). -/
def projJ (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (tn : Name) (i : Nat) (s₁ s₂ : Expr) : Res Expr :=
  (rec (.synth Γ s₁ s₂)).bind fun T => projAt ext pg E U rec Γ tn i s₁ T

/-- **A projection of a constructor application**: `(C.{ls} args).i ≡ args[nP + i]`, where the
projection and the field are typed at one type and the arguments are typed along the
constructor's declared type, walked literally. -/
def projBetaJ (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (tn : Name) (i : Nat) (s : Expr) : Res (Expr × Expr) :=
  match structRec? E tn, spine s [] with
  | some r, (.const c ls, args) =>
    if ext = true ∧ nameEqB c r.ctorNm ∧ i < r.nF ∧ args.length = r.nP + r.nF ∧
        ls.length = r.ctorU then
      match args[r.nP + i]? with
      | some val =>
        (projJ ext pg E U rec Γ tn i s s).bind fun T =>
        (rec (.synth Γ val val)).bind fun T' =>
        (conv rec Γ T' T).bind fun _ =>
        (walk (fun _ v d _ => typedAt rec Γ v d) 0 (r.ctorTy.instL ls) args).map fun _ =>
          (val, T)
      | none => .no
    else .no
  | _, _ => .no

/-- `C.{ls} params e.0 … e.(n-1)`, the expansion of `e` by structure eta. -/
def etaExpand (tn ctorNm : Name) (ls : List VLevel) (params : List Expr) (nF : Nat) (e : Expr) :
    Expr :=
  (Expr.const ctorNm ls).appN (params ++ (List.range nF).map fun j => .proj tn j e)

/-- **Congruence**: two terms of the same former, compared part by part. -/
def cong (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) : Expr → Expr → Res Expr
  | .bvar i, .bvar j => if i = j then .ofOption (localTy? Γ i) else .no
  | .sort l, .sort l' => if l.WF U ∧ l'.WF U ∧ l ≈ l' then .ok (.sort (.succ l)) else .no
  | .const c ls, .const c' ls' =>
    if nameEqB c c' then .ofOption (constJ E U safety c ls ls') else .no
  | .app f a, .app f' a' => (rec (.synth Γ f f')).bind fun T => argJ rec Γ T a a'
  | .lam A b, .lam A' b' =>
    (rec (.synth Γ A A')).bind fun S =>
    (toSort rec Γ S).bind fun _ =>
    (rec (.synth (.cdecl A :: Γ) b b')).map (.forallE A)
  | .forallE A b, .forallE A' b' =>
    (rec (.synth Γ A A')).bind fun S =>
    (toSort rec Γ S).bind fun u =>
    (rec (.synth (.cdecl A :: Γ) b b')).bind fun S' =>
    (toSort rec (.cdecl A :: Γ) S').map fun v => .sort (.imax u v)
  | .letE A v b, .letE A' v' b' =>
    if ext = true then
      (rec (.synth Γ A A')).bind fun S =>
      (toSort rec Γ S).bind fun _ =>
      (rec (.synth Γ v v')).bind fun T =>
      (conv rec Γ T A).bind fun _ =>
      (rec (.synth (.ldecl A v :: Γ) b b')).map (·.inst v)
    else .no
  | .lit (.natVal n), .lit (.natVal n') =>
    if n = n' then (natLitOK ext E rec Γ n).map fun _ => .const natName [] else .no
  | .lit (.strVal s), .lit (.strVal s') =>
    if s = s' then (strLitOK ext E safety rec Γ s).map fun _ => .const stringName [] else .no
  | .proj tn i s, .proj tn' i' s' =>
    if nameEqB tn tn' ∧ i = i' then projJ ext pg E U rec Γ tn i s s' else .no
  | _, _ => .no

/-- Whether an expression is the constant `c` at any universe levels. -/
def headIsConstNamed (c : Name) : Expr → Bool
  | .const c' _ => nameEqB c' c
  | _ => false

/-- **Structure eta** for `e` against a constructor application `c` of a structure with no
indices and no recursive field, when `e` is not already headed by that constructor: `e` compares
with its expansion at the parameters of `c`, and the expansion compares with `c` structurally. -/
def etaStructL (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e c : Expr) : Res Expr :=
  match spine c [] with
  | (.const cn ls, args) =>
    match E.lookup cn with
    | some (.ctorInfo _ _ _ tn _ _ _ _) =>
      match structRec? E tn with
      | some r =>
        if ext = true ∧ nameEqB cn r.ctorNm ∧ r.nI = 0 ∧ r.isRec = false ∧
            r.nP ≤ args.length ∧ ls.length = r.indU ∧
            headIsConstNamed cn (spine e []).1 = false then
          (rec (.synth Γ e e)).bind fun T₁ =>
          (rec (.synth Γ (etaExpand tn r.ctorNm ls (args.take r.nP) r.nF e)
            (etaExpand tn r.ctorNm ls (args.take r.nP) r.nF e))).bind fun T₂ =>
          (cong ext pg E U safety rec Γ
            (etaExpand tn r.ctorNm ls (args.take r.nP) r.nF e) c).bind fun T₃ =>
          (conv rec Γ T₁ ((Expr.const tn ls).appN (args.take r.nP))).bind fun _ =>
          (conv rec Γ T₂ ((Expr.const tn ls).appN (args.take r.nP))).bind fun _ =>
          (conv rec Γ T₃ ((Expr.const tn ls).appN (args.take r.nP))).map fun _ =>
            (Expr.const tn ls).appN (args.take r.nP)
        else .no
      | none => .no
    | _ => .no
  | _ => .no

/-- Structure eta, when either side is a constructor application. -/
def etaStructJ (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  (etaStructL ext pg E U safety rec Γ e₁ e₂).orElse fun _ =>
    etaStructL ext pg E U safety rec Γ e₂ e₁

/-- Structure eta declines immediately when `e` is already headed by the constructor `cn` of `c`,
without calling `rec`. -/
theorem etaStructL_same_head (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (safety : DefinitionSafety) (rec : Task → Res Expr) (Γ : List LocalDecl)
    {e c : Expr} {cn cn' : Name} {ls ls' : List VLevel} {args args' : List Expr}
    (hc : spine c [] = (.const cn ls, args))
    (he : spine e [] = (.const cn' ls', args')) (hnm : cn' = cn) :
    etaStructL ext pg E U safety rec Γ e c = .no := by
  unfold etaStructL
  rw [hc]
  dsimp only
  cases E.lookup cn with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo _ _ _ tn _ _ _ _ =>
      dsimp only
      cases structRec? E tn with
      | none => rfl
      | some r =>
        dsimp only
        have hself : headIsConstNamed cn (spine e []).1 = true := by
          rw [he, hnm]; exact nameEqB_iff.mpr rfl
        simp [hself]
    | _ => rfl

/-- When both sides share the same head constant, structure eta declines immediately in both
directions without calling `rec`. -/
theorem etaStructJ_same_head (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (safety : DefinitionSafety) (rec : Task → Res Expr) (Γ : List LocalDecl)
    {e₁ e₂ : Expr} {cn : Name} {ls₁ ls₂ : List VLevel} {args₁ args₂ : List Expr}
    (h₁ : spine e₁ [] = (.const cn ls₁, args₁))
    (h₂ : spine e₂ [] = (.const cn ls₂, args₂)) :
    etaStructJ ext pg E U safety rec Γ e₁ e₂ = .no := by
  unfold etaStructJ
  rw [etaStructL_same_head _ _ _ _ _ _ _ h₂ h₁ rfl,
      etaStructL_same_head _ _ _ _ _ _ _ h₁ h₂ rfl]
  rfl

/-! ### Rewriting by equations

An equation's left side is an abstraction over the rule's variables, of a body headed by a
constant. A term is rewritten when the body matches it; the match is a proposal, and the step
checks that the left side, applied to the matched arguments, reduces to the term. -/

/-- Match the pattern level `p` against `l`, assigning the pattern's level parameters. -/
def lmatch : VLevel → VLevel → List (Option VLevel) → Option (List (Option VLevel))
  | .param i, l, σ =>
    match σ[i]? with
    | some none => some (σ.set i (some l))
    | some (some l') => if l' = l then some σ else none
    | none => none
  | .zero, .zero, σ => some σ
  | .succ p, .succ l, σ => lmatch p l σ
  | .max p q, .max l m, σ => (lmatch p l σ).bind (lmatch q m)
  | .imax p q, .imax l m, σ => (lmatch p l σ).bind (lmatch q m)
  | _, _, _ => none

/-- Match pattern levels against levels, pointwise. -/
def lsmatch : List VLevel → List VLevel → List (Option VLevel) → Option (List (Option VLevel))
  | [], [], σ => some σ
  | p :: ps, l :: ls, σ => (lmatch p l σ).bind (lsmatch ps ls)
  | _, _, _ => none

/-- Lower the loose bound variables of a term by `k`. -/
def lowerBy : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => lowerBy k (e.inst (.sort .zero))

/-- Match a pattern against a term under `k` binders of the pattern: the pattern's bound
variables at or above `k` are its term variables, and the level arguments of its constants carry
its level parameters. A repeated variable keeps its first binding; the step compares the rest. -/
def pmatch : Nat → Expr → Expr → List (Option Expr) × List (Option VLevel) →
    Option (List (Option Expr) × List (Option VLevel))
  | k, .bvar i, t, st =>
    if i < k then (if t.eqB (.bvar i) then some st else none)
    else
      match st.1[i - k]? with
      | some none => some (st.1.set (i - k) (some (lowerBy k t)), st.2)
      | some (some _) => some st
      | none => none
  | _, .sort p, .sort l, st => (lmatch p l st.2).map (st.1, ·)
  | _, .const c ps, .const d ls, st =>
    if nameEqB c d then (lsmatch ps ls st.2).map (st.1, ·) else none
  | k, .app f a, .app g b, st => (pmatch k f g st).bind (pmatch k a b)
  | k, .lam A b, .lam A' b', st => (pmatch k A A' st).bind (pmatch (k + 1) b b')
  | k, .forallE A b, .forallE A' b', st => (pmatch k A A' st).bind (pmatch (k + 1) b b')
  | k, .letE A v b, .letE A' v' b', st =>
    ((pmatch k A A' st).bind (pmatch k v v')).bind (pmatch (k + 1) b b')
  | _, .lit l, .lit l', st => if litEqB l l' then some st else none
  | k, .proj t i s, .proj t' i' s', st =>
    if nameEqB t t' ∧ i = i' then pmatch k s s' st else none
  | _, _, _, _ => none

/-- The number of leading abstractions of a term, and the body under them. -/
def stripLams : Expr → Nat × Expr
  | .lam _ b =>
    match stripLams b with
    | (n, body) => (n + 1, body)
  | e => (0, e)

/-- The head of the application spine is a constant. -/
def headIsConst : Expr → Bool
  | .app f _ => headIsConst f
  | .const _ _ => true
  | _ => false

/-- The universe arguments and the arguments at which the left side of `df` would reduce to `e`,
proposed by matching its body against `e`. -/
def eqMatch (df : Equation) (e : Expr) : Option (List VLevel × List Expr) :=
  match stripLams df.lhs with
  | (n, body) =>
    if headIsConst body then
      match pmatch 0 body e (List.replicate n none, List.replicate df.uvars none) with
      | some (σ, σl) =>
        some ((List.range df.uvars).map fun i => (σl.getD i none).getD .zero,
          (List.range n).map fun i => (σ.getD (n - 1 - i) none).getD (.sort .zero))
      | none => none
    else none

/-- The beta-reduct of an abstraction telescope applied to arguments, by substitution. -/
def betaN : Expr → List Expr → Expr
  | .lam _ b, a :: as => betaN (b.inst a) as
  | e, as => e.appN as

/-- `x ≡ e` at `T`, for an `x` of type `T`: the same term, or the term formers compared at a type
that converts to `T`. -/
def closeJ (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (x e T : Expr) : Res Unit :=
  if x.eqB e then .ok ()
  else (cong ext pg E U safety rec Γ x e).bind fun T' => conv rec Γ T' T

/-- Congruence along arguments: from `f ≡ f'` at `T`, the applications of both to `args`. -/
def spineCong (rec : Task → Res Expr) (Γ : List LocalDecl) :
    Expr → Expr → Expr → List Expr → Res Expr
  | _, _, T, [] => .ok T
  | f, f', T, a :: as =>
    (argJ rec Γ T a a).bind fun R => spineCong rec Γ (.app f a) (.app f' a) R as

/-- **A rewriting step** by the equation `df`, when the safety allows it: its left side, at
universe arguments and applied to arguments, reduces to its beta-reduct (a comparison), which
compares with `e` by congruence where a repeated variable of the pattern met another argument;
the equation relates the left side to its right side, applied to the same arguments (`extra`, and
congruence). -/
def eqStepAt (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e : Expr) (df : Equation) :
    Res (Expr × Expr) :=
  match eqMatch df e with
  | some (ls, args) =>
    if eqAllowed safety df ∧ df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧
        df.type.LevelWF df.uvars ∧ (∀ l ∈ ls, l.WF U) ∧ ls.length = df.uvars then
      (rec (.synth Γ ((df.lhs.instL ls).appN args) (betaN (df.lhs.instL ls) args))).bind
        fun T₀ =>
      (spineCong rec Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) args).bind
        fun T₁ =>
      (conv rec Γ T₁ T₀).bind fun _ =>
      (closeJ ext pg E U safety rec Γ (betaN (df.lhs.instL ls) args) e T₀).map fun _ =>
        ((df.rhs.instL ls).appN args, T₀)
    else .no
  | none => .no

/-- **A rewriting step** by the first equation of `eqL` that rewrites `e` (`eqStepAt`). -/
def eqStep (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (U : Nat)
    (safety : DefinitionSafety) (rec : Task → Res Expr) (Γ : List LocalDecl) (e : Expr) :
    Res (Expr × Expr) :=
  Res.findSome (eqStepAt ext pg E U safety rec Γ e) eqL

/-- The pattern an equation of `eqL` sets at the last argument of `e`, when its left side has the
head constant and the arity of `e` and that argument of it is not a variable: the major premise of
a computation rule. -/
def majorPat (eqL : List Equation) (e : Expr) : Option Expr :=
  match spine e [] with
  | (.const c _, args) =>
    eqL.findSome? fun df =>
      match spine (stripLams df.lhs).2 [] with
      | (.const c' _, pargs) =>
        if nameEqB c c' ∧ pargs.length = args.length then
          match pargs.getLast? with
          | some (.bvar _) | none => none
          | some p => some p
        else none
      | _ => none
  | _ => none

/-- A constructor application for a major premise `a` that does not reduce, when its pattern is
headed by the constructor of an inductive type with one constructor and `a` is not already that
constructor's application: for a constructor with no fields, the constructor at the parameters of
the type of `a` (`a` equals it by proof irrelevance, the kernel's `K`-like reduction); for a
structure with no indices and no recursive field, the expansion of `a` by structure eta. -/
def ctorFor (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) (p a : Expr) : Res Expr :=
  match spine p [] with
  | (.const C _, _) =>
    if (match (spine a []).1 with
        | .const C' _ => nameEqB C' C
        | _ => false) then .no
    else
      match E.lookup C with
      | some (.ctorInfo _ _ _ tn _ _ _ _) =>
        match structRec? E tn with
        | some r =>
          if nameEqB C r.ctorNm ∧ (r.nF = 0 ∨ r.nI = 0 ∧ r.isRec = false) then
            (rec (.synth Γ a a)).bind fun T =>
            (rec (.whnfTy Γ T)).bind fun T' =>
            match spine T' [] with
            | (.const tn' ls, args) =>
              if nameEqB tn' tn ∧ r.nP ≤ args.length then
                .ok (etaExpand tn C ls (args.take r.nP) r.nF a)
              else .no
            | _ => .no
          else .no
        | none => .no
      | _ => .no
  | _ => .no

/-- An argument stepped: `f` at `T`, which converts to a product, and `a ≡ a'` at `S`, which
converts to the product's domain. -/
def argStepJ (rec : Task → Res Expr) (Γ : List LocalDecl) (T a S : Expr) : Res Expr :=
  (toPi rec Γ T).bind fun AB => (conv rec Γ S AB.1).map fun _ => AB.2.inst a

/-! ### Arithmetic on literals -/

/-- **The arithmetic step**: an operation of `arithL` applied to two literals takes the value Lean
computes, at the operation's result type. -/
def arithJ (arithL : List NatOp) : Expr → Option (Expr × Expr)
  | .app (.app (.const c []) (.lit (.natVal m))) (.lit (.natVal n)) =>
    (arithL.find? fun op => nameEqB op.name c).map fun op => (op.eval m n, .const op.ty [])
  | _ => none

/-- An operation of `arithL` applied to at most two arguments, the last of which is not a literal:
the kernel brings an operation's arguments to literals before it computes. -/
def arithArgB (arithL : List NatOp) : Expr → Bool
  | .app (.app (.const _ []) _) (.lit _) | .app (.const _ []) (.lit _) => false
  | .app (.app (.const c []) _) _ | .app (.const c []) _ => arithL.any fun op => nameEqB op.name c
  | _ => false

/-- Arithmetic at `f a`: the arithmetic step; otherwise, for an operation of `arithL` whose last
argument `a` is not a literal, the step `sa` of `a`. -/
def arithStepJ (arithL : List NatOp) (rec : Task → Res Expr) (Γ : List LocalDecl) (f a : Expr)
    (sa : Unit → Res (Expr × Expr)) : Res (Expr × Expr) :=
  (Res.ofOption (arithJ arithL (.app f a))).orElse fun _ =>
    if arithArgB arithL (.app f a) then
      (sa ()).bind fun p =>
      (rec (.synth Γ f f)).bind fun T =>
      (argStepJ rec Γ T a p.2).map fun R => (Expr.app f p.1, R)
    else .no

/-! ### Numerals in an operation's argument

The kernel brings an operation's arguments to literals by its own reduction, which reads `Nat.zero`
as `0` and `Nat.succ` of a literal as its successor. The checker reads them so only there: elsewhere
a literal expands to its constructor form, the other direction. -/

/-- `Nat.zero` read as the literal `0`. -/
def zeroArgJ (ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) :
    Expr → Res (Expr × Expr)
  | .const c [] =>
    if nameEqB c natZeroName then (natLitOK ext E rec Γ 0).map fun _ => (litE 0, natE) else .no
  | _ => .no

/-- `Nat.succ a` read as a literal: for a literal `a = n`, the literal `n + 1`; otherwise the step
`sa` of `a`, itself read as an operation's argument. -/
def succArgJ (ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) (f a : Expr)
    (sa : Unit → Res (Expr × Expr)) : Res (Expr × Expr) :=
  match f with
  | .const c [] =>
    if nameEqB c natSuccName then
      match a with
      | .lit (.natVal n) => (natLitOK ext E rec Γ (n + 1)).map fun _ => (litE (n + 1), natE)
      | _ =>
        (sa ()).bind fun p =>
        (rec (.synth Γ f f)).bind fun T =>
        (argStepJ rec Γ T a p.2).map fun R => (Expr.app f p.1, R)
    else .no
  | _ => .no

/-! ### Head steps -/

/-- A beta step: `(fun x : A => b) a ≡ b[a]`, the argument's type converting to `A`. -/
def betaJ (rec : Task → Res Expr) (Γ : List LocalDecl) : Expr → Expr → Res (Expr × Expr)
  | .lam A b, a =>
    (rec (.synth (.cdecl A :: Γ) b b)).bind fun B =>
    (rec (.synth Γ a a)).bind fun A' =>
    (conv rec Γ A' A).map fun _ => (b.inst a, B.inst a)
  | _, _ => .no

/-- A delta step: a definition or a theorem at universe arguments unfolds to its value. -/
def deltaJ (E : Env) (U : Nat) (safety : DefinitionSafety) (c : Name) (ls : List VLevel) :
    Option (Expr × Expr) :=
  match E.lookup c with
  | some ci =>
    match ci.deltaValue? with
    | some val =>
      if constAllowed safety ci ∧ ci.type.LevelWF ci.uvars ∧ val.LevelWF ci.uvars ∧
          (∀ l ∈ ls, l.WF U) ∧ ls.length = ci.uvars then
        some (val.instL ls, ci.type.instL ls)
      else none
    | none => none
  | none => none

/-- **One typed head step** `e ≡ w : T`. Beta, `let`, a local `let` variable, rewriting by an
equation, arithmetic on literals (`arithStepJ`) and a projection of a constructor application are
core steps; with `δ`, a definition also unfolds and a literal expands to its constructor form. As
the kernel reduces a recursor's major premise, a projection's structure and the arguments of an
operation on literals, those take a step with `δ`; a major premise that takes no step is replaced
by a constructor application (`ctorFor`). With `ν`, the term is an operation's argument, where
`Nat.zero` and `Nat.succ` of a literal read as literals (`zeroArgJ`, `succArgJ`). -/
def stepJ (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (δ ν : Bool) :
    Expr → Res (Expr × Expr)
  | .app f a =>
    (if ν then
        succArgJ ext E rec Γ f a fun _ => stepJ ext pg E eqL arithL U safety rec Γ true true a
      else .no).orElse fun _ =>
    (betaJ rec Γ f a).orElse fun _ =>
    (eqStep ext pg E eqL U safety rec Γ (.app f a)).orElse fun _ =>
    (arithStepJ arithL rec Γ f a fun _ =>
      stepJ ext pg E eqL arithL U safety rec Γ true true a).orElse fun _ =>
    (stepJ ext pg E eqL arithL U safety rec Γ δ false f).bindElse
      (fun p => (argJ rec Γ p.2 a a).map fun R => (Expr.app p.1 a, R)) fun _ =>
    match majorPat eqL (.app f a) with
    | some pat =>
      (stepJ ext pg E eqL arithL U safety rec Γ true false a).bindElse
        (fun p =>
          (rec (.synth Γ f f)).bind fun T =>
          (argStepJ rec Γ T a p.2).map fun R => (Expr.app f p.1, R))
        fun _ =>
          (ctorFor E rec Γ pat a).bind fun a' =>
          (rec (.synth Γ f f)).bind fun T =>
          (argJ rec Γ T a a').map fun R => (Expr.app f a', R)
    | none => .no
  | .const c ls =>
    (if ν then zeroArgJ ext E rec Γ (.const c ls) else .no).orElse fun _ =>
    (eqStep ext pg E eqL U safety rec Γ (.const c ls)).orElse fun _ =>
      if δ = true then .ofOption (deltaJ E U safety c ls) else .no
  | .letE A v b =>
    if ext = true then
      (rec (.synth Γ v v)).bind fun A' =>
      (rec (.synth (.ldecl A v :: Γ) b b)).bind fun B =>
      (conv rec Γ A' A).map fun _ => (b.inst v, B.inst v)
    else .no
  | .bvar i => if ext = true then .ofOption (localVal? Γ i) else .no
  | .lit (.natVal n) =>
    if δ = true then
      (natLitOK ext E rec Γ n).map fun _ => (natLitToConstructor n, .const natName [])
    else .no
  | .lit (.strVal s) =>
    if δ = true then
      (strLitOK ext E safety rec Γ s).map fun _ => (strLitToConstructor s, .const stringName [])
    else .no
  | .proj tn i s =>
    (projBetaJ ext pg E U rec Γ tn i s).orElse fun _ =>
      (stepJ ext pg E eqL arithL U safety rec Γ true false s).bind fun p =>
      (projAt ext pg E U rec Γ tn i s p.2).map fun T => (.proj tn i p.1, T)
  | .sort _ | .lam _ _ | .forallE _ _ => .no

/-- `e₁ ≡ w : T`, then the comparison of `w` with `e₂`, the rest of the chain (`tail`), joined at
`T`. -/
def transL (rec tail : Task → Res Expr) (Γ : List LocalDecl) (w T e₂ : Expr) : Res Expr :=
  (tail (.synth Γ w e₂)).bind fun T₂ => (conv rec Γ T₂ T).map fun _ => T

/-- The comparison of `e₁` with `w`, the rest of the chain (`tail`), then `e₂ ≡ w : T`, joined at
the first type. -/
def transR (rec tail : Task → Res Expr) (Γ : List LocalDecl) (e₁ w T : Expr) : Res Expr :=
  (tail (.synth Γ e₁ w)).bind fun T₁ => (conv rec Γ T T₁).map fun _ => T₁

/-! ### Eta and proof irrelevance -/

/-- Function eta for `fun x : A => b` against `e`: `e` has a product type over `A`, and the
abstraction is compared with `fun x : A => e x`. -/
def etaL (rec : Task → Res Expr) (Γ : List LocalDecl) (A b e : Expr) : Res Expr :=
  (rec (.synth Γ e e)).bind fun T =>
  (toPi rec Γ T).bind fun AB =>
  (conv rec Γ (.forallE AB.1 AB.2) (.forallE A AB.2)).bind fun _ =>
  (rec (.synth Γ (.lam A b) (.lam A (.app e.lift (.bvar 0))))).bind fun T₁ =>
  (conv rec Γ T₁ (.forallE A AB.2)).map fun _ => .forallE A AB.2

/-- Function eta, when exactly one side is an abstraction. -/
def etaJ (rec : Task → Res Expr) (Γ : List LocalDecl) : Expr → Expr → Res Expr
  | .lam _ _, .lam _ _ => .no
  | .lam A b, e => etaL rec Γ A b e
  | e, .lam A b => etaL rec Γ A b e
  | _, _ => .no

/-- Whether an expression can possibly have a type in `Prop`: `Sort`, `Pi`, and natural literals
always synthesize a type whose own type is at a successor sort, never `Sort 0`. Abstractions
(which may inhabit a dependent proposition) and string literals (whose type `String` is not fixed
to `Sort 1` by `strLitOK` in arbitrary environments) return `true`. -/
def mayBeProof : Expr → Bool
  | .sort _ | .forallE _ _ | .lit (.natVal _) => false
  | _ => true

/-- Early proof irrelevance: skip syntactic non-proofs via `mayBeProof`; otherwise synthesize
`h : p` and check `isProp p`, falling back to `fallback ()` without touching `h'` if either
returns `.no`. Once `h` is established to be a proof of a `Prop`, synthesize `h' : p'` and check
`conv p' p` with no fallback (returning `.no` immediately on ill-typed `h'` or non-convertible
`Prop` types). Exhaustion (`.out`) propagates at every premise. -/
def irrelOrElse (U : Nat) (rec : Task → Res Expr) (Γ : List LocalDecl) (h h' : Expr)
    (fallback : Unit → Res Expr) : Res Expr :=
  if mayBeProof h then
    (rec (.synth Γ h h)).bindElse
      (fun p =>
        (isProp U rec Γ p).bindElse
          (fun _ =>
            (rec (.synth Γ h' h')).bind fun p' =>
            (conv rec Γ p' p).map fun _ => p)
          fallback)
      fallback
  else fallback ()

/-! ### The step and its iteration -/

/-- The head constants of two terms differ: both are headed by constants of different names, or
exactly one is headed by a constant. -/
def headsDiffer (e₁ e₂ : Expr) : Bool :=
  match (spine e₁ []).1, (spine e₂ []).1 with
  | .const c _, .const c' _ => !nameEqB c c'
  | .const _ _, _ | _, .const _ _ => true
  | _, _ => false

/-- A delta or literal step on `e₁`, joined with the comparison of the result with `e₂`; when
`e₁` takes no such step, the same on `e₂`. -/
def unfoldJ (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (rec tail : Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  (stepJ ext pg E eqL arithL U safety rec Γ true false e₁).bindElse
    (fun p => transL rec tail Γ p.1 p.2 e₂) fun _ =>
  (stepJ ext pg E eqL arithL U safety rec Γ true false e₂).bindElse
    (fun p => transR rec tail Γ e₁ p.1 p.2) fun _ => .no

/-- Literals of either kind have a direct comparison. Expansion to a
constructor remains available when only one side is a literal. -/
def literal : Expr → Bool
  | .lit _ => true
  | _ => false

/-- Try structural equality and compare literal values first. Otherwise try a core step on either
side (preserving `ir`), then when `ir` is `true` try early proof irrelevance (`irrelOrElse`) once
before congruence and unfolding (whose delta continuations run with `ir = false`), function eta,
and structure eta. -/
def synthStepAt (ir : Bool) (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  if e₁.eqB e₂ then cong ext pg E U safety rec Γ e₁ e₁
  else if literal e₁ && literal e₂ then .no
  else
    (stepJ ext pg E eqL arithL U safety rec Γ false false e₁).bindElse
      (fun p => transL rec (tail ir) Γ p.1 p.2 e₂) fun _ =>
    (stepJ ext pg E eqL arithL U safety rec Γ false false e₂).bindElse
      (fun p => transR rec (tail ir) Γ e₁ p.1 p.2) fun _ =>
    let body : Unit → Res Expr := fun _ =>
      (if headsDiffer e₁ e₂ then
          (unfoldJ ext pg E eqL arithL U safety rec (tail false) Γ e₁ e₂).orElse fun _ =>
            cong ext pg E U safety rec Γ e₁ e₂
        else
          (cong ext pg E U safety rec Γ e₁ e₂).orElse fun _ =>
            unfoldJ ext pg E eqL arithL U safety rec (tail false) Γ e₁ e₂).orElse fun _ =>
      (etaJ rec Γ e₁ e₂).orElse fun _ => etaStructJ ext pg E U safety rec Γ e₁ e₂
    if ir then irrelOrElse U rec Γ e₁ e₂ body else body ()

/-- Initial comparison step with early proof irrelevance enabled (`ir = true`). -/
abbrev synthStep (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  synthStepAt true ext pg E eqL arithL U safety rec tail Γ e₁ e₂

/-- A comparison of two literals commits only to the equality of their
values. A matching value still needs a typing derivation. -/
theorem synthStepAt_literals (ir : Bool) (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqL : List Equation) (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr) (Γ : List LocalDecl)
    (l r : _root_.Lean.Literal) :
    synthStepAt ir ext pg E eqL arithL U safety rec tail Γ (.lit l) (.lit r) =
      if Expr.lit l = Expr.lit r then cong ext pg E U safety rec Γ (.lit l) (.lit l) else .no := by
  simp only [synthStepAt, literal, Bool.and_self, ↓reduceIte]
  split <;> rename_i h
  · rw [ite_eq_left (Expr.eqB_iff.mp h)]
  · rw [ite_eq_right (mt Expr.eqB_iff.mpr h)]

theorem synthStep_literals (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqL : List Equation) (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr) (Γ : List LocalDecl)
    (l r : _root_.Lean.Literal) :
    synthStep ext pg E eqL arithL U safety rec tail Γ (.lit l) (.lit r) =
      if Expr.lit l = Expr.lit r then cong ext pg E U safety rec Γ (.lit l) (.lit l) else .no :=
  synthStepAt_literals true ext pg E eqL arithL U safety rec tail Γ l r

theorem synthStepAt_literal_clash (ir : Bool) (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqL : List Equation) (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr) (Γ : List LocalDecl)
    {l r : _root_.Lean.Literal} (ne : l ≠ r) :
    synthStepAt ir ext pg E eqL arithL U safety rec tail Γ (.lit l) (.lit r) = .no := by
  rw [synthStepAt_literals, ite_eq_right (mt Expr.lit.inj ne)]

theorem synthStep_literal_clash (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqL : List Equation) (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr) (Γ : List LocalDecl)
    {l r : _root_.Lean.Literal} (ne : l ≠ r) :
    synthStep ext pg E eqL arithL U safety rec tail Γ (.lit l) (.lit r) = .no :=
  synthStepAt_literal_clash true ext pg E eqL arithL U safety rec tail Γ ne

/-- **Reducing a type**: a sort or a product is reduced; otherwise a head step at a sort, and the
rest of the reduction. -/
def whnfStep (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (rec tail : Task → Res Expr)
    (Γ : List LocalDecl) : Expr → Res Expr
  | .sort u => .ok (.sort u)
  | .forallE A B => .ok (.forallE A B)
  | T =>
    (stepJ ext pg E eqL arithL U safety rec Γ true false T).bindElse
      (fun p => (toSort rec Γ p.2).bind fun _ => tail (.whnfTy Γ p.1)) fun _ => .ok T

/-- **The step**, parameterized by whether early proof irrelevance (`ir`) is active, over the
answers `rec` to the premises of a rule and `tail` to the rest of a chain of steps. -/
def stepAt (ir : Bool) (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr) :
    Task → Res Expr
  | .synth Γ e₁ e₂ => synthStepAt ir ext pg E eqL arithL U safety rec tail Γ e₁ e₂
  | .whnfTy Γ T => whnfStep ext pg E eqL arithL U safety rec (tail true) Γ T

/-- Initial step (`ir = true`). -/
abbrev step (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr) :
    Task → Res Expr :=
  stepAt true ext pg E eqL arithL U safety rec tail

/-- **A chain of steps at one level of the search**: the premises of a rule are answered by `rec`,
one level down, and after a step on one side the chain continues at this level, for at most
`chain` more steps, carrying the one-shot early proof-irrelevance flag `ir`. -/
def runChainAt (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (rec : Task → Res Expr) :
    Nat → Bool → Task → Res Expr
  | 0, ir => stepAt ir ext pg E eqL arithL U safety rec fun _ _ => .out
  | chain + 1, ir =>
    stepAt ir ext pg E eqL arithL U safety rec
      (runChainAt ext pg E eqL arithL U safety rec chain)

/-- A chain starting with early proof irrelevance enabled (`ir = true`). -/
abbrev runChain (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (chain : Nat) : Task → Res Expr :=
  runChainAt ext pg E eqL arithL U safety rec chain true

/-- The steps a chain may take at a level of the search with `fuel` levels below it, besides
the first two. -/
def chainBudget (fuel : Nat) : Nat := fuel * fuel

/-- **The search**: the premises of a rule nested `fuel` deep, a chain of steps at each level
(`runChain`); it ends at the end of the fuel or of a chain. -/
def run (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) : Nat → Task → Res Expr
  | 0, _ => .out
  | fuel + 1, t =>
    runChain ext pg E eqL arithL U safety (run ext pg E eqL arithL U safety fuel)
      (chainBudget fuel).succ t

/-- The answers of the search with premises nested `fuel` deep: its results. -/
def chk (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (fuel : Nat) (t : Task) :
    Option Expr :=
  (run ext pg E eqL arithL U safety fuel t).toOption

/-- **The checker**: compare `e₁` with `e₂` in `Γ`, with the extensions when `ext`, the equations
`eqL`, arithmetic by the operations `arithL`, `U` universe parameters and the safety `safety`, with
premises nested at most `fuel` deep. -/
def synth (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (fuel : Nat) (Γ : List LocalDecl)
    (e₁ e₂ : Expr) : Option Expr :=
  chk ext pg E eqL arithL U safety fuel (.synth Γ e₁ e₂)

/-- The search for `Γ ⊢ e₁ ≡ e₂ : A`: it compares `e₁` with `e₂` at a type that converts to `A`. -/
def checkRes (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (fuel : Nat) (Γ : List LocalDecl)
    (e₁ e₂ A : Expr) : Res Unit :=
  (run ext pg E eqL arithL U safety fuel (.synth Γ e₁ e₂)).bind fun A' =>
    conv (run ext pg E eqL arithL U safety fuel) Γ A' A

/-- **Checking** `Γ ⊢ e₁ ≡ e₂ : A`: the search finds a result. -/
def check (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (fuel : Nat) (Γ : List LocalDecl)
    (e₁ e₂ A : Expr) : Bool :=
  (checkRes ext pg E eqL arithL U safety fuel Γ e₁ e₂ A).isOk

/-- **The operations admitted to arithmetic**: with the extensions on and the Prelude's `Nat`
declared, the operations whose claims (`NatOp.claims`: the typing of `Nat.zero`, `Nat.succ` and
the operation, and the defining equations of the operation and of those its definition uses, over
variables) the checker decides, without arithmetic. -/
def arithAdmit (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (U : Nat)
    (safety : DefinitionSafety) (fuel : Nat) : List NatOp :=
  match E.lookup natName with
  | some ci =>
    if ext && ci.isNatInductB then
      NatOp.all.filter fun op => op.claims.all fun c =>
        check ext pg E eqL [] U safety fuel (c.ctx.map .cdecl) c.lhs c.rhs c.ty
    else []
  | none => []

/-! ## 4. Soundness -/

section Soundness

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
  {eqL : List Equation} {arithL : List NatOp} {U : Nat} {safety : DefinitionSafety}
  {rec tail : Task → Res Expr}

theorem toSort_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl} {T : Expr}
    {u : VLevel} (h : toSort rec Γ T = .ok u) : Lift ext pg E eqs U safety Γ T (.sort u) := by
  unfold toSort at h
  split at h
  · cases h; exact Lift.refl _
  · split at h
    · next u' hw => cases h; exact hrec _ _ hw
    · cases h
    · cases h

theorem toPi_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl} {T A B : Expr}
    (h : toPi rec Γ T = .ok (A, B)) : Lift ext pg E eqs U safety Γ T (.forallE A B) := by
  unfold toPi at h
  split at h
  · cases h; exact Lift.refl _
  · split at h
    · next A' B' hw => cases h; exact hrec _ _ hw
    · cases h
    · cases h

theorem conv_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl} {T T' : Expr}
    {u : Unit} (h : conv rec Γ T T' = .ok u) : Lift ext pg E eqs U safety Γ T T' := by
  unfold conv at h
  split at h
  · next he => rw [Expr.eqB_iff.mp he]; exact Lift.refl _
  · obtain ⟨S, hS, h⟩ := Res.bind_eq_ok h
    obtain ⟨v, hv, -⟩ := Res.map_eq_ok h
    exact Lift.of_sort (toSort_sound hrec hv _ _ (hrec _ _ hS))

theorem argJ_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {f f' T a a' R : Expr} (hf : TypedDefEq ext pg E eqs U safety Γ f f' T)
    (h : argJ rec Γ T a a' = .ok R) :
    TypedDefEq ext pg E eqs U safety Γ (.app f a) (.app f' a') R := by
  unfold argJ at h
  obtain ⟨⟨A, B⟩, hpi, h⟩ := Res.bind_eq_ok h
  obtain ⟨A', ha, h⟩ := Res.bind_eq_ok h
  obtain ⟨_, hc, rfl⟩ := Res.map_eq_ok h
  exact .appDF (toPi_sound hrec hpi _ _ hf) (conv_sound hrec hc _ _ (hrec _ _ ha))

theorem constJ_sound {Γ : List LocalDecl} {c : Name} {ls ls' : List VLevel} {A : Expr}
    (h : constJ E U safety c ls ls' = some A) :
    TypedDefEq ext pg E eqs U safety Γ (.const c ls) (.const c ls') A := by
  unfold constJ at h
  split at h
  · next ci hci =>
    split at h
    · next hc =>
      cases h
      exact .constDF hci hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
        (forall₂_of_levelsEqvB hc.2.2.2.2.2)
    · cases h
  · cases h

theorem typedAt_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {e T : Expr} {u : Unit} (h : typedAt rec Γ e T = .ok u) :
    TypedDefEq ext pg E eqs U safety Γ e e T := by
  unfold typedAt at h
  obtain ⟨T', hT, h⟩ := Res.bind_eq_ok h
  exact conv_sound hrec h _ _ (hrec _ _ hT)

theorem natLitOK_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl} {n : Nat}
    {u : Unit} (h : natLitOK ext E rec Γ n = .ok u) :
    TypedDefEq ext pg E eqs U safety Γ (.lit (.natVal n)) (natLitToConstructor n)
      (.const natName []) := by
  unfold natLitOK at h
  split at h
  · next ci hci =>
    split at h
    · next hc =>
      rw [Bool.and_eq_true] at hc
      obtain ⟨hext, hnat⟩ := hc
      have hN := hci.trans (congrArg some (ConstInfo.isNatInductB_iff.mp hnat))
      obtain ⟨_, hz, h⟩ := Res.bind_eq_ok h
      cases n with
      | zero => exact .natLitDF hext hN (typedAt_sound hrec hz)
      | succ k => exact lit_ctor hext hN (typedAt_sound hrec hz) (typedAt_sound hrec h) (k + 1)
    · cases h
  · cases h

theorem strLitOK_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {s : String} {u : Unit} (h : strLitOK ext E safety rec Γ s = .ok u) :
    TypedDefEq ext pg E eqs U safety Γ (.lit (.strVal s)) (strLitToConstructor s)
      (.const stringName []) := by
  unfold strLitOK at h
  split at h
  · next ci hci =>
    split at h
    · next hc =>
      rw [Bool.and_eq_true] at hc
      obtain ⟨hext, hc⟩ := hc
      obtain ⟨T, hT, h⟩ := Res.bind_eq_ok h
      exact .strLitDF hext ⟨ci, hci, of_decide_eq_true hc⟩ (conv_sound hrec h _ _ (hrec _ _ hT))
    · cases h
  · cases h

theorem isProp_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl} {p : Expr}
    {u : Unit} (h : isProp U rec Γ p = .ok u) :
    TypedDefEq ext pg E eqs U safety Γ p p (.sort .zero) := by
  unfold isProp at h
  obtain ⟨S, hS, h⟩ := Res.bind_eq_ok h
  obtain ⟨v, hv, h⟩ := Res.bind_eq_ok h
  have hz := of_decide_eq_true (Res.guard_eq_ok h)
  exact .defeqDF (.sortDF hz.1 trivial hz.2) (toSort_sound hrec hv _ _ (hrec _ _ hS))

/-- The literal walk: the types met are products at each value, each next type is the body
instantiated by the value, and the guard holds at each step. -/
theorem walk_sound {guard : Nat → Expr → Expr → Expr → Res Unit}
    {G : Nat → Expr → Expr → Expr → Prop}
    (hG : ∀ k v d b u, guard k v d b = .ok u → G k v d b) :
    ∀ {k : Nat} {r : Expr} {vs rs ds bs : List Expr},
      walk guard k r vs = .ok (rs, ds, bs) →
      rs.length = vs.length + 1 ∧ ds.length = vs.length ∧ bs.length = vs.length ∧
      rs[0]? = some r ∧
      (∀ j < vs.length,
        rs[j]? = some (.forallE (ds.getD j (.sort .zero)) (bs.getD j (.sort .zero)))) ∧
      (∀ j < vs.length,
        rs[j + 1]? = some ((bs.getD j (.sort .zero)).inst (vs.getD j (.sort .zero)))) ∧
      (∀ j < vs.length,
        G (k + j) (vs.getD j (.sort .zero)) (ds.getD j (.sort .zero)) (bs.getD j (.sort .zero)))
  | _, _, [], _, _, _, h => by
    simp only [walk, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> intro j hj <;> simp at hj
  | k, r, v :: vs, rs, ds, bs, h => by
    cases r with
    | forallE dom body =>
      unfold walk at h
      obtain ⟨_, hg, h⟩ := Res.bind_eq_ok h
      obtain ⟨⟨rs', ds', bs'⟩, hw, h⟩ := Res.map_eq_ok h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨h1, h3, h4, h0, hs, hi, hgd⟩ := walk_sound hG hw
      refine ⟨by simp [h1], by simp [h3], by simp [h4], rfl, ?_, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => rfl
        | succ j => exact hs j (by simp at hj; omega)
      · intro j hj
        cases j with
        | zero => exact h0
        | succ j => exact hi j (by simp at hj; omega)
      · intro j hj
        cases j with
        | zero => exact hG _ _ _ _ _ hg
        | succ j =>
          have := hgd j (by simp at hj; omega)
          rwa [show k + 1 + j = k + (j + 1) by omega] at this
    | _ => simp [walk] at h

/-- An entry read with a default inside the list is the entry. -/
theorem getElem?_of_getD {α : Type} {l : List α} {k : Nat} {d x : α} (hk : k < l.length)
    (h : l.getD k d = x) : l[k]? = some x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at h
  rw [List.getElem?_eq_getElem hk, ← h]
  rfl

theorem projGuard_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {nP : Nat} {sl : VLevel} : ∀ k d b u, projGuard pg U rec Γ nP sl k d b = .ok u →
      (nP ≤ k → ¬ projStructNeverProp pg sl → b.hasLooseBVar 0 = true →
        TypedDefEq ext pg E eqs U safety Γ d d (.sort .zero)) := by
  intro k d b u hg hk hnp hb
  unfold projGuard at hg
  split at hg
  · exact isProp_sound hrec hg
  · next hc =>
    cases hl : neverPropB pg sl
    · simp [hk, hl, hb] at hc
    · exact absurd (neverPropB_sound hl) hnp

/-- A projection typed at the type of a comparison of its structures (`projAt`). -/
theorem projAt_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {tn : Name} {i : Nat} {s₁ s₂ T A : Expr} (hs₀ : TypedDefEq ext pg E eqs U safety Γ s₁ s₂ T)
    (h : projAt ext pg E U rec Γ tn i s₁ T = .ok A) :
    TypedDefEq ext pg E eqs U safety Γ (.proj tn i s₁) (.proj tn i s₂) A := by
  unfold projAt at h
  split at h
  · next hext =>
    split at h
    · next r hr =>
      obtain ⟨T', hT', h⟩ := Res.bind_eq_ok h
      split at h
      · next tn' ls args hsp =>
        split at h
        · next hc =>
          obtain ⟨_, hty, h⟩ := Res.bind_eq_ok h
          obtain ⟨⟨rs, ds, bs⟩, hw, h⟩ := Res.bind_eq_ok h
          split at h
          · next fieldTy fb hlast =>
            obtain ⟨S', hS', h⟩ := Res.bind_eq_ok h
            obtain ⟨fl, hfl, h⟩ := Res.bind_eq_ok h
            obtain ⟨_, hallow, rfl⟩ := Res.map_eq_ok h
            have hallow := Res.guard_eq_ok hallow
            obtain ⟨htn, hi, hlen, hu1, hu2, hwf, hlwf⟩ := hc
            obtain rfl := nameEqB_iff.mp htn
            obtain ⟨nN, allNms, isRefl, uInd, uCtor, hl1, hl2, hΓT, hΔC⟩ := structRec?_sound hr
            have hT'e : (Expr.const tn' ls).appN
                (args.take r.nP ++ args.drop r.nP) = T' := by
              rw [List.take_append_drop]; exact spine_eq hsp
            have hsT : TypedDefEq ext pg E eqs U safety Γ
                ((Expr.const tn' ls).appN (args.take r.nP ++ args.drop r.nP))
                ((Expr.const tn' ls).appN (args.take r.nP ++ args.drop r.nP))
                (.sort (r.lT.inst ls)) := by
              rw [hT'e]; exact typedAt_sound hrec hty
            have hs : TypedDefEq ext pg E eqs U safety Γ s₁ s₂
                ((Expr.const tn' ls).appN (args.take r.nP ++ args.drop r.nP)) := by
              rw [hT'e]; exact (hrec _ _ hT') _ _ hs₀
            have hP : (args.take r.nP).length = r.nP := by
              rw [List.length_take]; omega
            have hI : (args.drop r.nP).length = r.nI := by
              rw [List.length_drop]; omega
            have hv : (args.take r.nP ++
                (List.range i).map fun j => Expr.proj tn' j s₁).length =
                r.nP + i := by
              rw [List.length_append, List.length_map, List.length_range, hP]
            obtain ⟨h1, h3, h4, h0, hst, hin, hgd⟩ :=
              walk_sound (G := fun k _ d b => r.nP ≤ k →
                  ¬ projStructNeverProp pg (r.lT.inst ls) → b.hasLooseBVar 0 = true →
                  TypedDefEq ext pg E eqs U safety Γ d d (.sort .zero))
                (fun k _ d b u hg => projGuard_sound hrec k d b u hg) hw
            rw [hv] at h1 h3 h4
            have hk : ∀ k : Fin (r.nP + i), k.val <
                (args.take r.nP ++
                  (List.range i).map fun j => Expr.proj tn' j s₁).length :=
              fun k => by rw [hv]; exact k.isLt
            exact .projLiteral (params := args.take r.nP) (indices := args.drop r.nP)
              hext hl1 hl2 hΓT hΔC hi hP hI hu1 hu2 hwf hlwf hsT hs h1 h3 h4 h0
              (fun k => hst k.val (hk k)) (fun k => hin k.val (hk k))
              (fun k hk' hnp hb => by
                have := hgd k.val (hk k)
                rw [Nat.zero_add] at this
                exact this hk' hnp hb)
              (getElem?_of_getD (by rw [h1]; omega) hlast)
              (toSort_sound hrec hfl _ _ (hrec _ _ hS'))
              (by
                rcases Bool.or_eq_true_iff.mp hallow with h | h
                · exact .inl (neverPropB_sound h)
                · exact .inr (of_decide_eq_true h))
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem projJ_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl} {tn : Name}
    {i : Nat} {s₁ s₂ A : Expr} (h : projJ ext pg E U rec Γ tn i s₁ s₂ = .ok A) :
    TypedDefEq ext pg E eqs U safety Γ (.proj tn i s₁) (.proj tn i s₂) A := by
  unfold projJ at h
  obtain ⟨T, hT, h⟩ := Res.bind_eq_ok h
  exact projAt_sound hrec (hrec _ _ hT) h

theorem projBetaJ_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {tn : Name} {i : Nat} {s w T : Expr} (h : projBetaJ ext pg E U rec Γ tn i s = .ok (w, T)) :
    TypedDefEq ext pg E eqs U safety Γ (.proj tn i s) w T := by
  unfold projBetaJ at h
  split at h
  · next r c ls args hr hsp =>
    split at h
    · next hc =>
      obtain ⟨hext, hcn, hi, hlen, hls⟩ := hc
      split at h
      · next val hval =>
        obtain ⟨T₀, hT₀, h⟩ := Res.bind_eq_ok h
        obtain ⟨T', hT', h⟩ := Res.bind_eq_ok h
        obtain ⟨_, hconv, h⟩ := Res.bind_eq_ok h
        obtain ⟨⟨aTys, aDoms, aBodies⟩, hw, he⟩ := Res.map_eq_ok h
        cases he
        obtain rfl := nameEqB_iff.mp hcn
        obtain ⟨nN, allNms, isRefl, uInd, uCtor, hl1, hl2, _, hΔC⟩ := structRec?_sound hr
        have hs := spine_eq hsp
        subst hs
        obtain ⟨h1, h3, h4, h0, hst, hin, hty⟩ :=
          walk_sound (G := fun _ v d _ => TypedDefEq ext pg E eqs U safety Γ v v d)
            (fun _ _ _ _ _ hg => typedAt_sound hrec hg) hw
        rw [hlen] at h1 h3 h4
        have hk : ∀ k : Fin (r.nP + r.nF), k.val < args.length :=
          fun k => by rw [hlen]; exact k.isLt
        exact .projBeta hext hl1 hl2 hΔC hls hi hlen hval h1 h3 h4 h0
          (fun k => hst k.val (hk k)) (fun k => hin k.val (hk k)) (fun k => hty k.val (hk k))
          (projJ_sound hrec hT₀) (conv_sound hrec hconv _ _ (hrec _ _ hT'))
      · cases h
    · cases h
  · cases h

theorem cong_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {e₁ e₂ A : Expr} (h : cong ext pg E U safety rec Γ e₁ e₂ = .ok A) :
    TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A := by
  unfold cong at h
  split at h
  · next i j =>
    split at h
    · next hij => subst hij; exact .bvar (localTy?_sound (Res.ofOption_eq_ok h))
    · cases h
  · next l l' =>
    split at h
    · next hl => cases h; exact .sortDF hl.1 hl.2.1 hl.2.2
    · cases h
  · next c ls c' ls' =>
    split at h
    · next hc => obtain rfl := nameEqB_iff.mp hc; exact constJ_sound (Res.ofOption_eq_ok h)
    · cases h
  · next f a f' a' =>
    obtain ⟨T, hT, h⟩ := Res.bind_eq_ok h
    exact argJ_sound hrec (hrec _ _ hT) h
  · next A b A' b' =>
    obtain ⟨S, hS, h⟩ := Res.bind_eq_ok h
    obtain ⟨u, hu, h⟩ := Res.bind_eq_ok h
    obtain ⟨B, hB, rfl⟩ := Res.map_eq_ok h
    exact .lamDF (toSort_sound hrec hu _ _ (hrec _ _ hS)) (hrec _ _ hB)
  · next A b A' b' =>
    obtain ⟨S, hS, h⟩ := Res.bind_eq_ok h
    obtain ⟨u, hu, h⟩ := Res.bind_eq_ok h
    obtain ⟨S', hb, h⟩ := Res.bind_eq_ok h
    obtain ⟨v, hv, rfl⟩ := Res.map_eq_ok h
    exact .forallEDF (toSort_sound hrec hu _ _ (hrec _ _ hS))
      (toSort_sound hrec hv _ _ (hrec _ _ hb))
  · next A v b A' v' b' =>
    split at h
    · next hext =>
      obtain ⟨S, hS, h⟩ := Res.bind_eq_ok h
      obtain ⟨u, hu, h⟩ := Res.bind_eq_ok h
      obtain ⟨T, hv, h⟩ := Res.bind_eq_ok h
      obtain ⟨_, hc, h⟩ := Res.bind_eq_ok h
      obtain ⟨B, hB, rfl⟩ := Res.map_eq_ok h
      exact .letDF hext (toSort_sound hrec hu _ _ (hrec _ _ hS))
        (conv_sound hrec hc _ _ (hrec _ _ hv)) (hrec _ _ hB)
    · cases h
  · next n n' =>
    split at h
    · next hn =>
      subst hn
      obtain ⟨_, hok, rfl⟩ := Res.map_eq_ok h
      have hl := natLitOK_sound hrec hok
      exact .trans hl (.symm hl)
    · cases h
  · next s s' =>
    split at h
    · next hs =>
      subst hs
      obtain ⟨_, hok, rfl⟩ := Res.map_eq_ok h
      have hl := strLitOK_sound hrec hok
      exact .trans hl (.symm hl)
    · cases h
  · next tn i s tn' i' s' =>
    split at h
    · next hc =>
      obtain ⟨htn, rfl⟩ := hc
      obtain rfl := nameEqB_iff.mp htn
      exact projJ_sound hrec h
    · cases h
  · cases h

theorem etaStructL_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {e c T : Expr} (h : etaStructL ext pg E U safety rec Γ e c = .ok T) :
    TypedDefEq ext pg E eqs U safety Γ e c T := by
  unfold etaStructL at h
  split at h
  · next cn ls args hsp =>
    split at h
    · next _ _ _ tn _ _ _ _ hcl =>
      split at h
      · next r hr =>
        split at h
        · next hc =>
          obtain ⟨hext, hcn, hnI, hrc, hle, hls, _⟩ := hc
          obtain ⟨T₁, h₁, h⟩ := Res.bind_eq_ok h
          obtain ⟨T₂, h₂, h⟩ := Res.bind_eq_ok h
          obtain ⟨T₃, h₃, h⟩ := Res.bind_eq_ok h
          obtain ⟨_, c₁, h⟩ := Res.bind_eq_ok h
          obtain ⟨_, c₂, h⟩ := Res.bind_eq_ok h
          obtain ⟨_, c₃, rfl⟩ := Res.map_eq_ok h
          obtain ⟨nN, allNms, isRefl, uInd, uCtor, hl1, hl2, _, hΔC⟩ := structRec?_sound hr
          rw [hnI, hrc] at hl1
          have hP : (args.take r.nP).length = r.nP := by rw [List.length_take]; omega
          have he := TypedDefEq.structEta (params := args.take r.nP) hext hl1 hl2 hΔC hls hP
            (conv_sound hrec c₁ _ _ (hrec _ _ h₁)) (conv_sound hrec c₂ _ _ (hrec _ _ h₂))
          exact .trans he (conv_sound hrec c₃ _ _ (cong_sound hrec h₃))
        · cases h
      · cases h
    · cases h
  · cases h

theorem etaStructJ_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {e₁ e₂ T : Expr} (h : etaStructJ ext pg E U safety rec Γ e₁ e₂ = .ok T) :
    TypedDefEq ext pg E eqs U safety Γ e₁ e₂ T := by
  unfold etaStructJ at h
  rcases Res.orElse_eq_ok h with h | h
  · exact etaStructL_sound hrec h
  · exact .symm (etaStructL_sound hrec h)

theorem spineCong_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl} :
    ∀ {f f' T : Expr} {args : List Expr} {R : Expr},
      TypedDefEq ext pg E eqs U safety Γ f f' T → spineCong rec Γ f f' T args = .ok R →
      TypedDefEq ext pg E eqs U safety Γ (f.appN args) (f'.appN args) R
  | _, _, _, [], _, hf, h => by cases h; exact hf
  | _, _, _, _ :: _, _, hf, h => by
    unfold spineCong at h
    obtain ⟨R', hR, h⟩ := Res.bind_eq_ok h
    have h' := spineCong_sound hrec (argJ_sound hrec hf hR) h
    exact h'

theorem closeJ_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {X x e T : Expr} {u : Unit} (hx : TypedDefEq ext pg E eqs U safety Γ X x T)
    (h : closeJ ext pg E U safety rec Γ x e T = .ok u) :
    TypedDefEq ext pg E eqs U safety Γ X e T := by
  unfold closeJ at h
  split at h
  · next he => rw [← Expr.eqB_iff.mp he]; exact hx
  · obtain ⟨T', hc, h⟩ := Res.bind_eq_ok h
    exact .trans hx (conv_sound hrec h _ _ (cong_sound hrec hc))

theorem eqStepAt_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {df : Equation} (hdf : eqs df) {e w T : Expr}
    (h : eqStepAt ext pg E U safety rec Γ e df = .ok (w, T)) :
    TypedDefEq ext pg E eqs U safety Γ e w T := by
  unfold eqStepAt at h
  split at h
  · next ls args _ =>
    split at h
    · next hc =>
      obtain ⟨T₀, h₀, h⟩ := Res.bind_eq_ok h
      obtain ⟨T₁, h₁, h⟩ := Res.bind_eq_ok h
      obtain ⟨_, hconv, h⟩ := Res.bind_eq_ok h
      obtain ⟨_, hclose, he⟩ := Res.map_eq_ok h
      cases he
      have hext : TypedDefEq ext pg E eqs U safety Γ (df.lhs.instL ls) (df.rhs.instL ls)
          (df.type.instL ls) :=
        .extra hdf hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
      exact .trans (.symm (closeJ_sound hrec (hrec _ _ h₀) hclose))
        (conv_sound hrec hconv _ _ (spineCong_sound hrec hext h₁))
    · cases h
  · cases h

theorem eqStep_sound (hrec : ResSound ext pg E eqs U safety rec) (hL : ∀ df ∈ eqL, eqs df)
    {Γ : List LocalDecl} {e w T : Expr} (h : eqStep ext pg E eqL U safety rec Γ e = .ok (w, T)) :
    TypedDefEq ext pg E eqs U safety Γ e w T := by
  obtain ⟨df, hdf, h⟩ := Res.findSome_eq_ok h
  exact eqStepAt_sound hrec (hL df hdf) h

theorem argStepJ_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {f T a a' S R : Expr} (hf : TypedDefEq ext pg E eqs U safety Γ f f T)
    (ha : TypedDefEq ext pg E eqs U safety Γ a a' S) (h : argStepJ rec Γ T a S = .ok R) :
    TypedDefEq ext pg E eqs U safety Γ (.app f a) (.app f a') R := by
  unfold argStepJ at h
  obtain ⟨⟨A, B⟩, hpi, h⟩ := Res.bind_eq_ok h
  obtain ⟨_, hc, rfl⟩ := Res.map_eq_ok h
  exact .appDF (toPi_sound hrec hpi _ _ hf) (conv_sound hrec hc _ _ ha)

theorem betaJ_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {f a w T : Expr} (h : betaJ rec Γ f a = .ok (w, T)) :
    TypedDefEq ext pg E eqs U safety Γ (.app f a) w T := by
  unfold betaJ at h
  split at h
  · next A b =>
    obtain ⟨B, hB, h⟩ := Res.bind_eq_ok h
    obtain ⟨A', hA, h⟩ := Res.bind_eq_ok h
    obtain ⟨_, hc, he⟩ := Res.map_eq_ok h
    cases he
    exact .beta (hrec _ _ hB) (conv_sound hrec hc _ _ (hrec _ _ hA))
  · cases h

theorem deltaJ_sound {Γ : List LocalDecl} {c : Name} {ls : List VLevel} {w T : Expr}
    (h : deltaJ E U safety c ls = some (w, T)) :
    TypedDefEq ext pg E eqs U safety Γ (.const c ls) w T := by
  unfold deltaJ at h
  split at h
  · next ci hci =>
    split at h
    · next val hval =>
      split at h
      · next hc => cases h; exact .delta hci hc.1 hval hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
      · cases h
    · cases h
  · cases h

/-- **The arithmetic step fires only on literals**: on an operation of `arithL` applied to two
literals, with the value Lean computes. -/
theorem arithJ_eq_some {arithL : List NatOp} {e w T : Expr} (h : arithJ arithL e = some (w, T)) :
    ∃ op ∈ arithL, ∃ m n, e = app2 op.name (litE m) (litE n) ∧ w = op.eval m n ∧
      T = .const op.ty [] := by
  unfold arithJ at h
  split at h
  · next c m n =>
    obtain ⟨op, hop, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have hn : nameEqB op.name c = true :=
      List.find?_some (p := fun op : NatOp => nameEqB op.name c) hop
    refine ⟨op, List.mem_of_find?_eq_some hop, m, n, ?_, rfl, rfl⟩
    rw [nameEqB_iff.mp hn]; rfl
  · cases h

theorem arithJ_sound (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) {Γ : List LocalDecl}
    {e w T : Expr} (h : arithJ arithL e = some (w, T)) : TypedDefEq ext pg E eqs U safety Γ e w T :=
  by obtain ⟨op, hop, m, n, rfl, rfl, rfl⟩ := arithJ_eq_some h; exact hA op hop Γ m n

theorem arithStepJ_sound (hrec : ResSound ext pg E eqs U safety rec)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) {Γ : List LocalDecl} {f a w T : Expr}
    {sa : Unit → Res (Expr × Expr)}
    (hsa : ∀ {a' S : Expr}, sa () = .ok (a', S) → TypedDefEq ext pg E eqs U safety Γ a a' S)
    (h : arithStepJ arithL rec Γ f a sa = .ok (w, T)) :
    TypedDefEq ext pg E eqs U safety Γ (.app f a) w T := by
  unfold arithStepJ at h
  rcases Res.orElse_eq_ok h with h | h
  · exact arithJ_sound hA (Res.ofOption_eq_ok h)
  · split at h
    · obtain ⟨⟨a', S⟩, hs, h⟩ := Res.bind_eq_ok h
      obtain ⟨Tf, hTf, h⟩ := Res.bind_eq_ok h
      obtain ⟨R, hR, he⟩ := Res.map_eq_ok h
      cases he
      exact argStepJ_sound hrec (hrec _ _ hTf) (hsa hs) hR
    · cases h

theorem zeroArgJ_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {e w T : Expr} (h : zeroArgJ ext E rec Γ e = .ok (w, T)) :
    TypedDefEq ext pg E eqs U safety Γ e w T := by
  unfold zeroArgJ at h
  split at h
  · next c =>
    split at h
    · next hc =>
      obtain ⟨_, hok, he⟩ := Res.map_eq_ok h
      cases he
      rw [nameEqB_iff.mp hc]
      exact .symm (natLitOK_sound hrec hok)
    · cases h
  · cases h

theorem succArgJ_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {f a w T : Expr} {sa : Unit → Res (Expr × Expr)}
    (hsa : ∀ {a' S : Expr}, sa () = .ok (a', S) → TypedDefEq ext pg E eqs U safety Γ a a' S)
    (h : succArgJ ext E rec Γ f a sa = .ok (w, T)) :
    TypedDefEq ext pg E eqs U safety Γ (.app f a) w T := by
  unfold succArgJ at h
  split at h
  · next c =>
    split at h
    · next hc =>
      split at h
      · next n =>
        obtain ⟨_, hok, he⟩ := Res.map_eq_ok h
        cases he; rw [nameEqB_iff.mp hc]; exact .symm (natLitOK_sound hrec hok)
      · obtain ⟨⟨a', S⟩, hs, h⟩ := Res.bind_eq_ok h
        obtain ⟨Tf, hTf, h⟩ := Res.bind_eq_ok h
        obtain ⟨R, hR, he⟩ := Res.map_eq_ok h
        cases he
        exact argStepJ_sound hrec (hrec _ _ hTf) (hsa hs) hR
    · cases h
  · cases h

theorem stepJ_sound (hrec : ResSound ext pg E eqs U safety rec) (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) {Γ : List LocalDecl} :
    ∀ {δ ν : Bool} {e w T : Expr},
      stepJ ext pg E eqL arithL U safety rec Γ δ ν e = .ok (w, T) →
      TypedDefEq ext pg E eqs U safety Γ e w T
  | _, _, .app f a, w, T, h => by
    simp only [stepJ] at h
    rcases Res.orElse_eq_ok h with h | h
    · split at h
      · exact succArgJ_sound hrec (fun hs => stepJ_sound hrec hL hA (e := a) hs) h
      · cases h
    rcases Res.orElse_eq_ok h with h | h
    · exact betaJ_sound hrec h
    rcases Res.orElse_eq_ok h with h | h
    · exact eqStep_sound hrec hL h
    rcases Res.orElse_eq_ok h with h | h
    · exact arithStepJ_sound hrec hA (fun hs => stepJ_sound hrec hL hA (e := a) hs) h
    rcases Res.bindElse_eq_ok h with ⟨⟨f', T'⟩, hf, h⟩ | ⟨-, h⟩
    · obtain ⟨R, hR, he⟩ := Res.map_eq_ok h
      cases he
      exact argJ_sound hrec (stepJ_sound hrec hL hA hf) hR
    split at h
    · rcases Res.bindElse_eq_ok h with ⟨⟨a', S⟩, ha, h⟩ | ⟨-, h⟩
      · obtain ⟨Tf, hTf, h⟩ := Res.bind_eq_ok h
        obtain ⟨R, hR, he⟩ := Res.map_eq_ok h
        cases he
        exact argStepJ_sound hrec (hrec _ _ hTf) (stepJ_sound hrec hL hA ha) hR
      · obtain ⟨a', -, h⟩ := Res.bind_eq_ok h
        obtain ⟨Tf, hTf, h⟩ := Res.bind_eq_ok h
        obtain ⟨R, hR, he⟩ := Res.map_eq_ok h
        cases he
        exact argJ_sound hrec (hrec _ _ hTf) hR
    · cases h
  | _, _, .const c ls, w, T, h => by
    simp only [stepJ] at h
    rcases Res.orElse_eq_ok h with h | h
    · split at h
      · exact zeroArgJ_sound hrec h
      · cases h
    rcases Res.orElse_eq_ok h with h | h
    · exact eqStep_sound hrec hL h
    · split at h
      · exact deltaJ_sound (Res.ofOption_eq_ok h)
      · cases h
  | _, _, .letE A v b, w, T, h => by
    simp only [stepJ] at h
    split at h
    · next hext =>
      obtain ⟨A', hv, h⟩ := Res.bind_eq_ok h
      obtain ⟨B, hb, h⟩ := Res.bind_eq_ok h
      obtain ⟨_, hc, he⟩ := Res.map_eq_ok h
      cases he
      exact .zeta hext (conv_sound hrec hc _ _ (hrec _ _ hv)) (hrec _ _ hb)
    · cases h
  | _, _, .bvar i, w, T, h => by
    simp only [stepJ] at h
    split at h
    · next hext => exact .bvarZeta hext (localVal?_sound (Res.ofOption_eq_ok h))
    · cases h
  | _, _, .lit (.natVal n), w, T, h => by
    simp only [stepJ] at h
    split at h
    · obtain ⟨_, hok, he⟩ := Res.map_eq_ok h
      cases he; exact natLitOK_sound hrec hok
    · cases h
  | _, _, .lit (.strVal s), w, T, h => by
    simp only [stepJ] at h
    split at h
    · obtain ⟨_, hok, he⟩ := Res.map_eq_ok h
      cases he; exact strLitOK_sound hrec hok
    · cases h
  | _, _, .proj tn i s, w, T, h => by
    simp only [stepJ] at h
    rcases Res.orElse_eq_ok h with h | h
    · exact projBetaJ_sound hrec h
    · obtain ⟨⟨s', S⟩, hs, h⟩ := Res.bind_eq_ok h
      obtain ⟨R, hR, he⟩ := Res.map_eq_ok h
      cases he
      exact projAt_sound hrec (stepJ_sound hrec hL hA hs) hR
  | _, _, .sort _, _, _, h | _, _, .lam _ _, _, _, h | _, _, .forallE _ _, _, _, h => by
    simp only [stepJ] at h; cases h

theorem transL_sound (hrec : ResSound ext pg E eqs U safety rec)
    (htail : ResSound ext pg E eqs U safety tail) {Γ : List LocalDecl}
    {e₁ w T e₂ A : Expr} (h₁ : TypedDefEq ext pg E eqs U safety Γ e₁ w T)
    (h : transL rec tail Γ w T e₂ = .ok A) : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A := by
  unfold transL at h
  obtain ⟨T₂, hT₂, h⟩ := Res.bind_eq_ok h
  obtain ⟨_, hc, rfl⟩ := Res.map_eq_ok h
  exact .trans h₁ (conv_sound hrec hc _ _ (htail _ _ hT₂))

theorem transR_sound (hrec : ResSound ext pg E eqs U safety rec)
    (htail : ResSound ext pg E eqs U safety tail) {Γ : List LocalDecl}
    {e₁ w T e₂ A : Expr} (h₂ : TypedDefEq ext pg E eqs U safety Γ e₂ w T)
    (h : transR rec tail Γ e₁ w T = .ok A) : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A := by
  unfold transR at h
  obtain ⟨T₁, hT₁, h⟩ := Res.bind_eq_ok h
  obtain ⟨_, hc, rfl⟩ := Res.map_eq_ok h
  exact .trans (htail _ _ hT₁) (.symm (conv_sound hrec hc _ _ h₂))

theorem etaL_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {A b e T : Expr} (h : etaL rec Γ A b e = .ok T) :
    TypedDefEq ext pg E eqs U safety Γ (.lam A b) e T := by
  unfold etaL at h
  obtain ⟨T₀, hT₀, h⟩ := Res.bind_eq_ok h
  obtain ⟨⟨A₀, B⟩, hpi, h⟩ := Res.bind_eq_ok h
  obtain ⟨_, hc, h⟩ := Res.bind_eq_ok h
  obtain ⟨T₁, hT₁, h⟩ := Res.bind_eq_ok h
  obtain ⟨_, hc', rfl⟩ := Res.map_eq_ok h
  have he : TypedDefEq ext pg E eqs U safety Γ e e (.forallE A B) :=
    conv_sound hrec hc _ _ (toPi_sound hrec hpi _ _ (hrec _ _ hT₀))
  exact .trans (conv_sound hrec hc' _ _ (hrec _ _ hT₁)) (.eta he)

theorem etaJ_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {e₁ e₂ T : Expr} (h : etaJ rec Γ e₁ e₂ = .ok T) :
    TypedDefEq ext pg E eqs U safety Γ e₁ e₂ T := by
  unfold etaJ at h
  split at h
  · cases h
  · exact etaL_sound hrec h
  · exact .symm (etaL_sound hrec h)
  · cases h

theorem irrelOrElse_sound (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {h₁ h₂ T : Expr} {fallback : Unit → Res Expr}
    (hfb : ∀ {A : Expr}, fallback () = .ok A → TypedDefEq ext pg E eqs U safety Γ h₁ h₂ A)
    (h : irrelOrElse U rec Γ h₁ h₂ fallback = .ok T) :
    TypedDefEq ext pg E eqs U safety Γ h₁ h₂ T := by
  unfold irrelOrElse at h
  split at h
  · rcases Res.bindElse_eq_ok h with ⟨p, hp, h⟩ | ⟨-, h⟩
    · rcases Res.bindElse_eq_ok h with ⟨_, hprop, h⟩ | ⟨-, h⟩
      · obtain ⟨p', hp', h⟩ := Res.bind_eq_ok h
        obtain ⟨_, hc, rfl⟩ := Res.map_eq_ok h
        exact .proofIrrel (isProp_sound hrec hprop) (hrec _ _ hp)
          (conv_sound hrec hc _ _ (hrec _ _ hp'))
      · exact hfb h
    · exact hfb h
  · exact hfb h

theorem unfoldJ_sound (hrec : ResSound ext pg E eqs U safety rec)
    (htail : ResSound ext pg E eqs U safety tail) (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (h : unfoldJ ext pg E eqL arithL U safety rec tail Γ e₁ e₂ = .ok A) :
    TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A := by
  unfold unfoldJ at h
  rcases Res.bindElse_eq_ok h with ⟨⟨w, T⟩, hs, h⟩ | ⟨-, h⟩
  · exact transL_sound hrec htail (stepJ_sound hrec hL hA hs) h
  rcases Res.bindElse_eq_ok h with ⟨⟨w, T⟩, hs, h⟩ | ⟨-, h⟩
  · exact transR_sound hrec htail (stepJ_sound hrec hL hA hs) h
  · cases h

theorem synthStepAt_sound {ir : Bool} {tail : Bool → Task → Res Expr}
    (hrec : ResSound ext pg E eqs U safety rec)
    (htail : ∀ b, ResSound ext pg E eqs U safety (tail b)) (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (h : synthStepAt ir ext pg E eqL arithL U safety rec tail Γ e₁ e₂ = .ok A) :
    TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A := by
  unfold synthStepAt at h
  split at h
  · next heq => obtain rfl := Expr.eqB_iff.mp heq; exact cong_sound hrec h
  split at h
  · cases h
  rcases Res.bindElse_eq_ok h with ⟨⟨w, T⟩, hs, h⟩ | ⟨-, h⟩
  · exact transL_sound hrec (htail ir) (stepJ_sound hrec hL hA hs) h
  rcases Res.bindElse_eq_ok h with ⟨⟨w, T⟩, hs, h⟩ | ⟨-, h⟩
  · exact transR_sound hrec (htail ir) (stepJ_sound hrec hL hA hs) h
  have hbody : ∀ {B : Expr},
      ((if headsDiffer e₁ e₂ then
          (unfoldJ ext pg E eqL arithL U safety rec (tail false) Γ e₁ e₂).orElse fun _ =>
            cong ext pg E U safety rec Γ e₁ e₂
        else
          (cong ext pg E U safety rec Γ e₁ e₂).orElse fun _ =>
            unfoldJ ext pg E eqL arithL U safety rec (tail false) Γ e₁ e₂).orElse fun _ =>
      (etaJ rec Γ e₁ e₂).orElse fun _ => etaStructJ ext pg E U safety rec Γ e₁ e₂) = .ok B →
      TypedDefEq ext pg E eqs U safety Γ e₁ e₂ B := by
    intro B hb
    rcases Res.orElse_eq_ok hb with hb | hb
    · split at hb
      · rcases Res.orElse_eq_ok hb with hb | hb
        · exact unfoldJ_sound hrec (htail false) hL hA hb
        · exact cong_sound hrec hb
      · rcases Res.orElse_eq_ok hb with hb | hb
        · exact cong_sound hrec hb
        · exact unfoldJ_sound hrec (htail false) hL hA hb
    rcases Res.orElse_eq_ok hb with hb | hb
    · exact etaJ_sound hrec hb
    · exact etaStructJ_sound hrec hb
  cases ir
  · exact hbody h
  · simp only [↓reduceIte] at h
    exact irrelOrElse_sound hrec hbody h

theorem synthStep_sound {tail : Bool → Task → Res Expr}
    (hrec : ResSound ext pg E eqs U safety rec)
    (htail : ∀ b, ResSound ext pg E eqs U safety (tail b)) (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (h : synthStep ext pg E eqL arithL U safety rec tail Γ e₁ e₂ = .ok A) :
    TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A :=
  synthStepAt_sound hrec htail hL hA h

theorem whnfStep_sound (hrec : ResSound ext pg E eqs U safety rec)
    (htail : ResSound ext pg E eqs U safety tail) (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) {Γ : List LocalDecl} {T R : Expr}
    (h : whnfStep ext pg E eqL arithL U safety rec tail Γ T = .ok R) :
    Lift ext pg E eqs U safety Γ T R := by
  unfold whnfStep at h
  split at h
  · cases h; exact Lift.refl _
  · cases h; exact Lift.refl _
  · rcases Res.bindElse_eq_ok h with ⟨⟨w, S⟩, hs, h⟩ | ⟨-, h⟩
    · obtain ⟨u, hu, h⟩ := Res.bind_eq_ok h
      exact Lift.trans (Lift.of_sort (toSort_sound hrec hu _ _ (stepJ_sound hrec hL hA hs)))
        (htail _ _ h)
    · cases h; exact Lift.refl _

/-- **The step is sound** whenever the results it reads are. -/
theorem stepAt_sound {ir : Bool} {tail : Bool → Task → Res Expr}
    (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety)
    (hrec : ResSound ext pg E eqs U safety rec)
    (htail : ∀ b, ResSound ext pg E eqs U safety (tail b)) :
    ResSound ext pg E eqs U safety (stepAt ir ext pg E eqL arithL U safety rec tail) := by
  intro t r h
  cases t with
  | synth Γ e₁ e₂ => exact synthStepAt_sound hrec htail hL hA h
  | whnfTy Γ T => exact whnfStep_sound hrec (htail true) hL hA h

theorem step_sound {tail : Bool → Task → Res Expr}
    (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety)
    (hrec : ResSound ext pg E eqs U safety rec)
    (htail : ∀ b, ResSound ext pg E eqs U safety (tail b)) :
    ResSound ext pg E eqs U safety (step ext pg E eqL arithL U safety rec tail) :=
  stepAt_sound hL hA hrec htail

/-- A chain of steps is sound whenever the answers to the premises are. -/
theorem runChainAt_sound (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety)
    (hrec : ResSound ext pg E eqs U safety rec) :
    ∀ chain ir, ResSound ext pg E eqs U safety (runChainAt ext pg E eqL arithL U safety rec chain ir)
  | 0, _ => stepAt_sound hL hA hrec fun _ _ _ h => by cases h
  | chain + 1, _ => stepAt_sound hL hA hrec (runChainAt_sound hL hA hrec chain)

theorem runChain_sound (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety)
    (hrec : ResSound ext pg E eqs U safety rec) :
    ∀ chain, ResSound ext pg E eqs U safety (runChain ext pg E eqL arithL U safety rec chain) :=
  fun chain => runChainAt_sound hL hA hrec chain true

/-- **The search is sound**: every result holds, at every fuel. -/
theorem run_sound (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) :
    ∀ fuel, ResSound ext pg E eqs U safety (run ext pg E eqL arithL U safety fuel)
  | 0 => fun _ _ h => by simp [run] at h
  | fuel + 1 => runChain_sound hL hA (run_sound hL hA fuel) _

theorem chk_sound (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) :
    ∀ fuel, Sound ext pg E eqs U safety (chk ext pg E eqL arithL U safety fuel) :=
  fun fuel _ _ h => run_sound hL hA fuel _ _ (Res.toOption_eq_some h)

/-- **The checker is sound**: an answer is a judgment of the specification, for every set of
equations containing `eqL`, at the checker's projection policy, when the operations of `arithL`
have their literal families. -/
theorem synth_sound (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety)
    {fuel : Nat} {Γ : List LocalDecl}
    {e₁ e₂ A : Expr} (h : synth ext pg E eqL arithL U safety fuel Γ e₁ e₂ = some A) :
    TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A :=
  chk_sound hL hA fuel _ _ h

/-- **Checking is sound**. -/
theorem check_sound (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety)
    {fuel : Nat} {Γ : List LocalDecl}
    {e₁ e₂ A : Expr} (h : check ext pg E eqL arithL U safety fuel Γ e₁ e₂ A = true) :
    TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A := by
  unfold check checkRes at h
  obtain ⟨_, h⟩ := Res.isOk_eq_true h
  obtain ⟨A', hs, h⟩ := Res.bind_eq_ok h
  exact conv_sound (run_sound hL hA fuel) h _ _ (run_sound hL hA fuel _ _ hs)

/-- **Admission to arithmetic is sound**: in an environment whose stored terms are closed, every
admitted operation has its literal family (`NatOp.family`), so the checker may run with the
admitted operations. -/
theorem arithAdmit_sound (henv : EnvClosed E eqs) (hL : ∀ df ∈ eqL, eqs df) {fuel : Nat} :
    ∀ op ∈ arithAdmit ext pg E eqL U safety fuel, op.Family ext pg E eqs U safety := by
  intro op hop
  unfold arithAdmit at hop
  split at hop
  · next ci hci =>
    split at hop
    · next hc =>
      rw [Bool.and_eq_true] at hc
      obtain ⟨_, hall⟩ := List.mem_filter.mp hop
      exact NatLitArith.NatOp.family hc.1
        (hci.trans (congrArg some (ConstInfo.isNatInductB_iff.mp hc.2))) henv
        fun c hc' =>
          check_sound (arithL := []) hL (fun _ h => nomatch h) (List.all_eq_true.mp hall c hc')
    · cases hop
  · cases hop

end Soundness

/-! ## 5. Fuel

The end of the fuel is the only answer that depends on the fuel. Each piece of the step answers
as it does whenever the answers it reads do (`Res.Le`), since the end of the fuel never lets the
search continue with another alternative; so a result or a refusal at some fuel is the answer at
every larger fuel (`run_mono`). A refusal is then the checker's verdict, not the fuel's. -/

section Fuel

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqL : List Equation}
  {arithL : List NatOp} {U : Nat} {safety : DefinitionSafety}
  {rec₁ rec₂ tail₁ tail₂ : Task → Res Expr}

set_option hygiene false in
/-- A piece of the step built from the search's combinators answers as it does whenever the
answers it reads do. -/
local macro "res_mono" : tactic => `(tactic| repeat' first
  | exact h _
  | exact ht _
  | with_reducible apply toSort_le h | with_reducible apply toPi_le h
  | with_reducible apply conv_le h | with_reducible apply argJ_le h
  | with_reducible apply typedAt_le h | with_reducible apply natLitOK_le h
  | with_reducible apply strLitOK_le h | with_reducible apply isProp_le h
  | with_reducible apply projGuard_le h
  | with_reducible apply projAt_le h | with_reducible apply projJ_le h
  | with_reducible apply projBetaJ_le h | with_reducible apply etaStructL_le h
  | with_reducible apply cong_le h | with_reducible apply closeJ_le h
  | with_reducible apply spineCong_le h | with_reducible apply eqStepAt_le h
  | with_reducible apply ctorFor_le h | with_reducible apply argStepJ_le h
  | with_reducible apply transL_le h ht | with_reducible apply transR_le h ht
  | with_reducible apply etaL_le h | with_reducible apply unfoldJ_le h ht
  | with_reducible apply Res.bind_le | with_reducible apply Res.map_le
  | with_reducible apply Res.orElse_le | with_reducible apply Res.bindElse_le
  | with_reducible apply Res.findSome_le
  | (intro)
  | split
  | with_reducible exact Res.Le.refl _)

theorem toSort_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {T : Expr} :
    (toSort rec₁ Γ T).Le (toSort rec₂ Γ T) := by
  unfold toSort
  split
  · exact .refl _
  · rcases h (.whnfTy Γ T) with h' | h' <;> rw [h']
    · exact Res.out_le _
    · exact .refl _

theorem toPi_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {T : Expr} :
    (toPi rec₁ Γ T).Le (toPi rec₂ Γ T) := by
  unfold toPi
  split
  · exact .refl _
  · rcases h (.whnfTy Γ T) with h' | h' <;> rw [h']
    · exact Res.out_le _
    · exact .refl _

theorem conv_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {T T' : Expr} :
    (conv rec₁ Γ T T').Le (conv rec₂ Γ T T') := by
  unfold conv; res_mono

theorem argJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {T a a' : Expr} :
    (argJ rec₁ Γ T a a').Le (argJ rec₂ Γ T a a') := by
  unfold argJ; res_mono

theorem typedAt_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {e T : Expr} :
    (typedAt rec₁ Γ e T).Le (typedAt rec₂ Γ e T) := by
  unfold typedAt; res_mono

theorem natLitOK_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {n : Nat} :
    (natLitOK ext E rec₁ Γ n).Le (natLitOK ext E rec₂ Γ n) := by
  unfold natLitOK; res_mono

theorem strLitOK_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {s : String} :
    (strLitOK ext E safety rec₁ Γ s).Le (strLitOK ext E safety rec₂ Γ s) := by
  unfold strLitOK; res_mono

theorem isProp_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {p : Expr} :
    (isProp U rec₁ Γ p).Le (isProp U rec₂ Γ p) := by
  unfold isProp; res_mono

theorem walk_le {guard₁ guard₂ : Nat → Expr → Expr → Expr → Res Unit}
    (hg : ∀ k v d b, (guard₁ k v d b).Le (guard₂ k v d b)) :
    ∀ {k : Nat} {r : Expr} {vs : List Expr},
      (walk guard₁ k r vs).Le (walk guard₂ k r vs)
  | _, _, [] => .refl _
  | k, r, v :: vs => by
    cases r with
    | forallE A B =>
      unfold walk
      exact Res.bind_le (hg _ _ _ _) fun _ => Res.map_le (walk_le hg)
    | _ => exact .refl _

theorem projGuard_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {nP : Nat}
    {sl : VLevel} {k : Nat} {d b : Expr} :
    (projGuard pg U rec₁ Γ nP sl k d b).Le (projGuard pg U rec₂ Γ nP sl k d b) := by
  unfold projGuard; res_mono

theorem projAt_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {tn : Name} {i : Nat}
    {s T : Expr} : (projAt ext pg E U rec₁ Γ tn i s T).Le (projAt ext pg E U rec₂ Γ tn i s T) := by
  unfold projAt
  split
  · split
    · refine Res.bind_le (h _) fun T' => ?_
      split
      · split
        · refine Res.bind_le (typedAt_le h) fun _ => ?_
          refine Res.bind_le (walk_le fun _ _ _ _ => projGuard_le h) fun w => ?_
          split
          · refine Res.bind_le (h _) fun S' => ?_
            exact Res.bind_le (toSort_le h) fun _ => .refl _
          · exact .refl _
        · exact .refl _
      · exact .refl _
    · exact .refl _
  · exact .refl _

theorem projJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {tn : Name} {i : Nat}
    {s₁ s₂ : Expr} :
    (projJ ext pg E U rec₁ Γ tn i s₁ s₂).Le (projJ ext pg E U rec₂ Γ tn i s₁ s₂) := by
  unfold projJ; res_mono

theorem projBetaJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {tn : Name} {i : Nat}
    {s : Expr} : (projBetaJ ext pg E U rec₁ Γ tn i s).Le (projBetaJ ext pg E U rec₂ Γ tn i s) := by
  unfold projBetaJ
  split
  · split
    · split
      · refine Res.bind_le (projJ_le h) fun _ => Res.bind_le (h _) fun _ => ?_
        exact Res.bind_le (conv_le h) fun _ => Res.map_le (walk_le fun _ _ _ _ => typedAt_le h)
      · exact .refl _
    · exact .refl _
  · exact .refl _

theorem cong_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {e₁ e₂ : Expr} :
    (cong ext pg E U safety rec₁ Γ e₁ e₂).Le (cong ext pg E U safety rec₂ Γ e₁ e₂) := by
  unfold cong; res_mono

theorem etaStructL_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {e c : Expr} :
    (etaStructL ext pg E U safety rec₁ Γ e c).Le (etaStructL ext pg E U safety rec₂ Γ e c) := by
  unfold etaStructL; res_mono

theorem etaStructJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {e₁ e₂ : Expr} :
    (etaStructJ ext pg E U safety rec₁ Γ e₁ e₂).Le (etaStructJ ext pg E U safety rec₂ Γ e₁ e₂) := by
  unfold etaStructJ; res_mono

theorem closeJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {x e T : Expr} :
    (closeJ ext pg E U safety rec₁ Γ x e T).Le (closeJ ext pg E U safety rec₂ Γ x e T) := by
  unfold closeJ; res_mono

theorem spineCong_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} :
    ∀ {f f' T : Expr} {args : List Expr},
      (spineCong rec₁ Γ f f' T args).Le (spineCong rec₂ Γ f f' T args)
  | _, _, _, [] => .refl _
  | _, _, _, _ :: _ => Res.bind_le (argJ_le h) fun _ => spineCong_le h

theorem eqStepAt_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {e : Expr}
    {df : Equation} :
    (eqStepAt ext pg E U safety rec₁ Γ e df).Le (eqStepAt ext pg E U safety rec₂ Γ e df) := by
  unfold eqStepAt; res_mono

theorem eqStep_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {e : Expr} :
    (eqStep ext pg E eqL U safety rec₁ Γ e).Le (eqStep ext pg E eqL U safety rec₂ Γ e) :=
  Res.findSome_le (fun _ => eqStepAt_le h) _

theorem ctorFor_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {p a : Expr} :
    (ctorFor E rec₁ Γ p a).Le (ctorFor E rec₂ Γ p a) := by
  unfold ctorFor; res_mono

theorem argStepJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {T a S : Expr} :
    (argStepJ rec₁ Γ T a S).Le (argStepJ rec₂ Γ T a S) := by
  unfold argStepJ; res_mono

theorem arithStepJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {f a : Expr}
    {sa₁ sa₂ : Unit → Res (Expr × Expr)} (hsa : (sa₁ ()).Le (sa₂ ())) :
    (arithStepJ arithL rec₁ Γ f a sa₁).Le (arithStepJ arithL rec₂ Γ f a sa₂) := by
  unfold arithStepJ
  refine Res.orElse_le (.refl _) ?_
  split
  · exact Res.bind_le hsa fun _ => Res.bind_le (h _) fun _ => Res.map_le (argStepJ_le h)
  · exact .refl _

theorem zeroArgJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {e : Expr} :
    (zeroArgJ ext E rec₁ Γ e).Le (zeroArgJ ext E rec₂ Γ e) := by
  unfold zeroArgJ; res_mono

theorem succArgJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {f a : Expr}
    {sa₁ sa₂ : Unit → Res (Expr × Expr)} (hsa : (sa₁ ()).Le (sa₂ ())) :
    (succArgJ ext E rec₁ Γ f a sa₁).Le (succArgJ ext E rec₂ Γ f a sa₂) := by
  unfold succArgJ
  split
  · split
    · split
      · exact Res.map_le (natLitOK_le h)
      · exact Res.bind_le hsa fun _ => Res.bind_le (h _) fun _ => Res.map_le (argStepJ_le h)
    · exact .refl _
  · exact .refl _

theorem betaJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {f a : Expr} :
    (betaJ rec₁ Γ f a).Le (betaJ rec₂ Γ f a) := by
  unfold betaJ; res_mono

theorem stepJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} :
    ∀ {δ ν : Bool} {e : Expr},
      (stepJ ext pg E eqL arithL U safety rec₁ Γ δ ν e).Le
        (stepJ ext pg E eqL arithL U safety rec₂ Γ δ ν e)
  | δ, ν, .app f a => by
    simp only [stepJ]
    refine Res.orElse_le ?_ ?_
    · split
      · exact succArgJ_le h (stepJ_le h)
      · exact .refl _
    refine Res.orElse_le (betaJ_le h) ?_
    refine Res.orElse_le (eqStep_le h) ?_
    refine Res.orElse_le (arithStepJ_le h (stepJ_le h)) ?_
    refine Res.bindElse_le (stepJ_le h) (fun _ => Res.map_le (argJ_le h)) ?_
    split
    · refine Res.bindElse_le (stepJ_le h)
        (fun _ => Res.bind_le (h _) fun _ => Res.map_le (argStepJ_le h)) ?_
      exact Res.bind_le (ctorFor_le h) fun _ => Res.bind_le (h _) fun _ => Res.map_le (argJ_le h)
    · exact .refl _
  | δ, ν, .const c ls => by
    simp only [stepJ]
    refine Res.orElse_le ?_ (Res.orElse_le (eqStep_le h) (.refl _))
    split
    · exact zeroArgJ_le h
    · exact .refl _
  | δ, ν, .letE A v b => by simp only [stepJ]; res_mono
  | δ, ν, .bvar i => by simp only [stepJ]; res_mono
  | δ, ν, .lit (.natVal n) => by simp only [stepJ]; res_mono
  | δ, ν, .lit (.strVal s) => by simp only [stepJ]; res_mono
  | δ, ν, .proj tn i s => by
    simp only [stepJ]
    exact Res.orElse_le (projBetaJ_le h)
      (Res.bind_le (stepJ_le h) fun _ => Res.map_le (projAt_le h))
  | δ, ν, .sort _ | δ, ν, .lam _ _ | δ, ν, .forallE _ _ => by simp only [stepJ]; exact .refl _

theorem transL_le (h : ∀ t, (rec₁ t).Le (rec₂ t))
    (ht : ∀ t, (tail₁ t).Le (tail₂ t)) {Γ : List LocalDecl}
    {w T e₂ : Expr} : (transL rec₁ tail₁ Γ w T e₂).Le (transL rec₂ tail₂ Γ w T e₂) := by
  unfold transL; res_mono

theorem transR_le (h : ∀ t, (rec₁ t).Le (rec₂ t))
    (ht : ∀ t, (tail₁ t).Le (tail₂ t)) {Γ : List LocalDecl}
    {e₁ w T : Expr} : (transR rec₁ tail₁ Γ e₁ w T).Le (transR rec₂ tail₂ Γ e₁ w T) := by
  unfold transR; res_mono

theorem etaL_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {A b e : Expr} :
    (etaL rec₁ Γ A b e).Le (etaL rec₂ Γ A b e) := by
  unfold etaL; res_mono

theorem etaJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {e₁ e₂ : Expr} :
    (etaJ rec₁ Γ e₁ e₂).Le (etaJ rec₂ Γ e₁ e₂) := by
  unfold etaJ; res_mono

theorem irrelOrElse_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) {Γ : List LocalDecl} {e₁ e₂ : Expr}
    {fb₁ fb₂ : Unit → Res Expr} (hfb : (fb₁ ()).Le (fb₂ ())) :
    (irrelOrElse U rec₁ Γ e₁ e₂ fb₁).Le (irrelOrElse U rec₂ Γ e₁ e₂ fb₂) := by
  unfold irrelOrElse
  split
  · refine Res.bindElse_le (h _) (fun _ => ?_) hfb
    refine Res.bindElse_le (isProp_le h) (fun _ => ?_) hfb
    exact Res.bind_le (h _) fun _ => Res.map_le (conv_le h)
  · exact hfb

theorem unfoldJ_le (h : ∀ t, (rec₁ t).Le (rec₂ t))
    (ht : ∀ t, (tail₁ t).Le (tail₂ t)) {Γ : List LocalDecl}
    {e₁ e₂ : Expr} :
    (unfoldJ ext pg E eqL arithL U safety rec₁ tail₁ Γ e₁ e₂).Le
      (unfoldJ ext pg E eqL arithL U safety rec₂ tail₂ Γ e₁ e₂) := by
  unfold unfoldJ
  exact Res.bindElse_le (stepJ_le h) (fun _ => transL_le h ht)
    (Res.bindElse_le (stepJ_le h) (fun _ => transR_le h ht) (.refl _))

theorem synthStepAt_le {ir : Bool} {tail₁ tail₂ : Bool → Task → Res Expr}
    (h : ∀ t, (rec₁ t).Le (rec₂ t))
    (ht : ∀ b t, (tail₁ b t).Le (tail₂ b t)) {Γ : List LocalDecl}
    {e₁ e₂ : Expr} :
    (synthStepAt ir ext pg E eqL arithL U safety rec₁ tail₁ Γ e₁ e₂).Le
      (synthStepAt ir ext pg E eqL arithL U safety rec₂ tail₂ Γ e₁ e₂) := by
  unfold synthStepAt
  split
  · exact cong_le h
  split
  · exact .refl _
  refine Res.bindElse_le (stepJ_le h) (fun _ => transL_le h (ht ir)) ?_
  refine Res.bindElse_le (stepJ_le h) (fun _ => transR_le h (ht ir)) ?_
  have hbody :
      ((if headsDiffer e₁ e₂ then
          (unfoldJ ext pg E eqL arithL U safety rec₁ (tail₁ false) Γ e₁ e₂).orElse fun _ =>
            cong ext pg E U safety rec₁ Γ e₁ e₂
        else
          (cong ext pg E U safety rec₁ Γ e₁ e₂).orElse fun _ =>
            unfoldJ ext pg E eqL arithL U safety rec₁ (tail₁ false) Γ e₁ e₂).orElse fun _ =>
      (etaJ rec₁ Γ e₁ e₂).orElse fun _ => etaStructJ ext pg E U safety rec₁ Γ e₁ e₂).Le
      ((if headsDiffer e₁ e₂ then
          (unfoldJ ext pg E eqL arithL U safety rec₂ (tail₂ false) Γ e₁ e₂).orElse fun _ =>
            cong ext pg E U safety rec₂ Γ e₁ e₂
        else
          (cong ext pg E U safety rec₂ Γ e₁ e₂).orElse fun _ =>
            unfoldJ ext pg E eqL arithL U safety rec₂ (tail₂ false) Γ e₁ e₂).orElse fun _ =>
      (etaJ rec₂ Γ e₁ e₂).orElse fun _ => etaStructJ ext pg E U safety rec₂ Γ e₁ e₂) := by
    refine Res.orElse_le ?_ (Res.orElse_le (etaJ_le h) (etaStructJ_le h))
    split
    · exact Res.orElse_le (unfoldJ_le h (ht false)) (cong_le h)
    · exact Res.orElse_le (cong_le h) (unfoldJ_le h (ht false))
  cases ir
  · exact hbody
  · simp only [↓reduceIte]
    exact irrelOrElse_le h hbody

theorem synthStep_le {tail₁ tail₂ : Bool → Task → Res Expr}
    (h : ∀ t, (rec₁ t).Le (rec₂ t))
    (ht : ∀ b t, (tail₁ b t).Le (tail₂ b t)) {Γ : List LocalDecl}
    {e₁ e₂ : Expr} :
    (synthStep ext pg E eqL arithL U safety rec₁ tail₁ Γ e₁ e₂).Le
      (synthStep ext pg E eqL arithL U safety rec₂ tail₂ Γ e₁ e₂) :=
  synthStepAt_le h ht

theorem whnfStep_le (h : ∀ t, (rec₁ t).Le (rec₂ t))
    (ht : ∀ t, (tail₁ t).Le (tail₂ t)) {Γ : List LocalDecl}
    {T : Expr} :
    (whnfStep ext pg E eqL arithL U safety rec₁ tail₁ Γ T).Le
      (whnfStep ext pg E eqL arithL U safety rec₂ tail₂ Γ T) := by
  unfold whnfStep
  split
  · exact .refl _
  · exact .refl _
  · exact Res.bindElse_le (stepJ_le h) (fun _ => Res.bind_le (toSort_le h) fun _ => ht _) (.refl _)

theorem stepAt_le {ir : Bool} {tail₁ tail₂ : Bool → Task → Res Expr}
    (h : ∀ t, (rec₁ t).Le (rec₂ t)) (ht : ∀ b t, (tail₁ b t).Le (tail₂ b t)) (t : Task) :
    (stepAt ir ext pg E eqL arithL U safety rec₁ tail₁ t).Le
      (stepAt ir ext pg E eqL arithL U safety rec₂ tail₂ t) := by
  cases t with
  | synth Γ e₁ e₂ => exact synthStepAt_le h ht
  | whnfTy Γ T => exact whnfStep_le h (ht true)

theorem step_le {tail₁ tail₂ : Bool → Task → Res Expr}
    (h : ∀ t, (rec₁ t).Le (rec₂ t)) (ht : ∀ b t, (tail₁ b t).Le (tail₂ b t)) (t : Task) :
    (step ext pg E eqL arithL U safety rec₁ tail₁ t).Le
      (step ext pg E eqL arithL U safety rec₂ tail₂ t) :=
  stepAt_le h ht t

/-- A longer chain over answers that agree answers alike, unless the shorter one ends. -/
theorem runChainAt_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) :
    ∀ {c₁ c₂ : Nat}, c₁ ≤ c₂ → ∀ ir t, (runChainAt ext pg E eqL arithL U safety rec₁ c₁ ir t).Le
      (runChainAt ext pg E eqL arithL U safety rec₂ c₂ ir t)
  | 0, 0, _, _, t => stepAt_le h (fun _ _ => .refl _) t
  | 0, _ + 1, _, _, t => stepAt_le h (fun _ _ => Res.out_le _) t
  | _ + 1, _ + 1, hc, _, t => stepAt_le h (runChainAt_le h (Nat.le_of_succ_le_succ hc)) t
  | _ + 1, 0, hc, _, _ => absurd hc (Nat.not_succ_le_zero _)

theorem runChain_le (h : ∀ t, (rec₁ t).Le (rec₂ t)) :
    ∀ {c₁ c₂ : Nat}, c₁ ≤ c₂ → ∀ t, (runChain ext pg E eqL arithL U safety rec₁ c₁ t).Le
      (runChain ext pg E eqL arithL U safety rec₂ c₂ t) :=
  fun hc t => runChainAt_le h hc true t

theorem chainBudget_le_succ (fuel : Nat) : chainBudget fuel ≤ chainBudget (fuel + 1) :=
  Nat.mul_le_mul (Nat.le_succ fuel) (Nat.le_succ fuel)

/-- One more step of fuel answers as the search does, unless the search's fuel ends. -/
theorem run_le_succ :
    ∀ fuel t, (run ext pg E eqL arithL U safety fuel t).Le
      (run ext pg E eqL arithL U safety (fuel + 1) t)
  | 0, _ => Res.out_le _
  | fuel + 1, t => runChain_le (run_le_succ fuel) (Nat.succ_le_succ (chainBudget_le_succ fuel)) t

theorem run_le (fuel k : Nat) (t : Task) :
    (run ext pg E eqL arithL U safety fuel t).Le
      (run ext pg E eqL arithL U safety (fuel + k) t) := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact ih.trans (run_le_succ _ t)

/-- **More fuel keeps every result and every refusal**: an answer of the search other than the
end of the fuel is its answer at every larger fuel. -/
theorem run_mono {fuel fuel' : Nat} {t : Task} (hle : fuel ≤ fuel')
    (h : run ext pg E eqL arithL U safety fuel t ≠ .out) :
    run ext pg E eqL arithL U safety fuel' t = run ext pg E eqL arithL U safety fuel t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (run_le fuel k t).eq h

/-- **A refusal with fuel to spare is a refusal at every larger fuel.** -/
theorem run_no_mono {fuel fuel' : Nat} {t : Task} (hle : fuel ≤ fuel')
    (h : run ext pg E eqL arithL U safety fuel t = .no) :
    run ext pg E eqL arithL U safety fuel' t = .no :=
  (run_mono hle (by rw [h]; intro h'; cases h')).trans h

theorem checkRes_le (fuel k : Nat) (Γ : List LocalDecl) (e₁ e₂ A : Expr) :
    (checkRes ext pg E eqL arithL U safety fuel Γ e₁ e₂ A).Le
      (checkRes ext pg E eqL arithL U safety (fuel + k) Γ e₁ e₂ A) :=
  Res.bind_le (run_le fuel k _) fun _ => conv_le (run_le fuel k)

/-- **A check answered with fuel to spare is answered alike at every larger fuel.** -/
theorem checkRes_mono {fuel fuel' : Nat} {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (hle : fuel ≤ fuel') (h : checkRes ext pg E eqL arithL U safety fuel Γ e₁ e₂ A ≠ .out) :
    checkRes ext pg E eqL arithL U safety fuel' Γ e₁ e₂ A =
      checkRes ext pg E eqL arithL U safety fuel Γ e₁ e₂ A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (checkRes_le fuel k Γ e₁ e₂ A).eq h

/-- A comparison refused with fuel to spare has no answer at every larger fuel. -/
theorem synth_eq_none_of_no {fuel fuel' : Nat} {Γ : List LocalDecl} {e₁ e₂ : Expr}
    (hle : fuel ≤ fuel') (h : run ext pg E eqL arithL U safety fuel (.synth Γ e₁ e₂) = .no) :
    synth ext pg E eqL arithL U safety fuel' Γ e₁ e₂ = none := by
  show (run ext pg E eqL arithL U safety fuel' (.synth Γ e₁ e₂)).toOption = none
  rw [run_no_mono hle h]; rfl

/-- A diagonal comparison at positive fuel goes directly to congruence. -/
theorem run_diag_eq {fuel : Nat} {Γ : List LocalDecl} {e : Expr} :
    run ext pg E eqL arithL U safety (fuel + 1) (.synth Γ e e) =
      cong ext pg E U safety (run ext pg E eqL arithL U safety fuel) Γ e e := by
  show synthStepAt true ext pg E eqL arithL U safety _ _ Γ e e = _
  rw [synthStepAt, ite_eq_left (Expr.eqB_iff.mpr rfl)]

/-- Any expression excluded by `mayBeProof` never synthesizes a type in `Prop`, unconditionally
for every environment, context, and pair of fuels. -/
theorem mayBeProof_false_isProp_ne_ok {Γ : List LocalDecl} {e p : Expr} {f₁ f₂ : Nat}
    (hm : mayBeProof e = false)
    (hs : run ext pg E eqL arithL U safety f₁ (.synth Γ e e) = .ok p) :
    isProp U (run ext pg E eqL arithL U safety f₂) Γ p ≠ .ok () := by
  intro hp
  have hsort : ∀ {l : VLevel},
      isProp U (run ext pg E eqL arithL U safety f₂) Γ (.sort l) ≠ .ok () := by
    intro l h
    unfold isProp at h
    obtain ⟨S, hS, h⟩ := Res.bind_eq_ok h
    obtain ⟨v, hv, h⟩ := Res.bind_eq_ok h
    have hz := of_decide_eq_true (Res.guard_eq_ok h)
    cases f₂ with
    | zero => simp [run] at hS
    | succ m =>
      rw [run_diag_eq] at hS
      simp only [cong] at hS
      split at hS
      · cases hS
        simp only [toSort, Res.ok.injEq] at hv
        subst hv
        have hev := VLevel.equiv_def.mp hz.2 []
        simp [VLevel.eval] at hev
      · cases hS
  cases f₁ with
  | zero => simp [run] at hs
  | succ n =>
    rw [run_diag_eq] at hs
    cases e with
    | sort l =>
      simp only [cong] at hs
      split at hs
      · cases hs; exact hsort hp
      · cases hs
    | forallE A B =>
      simp only [cong] at hs
      obtain ⟨_, _, hs⟩ := Res.bind_eq_ok hs
      obtain ⟨u, _, hs⟩ := Res.bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := Res.bind_eq_ok hs
      obtain ⟨v, _, rfl⟩ := Res.map_eq_ok hs
      exact hsort hp
    | lit l =>
      cases l with
      | natVal k =>
        simp only [cong, ↓reduceIte] at hs
        obtain ⟨_, hnat, rfl⟩ := Res.map_eq_ok hs
        unfold natLitOK at hnat
        split at hnat
        · next ci hci =>
          split at hnat
          · next hc =>
            have hciEq := ConstInfo.isNatInductB_iff.mp ((Bool.and_eq_true _ _).mp hc).2
            unfold isProp at hp
            obtain ⟨S, hS, hp⟩ := Res.bind_eq_ok hp
            obtain ⟨v, hv, hp⟩ := Res.bind_eq_ok hp
            have hz := of_decide_eq_true (Res.guard_eq_ok hp)
            cases f₂ with
            | zero => simp [run] at hS
            | succ m =>
              rw [run_diag_eq] at hS
              simp only [cong, nameEqB_iff.mpr rfl, ↓reduceIte] at hS
              have hcj := Res.ofOption_eq_ok hS
              simp only [constJ, hci] at hcj
              split at hcj
              · cases hcj
                rw [hciEq] at hv
                simp only [natInductInfo, ConstInfo.type, Expr.instL, VLevel.inst, toSort,
                  Res.ok.injEq] at hv
                subst hv
                have hev := VLevel.equiv_def.mp hz.2 []
                simp [VLevel.eval] at hev
              · cases hcj
          · cases hnat
        · cases hnat
      | strVal _ => simp [mayBeProof] at hm
    | bvar _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | proj _ _ _ =>
      simp [mayBeProof] at hm

end Fuel

/-! ## 6. Checking a block -/

/-- The sort of a type, by the checker: the type compares with itself at a type that converts to
a sort. The answer is the search's: a sort, a refusal, or the end of the fuel. -/
def sortOf (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : Nat) : Block.SortOracle := fun U Γ A =>
  (run ext pg E eqL [] U safety fuel (.synth (Γ.map .cdecl) A A)).bind fun S =>
    toSort (run ext pg E eqL [] U safety fuel) (Γ.map .cdecl) S

/-- The extra weak-head question is only asked for a nonrecursive field
whose written type mentions the family. The answer is checked at the
field's declared universe in the context of earlier fields. -/
def fieldOracle (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : Nat) : Block.FieldOracle :=
  .fromWhnf (sortOf ext pg E eqL safety fuel) fuel fun U Γ A =>
    run ext pg E eqL [] U safety fuel (.whnfTy (Γ.map .cdecl) A)

/-- A claim `Γ ⊢ e ≡ e' : A`, checked: the checker compares `e` with `e'` at a type that converts
to `A`. -/
def checkClaim (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : Nat) (c : Block.Claim) : Bool :=
  check ext pg E eqL [] c.1 safety fuel (c.2.1.map .cdecl) c.2.2.1 c.2.2.2.1 c.2.2.2.2

/-- **A block checked by the checker**: the claims are defined, with the checker as the sort
oracle, and every claim is checked, in `E` and in `E` extended by the type formers `ET`. Claims
refused, or not computed before the fuel ends, fail the check. -/
def checkB (ext : Bool) (pg : ProjGuardPolicy) (E ET : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : Nat) (decl : InductDecl) : Bool :=
  match Block.blockClaims (sortOf ext pg E eqL safety fuel) (fieldOracle ext pg ET eqL safety fuel)
      decl (decide (safety = .unsafe)) with
  | .ok (cs, csT) =>
    cs.all (checkClaim ext pg E eqL safety fuel) && csT.all (checkClaim ext pg ET eqL safety fuel)
  | _ => false

section BlockSoundness

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
  {eqL : List Equation} {safety : DefinitionSafety} {fuel : Nat}

/-- **A checked claim holds** in the specification's judgment. -/
theorem checkClaim_sound (hL : ∀ df ∈ eqL, eqs df) {c : Block.Claim}
    (h : checkClaim ext pg E eqL safety fuel c = true) : (typedJ ext pg E eqs safety).At c := by
  obtain ⟨U, Γ, e, e', A⟩ := c
  exact check_sound (arithL := []) hL (fun _ h => nomatch h) h

theorem allAt_of_check (hL : ∀ df ∈ eqL, eqs df) {cs : List Block.Claim}
    (h : cs.all (checkClaim ext pg E eqL safety fuel) = true) :
    (typedJ ext pg E eqs safety).AllAt cs :=
  fun c hc => checkClaim_sound hL (List.all_eq_true.mp h c hc)

/-- **A block that passes the check is well formed** over the specification's judgment, in `E`
and in `E` extended by the type formers `ET`. -/
theorem checkB_wf (hL : ∀ df ∈ eqL, eqs df) {ET : Env} {decl : InductDecl}
    (h : checkB ext pg E ET eqL safety fuel decl = true) (inEnv : InductDecl → Prop) :
    Block.WF (typedJ ext pg E eqs safety) inEnv (typedJ ext pg ET eqs safety) decl (decide (safety = .unsafe)) := by
  unfold checkB at h
  split at h
  · next cs csT hb =>
    rw [Bool.and_eq_true] at h
    exact Block.blockClaims_wf hb (allAt_of_check hL h.1) (allAt_of_check hL h.2) inEnv
  · cases h

/-- A block that passes the check has no auxiliary type formers. -/
theorem checkB_ordinary {ET : Env} {decl : InductDecl}
    (h : checkB ext pg E ET eqL safety fuel decl = true) : decl.norig = decl.types.length := by
  unfold checkB at h
  split at h
  · next hb => exact Block.blockClaims_ordinary hb
  · cases h

theorem checkB_uniform {ET : Env} {decl : InductDecl}
    (h : checkB ext pg E ET eqL safety fuel decl = true) : Block.RawUniform decl := by
  unfold checkB at h
  split at h
  · next hb => exact Block.blockClaims_uniform hb
  · cases h

/-- **A block that passes the check is admitted** once its parameters are written in the type of its
first type former, its names are fresh and distinct, not the quotient's, and the policy allows its
safety. -/
theorem admit_of_checkB {policy : AxiomPolicy} {isUnsafe : Bool} {decl : InductDecl}
    (hL : ∀ df ∈ eqL, eqs df)
    (h : checkB ext pg E ((Block.typeInfos decl isUnsafe).foldl Env.extend E) eqL
      (if isUnsafe then .unsafe else .safe) fuel decl = true)
    (written : Block.parametersB decl = true)
    (hpol : isUnsafe = true → policy.allowUnsafe = true)
    (hnotq : ∀ ci ∈ Block.blockInfos decl isUnsafe, isQuotFamily ci.name = false)
    (hfresh : ∀ ci ∈ Block.blockInfos decl isUnsafe, E.lookup ci.name = none)
    (hnodup : ((Block.blockInfos decl isUnsafe).map ConstInfo.name).Nodup) :
    TypedDeclStep ext pg policy (E, eqs)
      ((Block.blockInfos decl isUnsafe).foldl Env.extend E,
        fun df => eqs df ∨ df ∈ Block.blockEqns decl isUnsafe) :=
  .addInductive isUnsafe decl hpol hnotq hfresh hnodup
    (by cases isUnsafe <;> exact checkB_wf hL h _)
    (.ordinary (checkB_ordinary h) written (checkB_uniform h))

end BlockSoundness

/-! ### A block's check with more fuel

The sort of a type answers with more fuel as it does with less, unless its search ends with the
fuel (`sortOf_le`), and so do a block's claims (`blockClaims_mono`): claims refused with fuel to
spare are refused at every larger fuel (`blockClaims_no_mono`), and the block fails the check at
every larger fuel (`checkB_eq_false_of_no`). A check whose claims are defined and whose claims'
searches all end with fuel to spare is the check at every larger fuel (`checkB_mono`); in
particular a block that passes the check passes it at every larger fuel (`checkB_true_mono`). -/

section BlockFuel

variable {ext : Bool} {pg : ProjGuardPolicy} {E ET : Env} {eqL : List Equation}
  {safety : DefinitionSafety} {decl : InductDecl}

theorem sortOf_le (fuel k : Nat) :
    Block.SortOracle.Le (sortOf ext pg E eqL safety fuel) (sortOf ext pg E eqL safety (fuel + k)) :=
  fun _ _ _ => Res.bind_le (run_le fuel k _) fun _ => toSort_le (run_le fuel k)

theorem fieldOracle_le (fuel k : Nat) :
    Block.FieldOracle.Le (fieldOracle ext pg E eqL safety fuel)
      (fieldOracle ext pg E eqL safety (fuel + k)) :=
  Block.FieldOracle.fromWhnf_le (sortOf_le fuel k) (fun _ _ _ => run_le fuel k _)
    (Nat.le_add_right _ _)

/-- **A block's claims answered with fuel to spare are answered alike at every larger fuel.** -/
theorem blockClaims_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (h : Block.blockClaims (sortOf ext pg E eqL safety fuel) (fieldOracle ext pg ET eqL safety fuel)
      decl (decide (safety = .unsafe)) ≠ .out) :
    Block.blockClaims (sortOf ext pg E eqL safety fuel') (fieldOracle ext pg ET eqL safety fuel')
        decl (decide (safety = .unsafe)) =
      Block.blockClaims (sortOf ext pg E eqL safety fuel) (fieldOracle ext pg ET eqL safety fuel)
        decl (decide (safety = .unsafe)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (Block.blockClaims_le (sortOf_le fuel k) (fieldOracle_le fuel k) decl).eq h

/-- **A block's claims refused with fuel to spare are refused at every larger fuel.** -/
theorem blockClaims_no_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (h : Block.blockClaims (sortOf ext pg E eqL safety fuel) (fieldOracle ext pg ET eqL safety fuel)
      decl (decide (safety = .unsafe)) = .no) :
    Block.blockClaims (sortOf ext pg E eqL safety fuel') (fieldOracle ext pg ET eqL safety fuel')
      decl (decide (safety = .unsafe)) = .no :=
  (blockClaims_mono hle (by rw [h]; intro h'; cases h')).trans h

/-- **A block whose claims are refused with fuel to spare fails the check at every larger
fuel.** -/
theorem checkB_eq_false_of_no {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (h : Block.blockClaims (sortOf ext pg E eqL safety fuel) (fieldOracle ext pg ET eqL safety fuel)
      decl (decide (safety = .unsafe)) = .no) :
    checkB ext pg E ET eqL safety fuel' decl = false := by
  unfold checkB
  rw [blockClaims_no_mono hle h]

/-- The search of a claim's check. -/
abbrev claimRes (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : Nat) (c : Block.Claim) : Res Unit :=
  checkRes ext pg E eqL [] c.1 safety fuel (c.2.1.map .cdecl) c.2.2.1 c.2.2.2.1 c.2.2.2.2

theorem all_checkClaim_mono {E : Env} {fuel fuel' : Nat} (hle : fuel ≤ fuel') :
    ∀ {cs : List Block.Claim}, (∀ c ∈ cs, claimRes ext pg E eqL safety fuel c ≠ .out) →
      cs.all (checkClaim ext pg E eqL safety fuel') = cs.all (checkClaim ext pg E eqL safety fuel)
  | [], _ => rfl
  | c :: cs, h => by
    have hc : checkClaim ext pg E eqL safety fuel' c = checkClaim ext pg E eqL safety fuel c := by
      unfold checkClaim check
      rw [checkRes_mono hle (h c (List.mem_cons_self ..))]
    rw [List.all_cons, List.all_cons, hc,
      all_checkClaim_mono hle fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

/-- **A block check whose claims are defined, and whose claims' searches end with fuel to spare,
is the check at every larger fuel.** -/
theorem checkB_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel') {cs csT : List Block.Claim}
    (h : Block.blockClaims (sortOf ext pg E eqL safety fuel) (fieldOracle ext pg ET eqL safety fuel)
      decl (decide (safety = .unsafe)) = .ok (cs, csT))
    (hcs : ∀ c ∈ cs, claimRes ext pg E eqL safety fuel c ≠ .out)
    (hcsT : ∀ c ∈ csT, claimRes ext pg ET eqL safety fuel c ≠ .out) :
    checkB ext pg E ET eqL safety fuel' decl = checkB ext pg E ET eqL safety fuel decl := by
  unfold checkB
  rw [blockClaims_mono hle (by rw [h]; intro h'; cases h'), h]
  dsimp only
  rw [all_checkClaim_mono hle hcs, all_checkClaim_mono hle hcsT]

/-- **A block that passes the check passes it at every larger fuel.** -/
theorem checkB_true_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (h : checkB ext pg E ET eqL safety fuel decl = true) :
    checkB ext pg E ET eqL safety fuel' decl = true := by
  have hok : ∀ {E : Env} {cs : List Block.Claim},
      cs.all (checkClaim ext pg E eqL safety fuel) = true →
        ∀ c ∈ cs, claimRes ext pg E eqL safety fuel c ≠ .out := fun hall c hc hout => by
    have := List.all_eq_true.mp hall c hc
    simp only [checkClaim, check, claimRes] at this hout
    rw [hout] at this
    cases this
  unfold checkB at h
  split at h
  · next cs csT hb =>
    rw [Bool.and_eq_true] at h
    rw [checkB_mono hle hb (hok h.1) (hok h.2)]
    unfold checkB
    rw [hb]
    dsimp only
    rw [Bool.and_eq_true]
    exact h
  · cases h

end BlockFuel

/-! ## 7. Equations by head

A rewriting step and a major premise's pattern read only the equations whose left side, under its
abstractions, has the head constant of the term: `eqMatch` matches it (`pmatch` compares constants
by name), and `majorPat` compares it. So the equations with that head, in their order (`eqsFor`),
give the answers of all of them, and a term without a head constant takes no rewriting step and
has no pattern: a host may hold the equations by their head. -/

section EqsFor

/-- The head constant of a term's application spine. -/
def headConst : Expr → Option Name
  | .app f _ => headConst f
  | .const c _ => some c
  | _ => none

/-- The equations of `eqL` whose left side, under its abstractions, has the head constant `c`, in
their order. -/
def eqsFor (c : Name) (eqL : List Equation) : List Equation :=
  eqL.filter fun df =>
    match headConst (stripLams df.lhs).2 with
    | some c' => nameEqB c' c
    | none => false

theorem Res.findSome_filter {α β : Type} {f : α → Res β} {p : α → Bool}
    (h : ∀ a, p a = false → f a = .no) :
    ∀ l : List α, Res.findSome f l = Res.findSome f (l.filter p)
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Res.findSome, h a hp, Res.orElse]
      exact Res.findSome_filter h l
    · simp only [↓reduceIte, Res.findSome]
      rw [Res.findSome_filter h l]

theorem findSome?_eq_filter {α β : Type} {f : α → Option β} {p : α → Bool}
    (h : ∀ a, p a = false → f a = none) : ∀ l : List α, l.findSome? f = (l.filter p).findSome? f
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.findSome?_cons, h a hp]
      exact findSome?_eq_filter h l
    · simp only [↓reduceIte, List.findSome?_cons]
      rw [findSome?_eq_filter h l]

theorem headConst_spine : ∀ (e : Expr) (acc : List Expr), headConst (spine e acc).1 = headConst e
  | .app f a, acc => headConst_spine f (a :: acc)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lam _ _, _ | .forallE _ _, _ | .letE _ _ _, _
  | .lit _, _ | .proj _ _ _, _ => rfl

theorem headConst_of_headIsConst : ∀ {e : Expr}, headIsConst e = true → ∃ c, headConst e = some c
  | .app f _, h => headConst_of_headIsConst (e := f) h
  | .const c _, _ => ⟨c, rfl⟩
  | .bvar _, h | .sort _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h | .lit _, h
  | .proj _ _ _, h => nomatch h

theorem pmatch_headConst :
    ∀ {k : Nat} {p t : Expr} {st r : List (Option Expr) × List (Option VLevel)},
    pmatch k p t st = some r → headIsConst p = true → headConst p = headConst t := by
  intro k p
  induction p generalizing k with
  | app f a ihf _ =>
    intro t st r h hc
    cases t <;> simp only [pmatch, reduceCtorEq] at h
    next g b =>
      obtain ⟨r', hf, -⟩ := Option.bind_eq_some_iff.mp h
      exact ihf (t := g) hf hc
  | const c ps =>
    intro t st r h _
    cases t <;> simp only [pmatch, reduceCtorEq] at h
    next d ls =>
      split at h
      · next hcd => rw [nameEqB_iff.mp hcd]; rfl
      · cases h
  | _ => intro t st r _ hc; cases hc

theorem eqMatch_headConst {df : Equation} {e : Expr} {r : List VLevel × List Expr}
    (h : eqMatch df e = some r) :
    ∃ c, headConst (stripLams df.lhs).2 = some c ∧ headConst e = some c := by
  unfold eqMatch at h
  split at h
  next n body hb =>
    split at h
    · next hc =>
      split at h
      · next σ σl hp =>
        obtain ⟨c, hcb⟩ := headConst_of_headIsConst hc
        exact ⟨c, by rw [hb]; exact hcb, (pmatch_headConst hp hc) ▸ hcb⟩
      · cases h
    · cases h

theorem eqMatch_eq_none {df : Equation} {e : Expr}
    (h : ∀ c, headConst e = some c → headConst (stripLams df.lhs).2 ≠ some c) :
    eqMatch df e = none := by
  cases hm : eqMatch df e with
  | none => rfl
  | some r =>
    obtain ⟨c, h1, h2⟩ := eqMatch_headConst hm
    exact absurd h1 (h c h2)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {U : Nat} {safety : DefinitionSafety}
  {rec : Task → Res Expr} {Γ : List LocalDecl}

theorem eqStepAt_of_eqMatch_none {e : Expr} {df : Equation} (h : eqMatch df e = none) :
    eqStepAt ext pg E U safety rec Γ e df = .no := by
  unfold eqStepAt; rw [h]

/-- **A rewriting step reads the equations of the term's head constant.** -/
theorem eqStep_eqsFor {e : Expr} {c : Name} (he : headConst e = some c) (eqL : List Equation) :
    eqStep ext pg E eqL U safety rec Γ e = eqStep ext pg E (eqsFor c eqL) U safety rec Γ e := by
  unfold eqStep eqsFor
  refine Res.findSome_filter (fun df hp => ?_) eqL
  apply eqStepAt_of_eqMatch_none
  apply eqMatch_eq_none
  intro c' hc' hdf
  rw [he] at hc'
  cases hc'
  simp only [hdf] at hp
  exact absurd (nameEqB_iff.mpr rfl) (by rw [hp]; decide)

/-- A term without a head constant takes no rewriting step. -/
theorem eqStep_of_headConst_none {e : Expr} (he : headConst e = none) (eqL : List Equation) :
    eqStep ext pg E eqL U safety rec Γ e = .no := by
  unfold eqStep
  induction eqL with
  | nil => rfl
  | cons df ds ih =>
    have hno : eqStepAt ext pg E U safety rec Γ e df = .no := by
      apply eqStepAt_of_eqMatch_none
      apply eqMatch_eq_none
      intro c hc
      rw [he] at hc
      cases hc
    simp only [Res.findSome, hno, Res.orElse, ih]

/-- **A major premise's pattern is set by the equations of the term's head constant.** -/
theorem majorPat_eqsFor {e : Expr} {c : Name} (he : headConst e = some c) (eqL : List Equation) :
    majorPat eqL e = majorPat (eqsFor c eqL) e := by
  unfold majorPat
  split
  · next c₀ ls args hs =>
    have hc : c₀ = c := by
      have h := headConst_spine e []
      rw [hs, he] at h
      exact Option.some.inj h
    subst hc
    unfold eqsFor
    refine findSome?_eq_filter (fun df hp => ?_) eqL
    split
    · next c' ls' pargs hb =>
      have hcb := headConst_spine (stripLams df.lhs).2 []
      rw [hb] at hcb
      simp only [headConst] at hcb
      rw [← hcb] at hp
      simp only at hp
      have hne : nameEqB c₀ c' = false := by
        cases hq : nameEqB c₀ c'
        · rfl
        · rw [nameEqB_iff.mp hq, nameEqB_iff.mpr rfl] at hp; cases hp
      simp [hne]
    · rfl
  · rfl

/-- A term without a head constant has no pattern. -/
theorem majorPat_of_headConst_none {e : Expr} (he : headConst e = none) (eqL : List Equation) :
    majorPat eqL e = none := by
  unfold majorPat
  split
  · next c₀ ls args hs =>
    have h := headConst_spine e []
    rw [hs, he] at h
    cases h
  · rfl

end EqsFor

end Check

end Mettapedia.Languages.Lean.Spec
