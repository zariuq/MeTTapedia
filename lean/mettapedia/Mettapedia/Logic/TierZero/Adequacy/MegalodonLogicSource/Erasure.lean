module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Substitution
public import Mettapedia.Languages.Megalodon.SourceScopeInvariant

/-!
# Simply typed terms and terms with a type

Every simply typed term that uses the constructors of the page is written in the kernel by `erase`: a constant is
applied to its types, and each binder carries its type. The kernel infers its type (`infer_erase`), and its reading is
the term again (`reads_erase`). In the other direction every term to which the kernel gives a type has a reading, at
all types for its type variables and all type arguments that its type allows (`exists_reading`).

`Erased σ t s` holds when `t` is written as `erase` writes `s`, with types that the types `σ` for the type variables
make those of `s`. It is kept when a type is put for a type variable (`Erased.typeInstantiate`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL
open BetaEtaConfluence (varIdx)
open SourceScopeInvariant (Scoped Protected)

variable {d : Nat} {environment : Environment}

/-! ## The kernel's term for a simply typed term -/

/-- A term applied to types. -/
def typeApps (f : Tm) (τs : List Tp) : Tm := τs.foldl .typeApp f

/-- The term of the kernel for a simply typed term. The constructors of HOL that the page does not use have none; a
term that is not well formed stands for them. -/
def erase : {Γ : Ctx (Fin d ⊕ Nat)} → {a : Simple d} → STerm environment Γ a → Tm
  | _, _, .var v => .db (varIdx v)
  | _, _, .const c => typeApps c.head.term (c.types.map reify)
  | _, _, .app s r => .app (erase s) (erase r)
  | _, _, .lam (σ := a) s => .lam (reify a) (erase s)
  | _, _, .imp r s => .imp (erase r) (erase s)
  | _, _, .all (σ := a) s => .all (reify a) (erase s)
  | _, _, .top | _, _, .bot | _, _, .and _ _ | _, _, .or _ _ | _, _, .not _ | _, _, .eq _ _ | _, _, .ex _ =>
      .typeAll (.db 0)

/-- The terms that use only the constructors of the page. -/
def Pure : {Γ : Ctx (Fin d ⊕ Nat)} → {a : Simple d} → STerm environment Γ a → Prop
  | _, _, .var _ | _, _, .const _ => True
  | _, _, .app s r | _, _, .imp s r => Pure s ∧ Pure r
  | _, _, .lam s | _, _, .all s => Pure s
  | _, _, .top | _, _, .bot | _, _, .and _ _ | _, _, .or _ _ | _, _, .not _ | _, _, .eq _ _ | _, _, .ex _ => False

/-- `t` is written as `erase` writes `s`, with types that are those of `s` when the types `σ` are put for the type
variables. -/
inductive Erased (environment : Environment) : {Γ : Ctx (Fin d ⊕ Nat)} → List (Simple d) → Tm → {a : Simple d} →
    STerm environment Γ a → Prop
  | var {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {a : Simple d} (v : Var Γ a) :
      Erased environment σ (.db (varIdx v)) (.var v)
  | const {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {a : Simple d} (c : Constant environment a) {τs : List Tp} :
      List.Forall₂ (TypeAt σ []) τs c.types →
        Erased environment σ (typeApps c.head.term τs) (.const c : STerm environment Γ a)
  | app {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {f u : Tm} {a b : Simple d} {s : STerm environment Γ (a ⇒ b)}
      {r : STerm environment Γ a} :
      Erased environment σ f s → Erased environment σ u r → Erased environment σ (.app f u) (.app s r)
  | lam {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {τ : Tp} {t : Tm} {a b : Simple d}
      {s : STerm environment (a :: Γ) b} :
      TypeAt σ [] τ a → Erased environment σ t s → Erased environment σ (.lam τ t) (.lam s)
  | imp {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {p q : Tm} {r s : STerm environment Γ .prop} :
      Erased environment σ p r → Erased environment σ q s → Erased environment σ (.imp p q) (.imp r s)
  | all {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {τ : Tp} {p : Tm} {a : Simple d}
      {s : STerm environment (a :: Γ) .prop} :
      TypeAt σ [] τ a → Erased environment σ p s → Erased environment σ (.all τ p) (.all s)

theorem Reads.typeApps {σ : List (Simple d)} {S : Stack d} {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d}
    {s : STerm environment Γ a} {τs : List Tp} {ts : List (Simple d)} (types : List.Forall₂ (TypeAt σ []) τs ts) :
    ∀ {f : Tm}, Reads environment σ (ts.map some ++ S) f s → Reads environment σ S (typeApps f τs) s := by
  induction types with
  | nil => exact fun h => h
  | cons one _ ih => exact fun h => ih (.typeApp one h)

theorem reads_head {σ : List (Simple d)} {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (c : Constant environment a) :
    Reads environment σ (c.types.map some) c.head.term (.const c : STerm environment Γ a) := by
  cases h : c.head with
  | named n => exact .named c h
  | prim i => exact .prim c h

namespace Erased

variable {Γ : Ctx (Fin d ⊕ Nat)} {σ σ' : List (Simple d)} {t : Tm} {a : Simple d} {s : STerm environment Γ a}

theorem reads (h : Erased environment σ t s) : Reads environment σ [] t s := by
  induction h with
  | var v => exact .var v
  | const c types => exact .typeApps types (by simpa using reads_head c)
  | app _ _ ihf ihu => exact .app ihf ihu
  | lam ht _ ih => exact .lam (S := []) ht ih
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all ht _ ih => exact .all ht ih

theorem extend (h : Erased environment σ t s) (more : List (Simple d)) : Erased environment (σ ++ more) t s := by
  induction h with
  | var v => exact .var v
  | const c types => exact .const c (types.imp fun _ _ one => one.extend more)
  | app _ _ ihf ihu => exact .app ihf ihu
  | lam ht _ ih => exact .lam (ht.extend more) ih
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all ht _ ih => exact .all (ht.extend more) ih

theorem of_pure : {Γ : Ctx (Fin d ⊕ Nat)} → {a : Simple d} → (s : STerm environment Γ a) → Pure s →
    Erased environment (generic d) (erase s) s
  | _, _, .var v, _ => .var v
  | _, _, .const c, _ => .const c (List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun a _ => reify_at a))
  | _, _, .app s r, h => .app (of_pure s h.1) (of_pure r h.2)
  | _, _, .lam s, h => .lam (reify_at _) (of_pure s h)
  | _, _, .imp r s, h => .imp (of_pure r h.1) (of_pure s h.2)
  | _, _, .all s, h => .all (reify_at _) (of_pure s h)

theorem eq_erase (h : Erased environment (generic d) t s) : t = erase s := by
  generalize same : generic d = σ at h
  induction h with
  | var v => rfl
  | const c types =>
      subst same
      refine congrArg (MegalodonLogicSource.typeApps c.head.term) ?_
      generalize c.types = ts at types
      induction types with
      | nil => rfl
      | cons one _ ih => rw [List.map_cons, one.eq_reify rfl, ih]
  | app _ _ ihf ihu => rw [erase, ihf same, ihu same]
  | lam ht _ ih => subst same; rw [erase, ht.eq_reify rfl, ih rfl]
  | imp _ _ ihp ihq => rw [erase, ihp same, ihq same]
  | all ht _ ih => subst same; rw [erase, ht.eq_reify rfl, ih rfl]

private theorem typeInstantiateAt_typeApps (n : Nat) (r : Tp) (τs : List Tp) : ∀ f : Tm,
    Tm.typeInstantiateAt n r (MegalodonLogicSource.typeApps f τs) =
      MegalodonLogicSource.typeApps (Tm.typeInstantiateAt n r f) (τs.map (Tp.instantiateAt n r)) := by
  induction τs with
  | nil => exact fun _ => rfl
  | cons τ τs ih => exact fun f => ih (.typeApp f τ)

theorem typeInstantiate (h : Erased environment σ' t s) {n : Nat} {r : Tp} (puts : Puts n r σ' σ) :
    Erased environment σ (Tm.typeInstantiateAt n r t) s := by
  induction h with
  | var v => exact .var v
  | const c types =>
      rw [typeInstantiateAt_typeApps, show Tm.typeInstantiateAt n r c.head.term = c.head.term by cases c.head <;> rfl]
      exact .const c (List.forall₂_map_left_iff.mpr (types.imp fun _ _ one => one.instantiate puts))
  | app _ _ ihf ihu => exact .app (ihf puts) (ihu puts)
  | lam ht _ ih => exact .lam (ht.instantiate puts) (ih puts)
  | imp _ _ ihp ihq => exact .imp (ihp puts) (ihq puts)
  | all ht _ ih => exact .all (ht.instantiate puts) (ih puts)

end Erased

/-- **The reading of the kernel's term for `s` is `s`.** -/
theorem reads_erase {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} {s : STerm environment Γ a} (pure : Pure s) :
    Reads environment (generic d) [] (erase s) s := (Erased.of_pure s pure).reads

theorem Reads.pure {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {t : Tm} {a : Simple d}
    {s : STerm environment Γ a} (h : Reads environment σ S t s) : Pure s := by
  induction h with
  | var | named | prim => trivial
  | app _ _ one two | imp _ _ one two => exact ⟨one, two⟩
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih | typeLam _ ih => exact ih

theorem erase_injective {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} {s r : STerm environment Γ a} (hs : Pure s) (hr : Pure r)
    (h : erase s = erase r) : s = r := (reads_erase hs).unique_at (h ▸ reads_erase hr)

private theorem shift_typeApps (c k : Nat) (τs : List Tp) : ∀ f : Tm,
    Tm.shift c k (typeApps f τs) = typeApps (Tm.shift c k f) τs := by
  induction τs with
  | nil => exact fun _ => rfl
  | cons τ _ ih => exact fun f => ih (.typeApp f τ)

/-- The kernel's term after a renaming that moves the variables as a shift does is the shifted one. -/
theorem erase_rename {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (s : STerm environment Δ a) :
    ∀ {Δ' : Ctx (Fin d ⊕ Nat)} {ρ : Rename (Fin d ⊕ Nat) Δ Δ'} {c k : Nat}, Shifts c k ρ → Pure s →
      erase (HOL.rename ρ s) = Tm.shift c k (erase s) := by
  induction s with
  | var v =>
      intro _ ρ c k shifts _
      simp only [HOL.rename, erase, shifts _ v, Tm.shift]
      split <;> rfl
  | const constant =>
      intro _ _ c k _ _
      have head : Tm.shift c k constant.head.term = constant.head.term := by cases constant.head <;> rfl
      exact ((shift_typeApps c k _ _).trans (congrArg (typeApps · _) head)).symm
  | app _ _ one two | imp _ _ one two =>
      intro _ _ _ _ shifts pure
      simp only [HOL.rename, erase, Tm.shift, one shifts pure.1, two shifts pure.2]
  | lam _ ih | all _ ih =>
      intro _ _ _ _ shifts pure
      simp only [HOL.rename, erase, Tm.shift, ih (shifts.lift _) pure]
  | top | bot | and | or | not | eq | ex => intro _ _ _ _ _ pure; exact pure.elim

/-! ## The type of the kernel's term -/

theorem get_varIdx : {Γ : Ctx (Fin d ⊕ Nat)} → {a : Simple d} → (v : Var Γ a) →
    (Γ.map reify)[varIdx v]? = some (reify a)
  | _, _, .vz => rfl
  | _, _, .vs v => by simpa [varIdx] using get_varIdx v

private theorem infer_typeApps {Θ : List Tp} {a : Simple d} (ts : List (Simple d)) : ∀ {f : Tm} {τ : Tp},
    inferTerm environment d Θ f = some τ → TypeAt (generic d) (ts.map some) τ a →
      inferTerm environment d Θ (typeApps f (ts.map reify)) = some (reify a) := by
  induction ts with
  | nil => exact fun typed one => typed.trans (congrArg some (one.eq_reify rfl))
  | cons b ts ih =>
      intro f τ typed one
      cases τ with
      | all y =>
          obtain ⟨_, _, e, one⟩ := one.all_inv
          cases e
          refine ih (f := .typeApp f (reify b)) (τ := Tp.instantiate (reify b) y) ?_
            (one.instantiate (puts_head (reify_at b)))
          simp [inferTerm, reify_plain, typed]
      | arr x y =>
          obtain ⟨_, _, _, e, -⟩ := one.arr_inv
          exact (push_ne_some e.symm).elim
      | var => exact absurd one.var_inv.1 (by simp)
      | prop => exact absurd one.prop_inv.1 (by simp)
      | base => exact absurd one.base_inv.1 (by simp)

/-- **The kernel infers the type of a simply typed term.** -/
theorem infer_erase : {Γ : Ctx (Fin d ⊕ Nat)} → {a : Simple d} → (s : STerm environment Γ a) → Pure s →
    inferTerm environment d (Γ.map reify) (erase s) = some (reify a)
  | _, _, .var v, _ => get_varIdx v
  | _, _, .const c, _ => by
      refine infer_typeApps c.types (τ := c.type) ?_ (c.typed.extend (generic d))
      have declared := c.declared
      cases h : c.head <;> rw [h] at declared <;> exact declared
  | _, _, .app s r, h => by simp [erase, inferTerm, infer_erase s h.1, infer_erase r h.2, reify]
  | _, _, .lam s, h => by
      have inner := infer_erase s h
      simp only [List.map_cons] at inner
      simp [erase, inferTerm, inner, reify_plain, reify]
  | _, _, .imp r s, h => by simp [erase, inferTerm, infer_erase r h.1, infer_erase s h.2, reify]
  | _, _, .all s, h => by
      have inner := infer_erase s h
      simp only [List.map_cons] at inner
      simp [erase, inferTerm, inner, reify_plain, reify]

theorem protected_erase : {Γ : Ctx (Fin d ⊕ Nat)} → {a : Simple d} → (s : STerm environment Γ a) → Pure s →
    Protected (erase s)
  | _, _, .var _, _ => trivial
  | _, _, .const c, _ => by
      have closed : ∀ (τs : List Tp) (f : Tm), Scoped 0 f ∧ Protected f →
          Scoped 0 (typeApps f τs) ∧ Protected (typeApps f τs) := by
        intro τs
        induction τs with
        | nil => exact fun _ h => h
        | cons _ _ ih => exact fun f h => ih (.typeApp f _) ⟨h.1, h⟩
      exact (closed _ _ (by cases c.head <;> exact ⟨trivial, trivial⟩)).2
  | _, _, .app s r, h => ⟨protected_erase s h.1, protected_erase r h.2⟩
  | _, _, .lam s, h => protected_erase s h
  | _, _, .imp r s, h => ⟨protected_erase r h.1, protected_erase s h.2⟩
  | _, _, .all s, h => protected_erase s h

/-! ## Every term with a type has a reading -/

/-- The kernel's types `Θ` for the variables of terms are those of the context `Γ`, at the types `σ`. -/
def Fits (σ : List (Simple d)) (Θ : List Tp) (Γ : Ctx (Fin d ⊕ Nat)) : Prop := List.Forall₂ (TypeAt σ []) Θ Γ

theorem Fits.shift {σ : List (Simple d)} {Θ : List Tp} {Γ : Ctx (Fin d ⊕ Nat)} (h : Fits σ Θ Γ) (a : Simple d) :
    Fits (a :: σ) (Θ.map (Tp.shift 0 1)) Γ :=
  List.forall₂_map_left_iff.mpr (h.imp fun _ _ one => one.shift (inserts_head σ a))

theorem Fits.get {σ : List (Simple d)} {Θ : List Tp} {Γ : Ctx (Fin d ⊕ Nat)} (h : Fits σ Θ Γ) :
    ∀ {i : Nat} {τ : Tp}, Θ[i]? = some τ → ∃ (a : Simple d) (v : Var Γ a), varIdx v = i ∧ TypeAt σ [] τ a := by
  induction h with
  | nil => intro i τ found; simp at found
  | cons one _ ih =>
      intro i τ found
      cases i with
      | zero =>
          obtain rfl : _ = τ := by simpa using found
          exact ⟨_, .vz, rfl, one⟩
      | succ i =>
          obtain ⟨a, v, same, one⟩ := ih (by simpa using found)
          exact ⟨a, .vs v, congrArg (· + 1) same, one⟩

/-- The type arguments that a closed type allows are simple types, and with them it is a type of the empty scope. -/
theorem TypeAt.of_poly {τ : Tp} {σ more : List (Simple d)} {S : Stack d} {a : Simple d}
    (poly : τ.polyWellFormed σ.length = true) (one : TypeAt (σ ++ more) S τ a) :
    ∃ ts : List (Simple d), S = ts.map some ∧ TypeAt σ (ts.map some) τ a := by
  have plainly : τ.plainWellFormed σ.length = true →
      ∃ ts : List (Simple d), S = ts.map some ∧ TypeAt σ (ts.map some) τ a := by
    intro plain
    obtain ⟨b, before⟩ := TypeAt.exists_of_plain plain
    obtain rfl := (before.extend more).no_arguments rfl one
    obtain rfl := (before.extend more).unique one
    exact ⟨[], rfl, before⟩
  induction τ generalizing σ S with
  | all y ih =>
      obtain ⟨b, S', rfl, two⟩ := one.all_inv
      have inner : y.plainWellFormed (b :: σ).length = true →
          ∃ ts : List (Simple d), S' = ts.map some ∧ TypeAt (b :: σ) (ts.map some) y a := by
        intro plain
        obtain ⟨c, before⟩ := TypeAt.exists_of_plain plain
        obtain rfl := (before.extend more).no_arguments rfl two
        obtain rfl := (before.extend more).unique two
        exact ⟨[], rfl, before⟩
      obtain ⟨ts, rfl, before⟩ := ih (σ := b :: σ) (by simpa [Tp.polyWellFormed] using poly) two inner
      exact ⟨b :: ts, rfl, .all before⟩
  | var | prop | base | arr => exact plainly poly

/-- The types that an environment declares are closed. -/
def ClosedTypes (environment : Environment) : Prop :=
  ∀ (h : Head) (τ : Tp), h.type? environment = some τ → τ.polyWellFormed 0 = true

private theorem constant_reading (closed : ClosedTypes environment) {h : Head} {τ : Tp}
    (declared : h.type? environment = some τ) {σ : List (Simple d)} {S : Stack d} {a : Simple d}
    (one : TypeAt σ S τ a) (Γ : Ctx (Fin d ⊕ Nat)) :
    ∃ s : STerm environment Γ a, Reads environment σ S h.term s := by
  obtain ⟨ts, rfl, typed⟩ := TypeAt.of_poly (σ := []) (more := σ) (closed h τ declared) one
  exact ⟨.const ⟨h, τ, declared, ts, typed⟩, reads_head ⟨h, τ, declared, ts, typed⟩⟩

/-- **A term to which the kernel gives a type has a reading**, at all types for the type variables and at all type
arguments for which its type has one. -/
theorem exists_reading (closed : ClosedTypes environment) {t : Tm} : ∀ {n : Nat} {Θ : List Tp} {τ : Tp}
    {σ : List (Simple d)} {Γ : Ctx (Fin d ⊕ Nat)}, inferTerm environment n Θ t = some τ → σ.length = n → Fits σ Θ Γ →
      Scheme n τ ∧ ∀ {S : Stack d} {a : Simple d}, TypeAt σ S τ a →
        ∃ s : STerm environment Γ a, Reads environment σ S t s := by
  induction t with
  | db i =>
      intro n Θ τ σ Γ typed size fits
      obtain ⟨b, v, rfl, one⟩ := fits.get typed
      refine ⟨.of_plain (size ▸ one.plain rfl), fun {S a} two => ?_⟩
      obtain rfl := one.no_arguments rfl two
      obtain rfl := one.unique two
      exact ⟨.var v, .var v⟩
  | named h =>
      intro n Θ τ σ Γ typed _ _
      exact ⟨.of_poly (closed (.named h) τ typed) (Nat.zero_le n), fun one =>
        constant_reading closed (h := .named h) typed one Γ⟩
  | prim i =>
      intro n Θ τ σ Γ typed _ _
      exact ⟨.of_poly (closed (.prim i) τ typed) (Nat.zero_le n), fun one =>
        constant_reading closed (h := .prim i) typed one Γ⟩
  | app f u ihf ihu =>
      intro n Θ τ σ Γ typed size fits
      obtain ⟨c, first, second⟩ : ∃ c, inferTerm environment n Θ f = some (.arr c τ) ∧
          inferTerm environment n Θ u = some c := by
        simp only [inferTerm] at typed
        obtain ⟨type, first, typed⟩ := Option.bind_eq_some_iff.mp typed
        cases type with
        | arr c b =>
            obtain ⟨actual, second, typed⟩ := Option.bind_eq_some_iff.mp typed
            split at typed
            · rename_i same
              cases typed
              exact ⟨c, first, same ▸ second⟩
            · cases typed
        | _ => cases typed
      obtain ⟨schemeF, readF⟩ := ihf first size fits
      obtain ⟨-, readU⟩ := ihu second size fits
      refine ⟨schemeF.2, fun {S a} one => ?_⟩
      obtain ⟨b, domain⟩ := TypeAt.exists_of_plain (size ▸ schemeF.1 : c.plainWellFormed σ.length = true)
      obtain ⟨s, hs⟩ := readF (.arr domain one)
      obtain ⟨r, hr⟩ := readU domain
      exact ⟨.app s r, .app hs hr⟩
  | lam c b ih =>
      intro n Θ τ σ Γ typed size fits
      simp [inferTerm, Option.bind_eq_some_iff] at typed
      obtain ⟨plain, type, inner, rfl⟩ := typed
      obtain ⟨e, domain⟩ := TypeAt.exists_of_plain (size ▸ plain : c.plainWellFormed σ.length = true)
      refine ⟨⟨plain, (ih inner size (.cons domain fits)).1⟩, fun {S a} one => ?_⟩
      obtain ⟨S', a', b', rfl, rfl, hx, hy⟩ := one.arr_inv
      obtain ⟨s, hs⟩ := (ih inner size (.cons hx fits)).2 hy
      exact ⟨.lam s, .lam hx hs⟩
  | imp p q ihp ihq =>
      intro n Θ τ σ Γ typed size fits
      simp [inferTerm, Option.bind_eq_some_iff] at typed
      obtain ⟨first, second, rfl⟩ := typed
      refine ⟨trivial, fun {S a} one => ?_⟩
      obtain ⟨rfl, rfl⟩ := one.prop_inv
      obtain ⟨r, hr⟩ := (ihp first size fits).2 .prop
      obtain ⟨s, hs⟩ := (ihq second size fits).2 .prop
      exact ⟨.imp r s, .imp hr hs⟩
  | all c p ih =>
      intro n Θ τ σ Γ typed size fits
      simp [inferTerm, Option.bind_eq_some_iff] at typed
      obtain ⟨plain, inner, rfl⟩ := typed
      obtain ⟨e, domain⟩ := TypeAt.exists_of_plain (size ▸ plain : c.plainWellFormed σ.length = true)
      refine ⟨trivial, fun {S a} one => ?_⟩
      obtain ⟨rfl, rfl⟩ := one.prop_inv
      obtain ⟨s, hs⟩ := (ih inner size (.cons domain fits)).2 .prop
      exact ⟨.all s, .all domain hs⟩
  | typeApp f c ih =>
      intro n Θ τ σ Γ typed size fits
      obtain ⟨plain, b, inner, rfl⟩ : c.plainWellFormed n = true ∧ ∃ b, inferTerm environment n Θ f = some (.all b) ∧
          Tp.instantiate c b = τ := by
        simp only [inferTerm] at typed
        split at typed
        · cases typed
        · rename_i plain
          obtain ⟨type, inner, typed⟩ := Option.bind_eq_some_iff.mp typed
          cases type with
          | all b => cases typed; exact ⟨by simpa using plain, b, inner, rfl⟩
          | _ => cases typed
      obtain ⟨scheme, read⟩ := ih inner size fits
      refine ⟨Scheme.instantiate (k := 0) scheme (by simpa using plain) (Nat.zero_le n), fun {S a} one => ?_⟩
      obtain ⟨e, argument⟩ := TypeAt.exists_of_plain (size ▸ plain : c.plainWellFormed σ.length = true)
      obtain ⟨s, hs⟩ :=
        read (.all (one.of_instantiate (puts_head argument) (by rw [List.length_cons, size]; exact scheme)))
      exact ⟨s, .typeApp argument hs⟩
  | typeLam b ih =>
      intro n Θ τ σ Γ typed size fits
      simp [inferTerm, Option.bind_eq_some_iff] at typed
      obtain ⟨type, inner, rfl⟩ := typed
      refine ⟨(ih inner (σ := .prop :: σ) (by simp [size]) (fits.shift _)).1, fun {S a} one => ?_⟩
      obtain ⟨e, S', rfl, two⟩ := one.all_inv
      obtain ⟨s, hs⟩ := (ih inner (σ := e :: σ) (by simp [size]) (fits.shift e)).2 two
      exact ⟨s, .typeLam hs⟩
  | typeAll => intro _ _ _ _ _ typed; cases typed

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
