module

public import TCalcSpec.PatternCheck
public import Mettapedia.OSLF.Syntax.ContextualFamilyObservations

/-!
# The reference specification's terms are second-order abstract syntax

The transform calculus's reference specification (`TCalcSpec`) writes its terms as raw de Bruijn
trees (`TCalcSpec.Term`): applications of symbols, a binder `lam` with indices, literals,
generative names, and unknowns. An unknown applied to arguments is written `(@apply $F a₁ … aₙ)`,
and its value is read with its `n` binders written out (`lam^n b`, an η-long value). Below `d`
binders a plain unknown stands for its value lifted by `d`, and an applied unknown takes its
arguments into the body of its value. That reading is `TCalcSpec.HigherOrder.hoSW`, writing out by
structure; the specification's own writing out agrees with it on the terms its check reads
(`TCalcSpec.Theory.hoWrite_sw`).

These are the terms of one binding signature, `tcalcSignature`, whose unknowns are the
metavariables of a declaration family (`ContextualFamily.signature`):
* the signature has one sort, an operator for each symbol and number of arguments, the binder
  `lam` binding one variable, and the literals and names;
* **erasure** (`erase`) forgets scopes and sorts: a variable becomes the index of its position
  (`varIndex`);
* a metavariable with no parameter becomes its unknown;
* a metavariable with parameters, applied to `b₀ … bₙ₋₁`, becomes `(@apply $F bₙ₋₁ … b₀)`. The
  specification counts a value's binders from the outside, and a context counts its variables
  from the inside.

The symbols exclude `@apply` and `@text`, the specification's notation for the arguments of an
unknown and for copied text, so no operator is read as an application of an unknown.

**Erasure commutes with renaming, substitution and instantiation** (`erase_rename`, `erase_bind`,
`erase_instantiate`). The third says that the specification's writing out by structure is the
calculus's capture-avoiding instantiation of metavariables (`ContextualFamily.instantiate`),
binders included:
* a plain unknown below binders is lifted;
* an applied unknown substitutes its arguments for the parameters of its value;
* nothing is captured.

The only hypothesis is that the solution gives each unknown the η-long erasure of its assignment
(`Represents`). Erasure is one to one on the terms of one context (`erase_injective`), so two
terms of a context are equal exactly when their raw forms are.

Hence **an assignment solves an equation of the calculus exactly when the specification's
written-out sides are one raw term** (`solves_iff`), and likewise for a store (`models_iff`).

The controls show that the η-long hypothesis is needed. An η-short value is the same function, but
writing out by structure leaves it as a stuck application (`Controls.etaShort_not_instance`).

The file imports `TCalcSpec`; it is built in the `TCalcIntegration` library (`-Ktcalc`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open TCalcSpec.HigherOrder

/-- The raw terms of the reference specification. -/
abbrev Raw := TCalcSpec.Term

/-! ## The signature -/

/-- A symbol: any string other than the two markers `@apply` and `@text`. -/
abbrev Symbol : Type := {f : String // f ≠ "@apply" ∧ f ≠ "@text"}

/-- The operators of the reference specification's terms. -/
inductive Head where
  | app (f : Symbol) (n : Nat)
  | lam
  | code (i : Int)
  | str (s : String)
  | name (i : Nat)
  | fresh (i : Nat)

/-- The arguments of each operator: `n` arguments binding nothing, one argument binding one
variable, or none. -/
def Head.arity : Head → List (List Unit × Unit)
  | .app _ n => List.replicate n ([], ())
  | .lam => [([()], ())]
  | .code _ | .str _ | .name _ | .fresh _ => []

/-- **The binding signature of the reference specification's terms.** It has one sort. -/
abbrev tcalcSignature : Signature where
  Srt := Unit
  Op _ := Head
  arity h := Head.arity h

/-- The index of a variable: its position in the context, counted from the innermost binder. -/
def varIndex {Srt : Type} : {Γ : List Srt} → {s : Srt} → Var Γ s → Nat
  | _, _, .zero => 0
  | _, _, .succ v => varIndex v + 1

theorem varIndex_lt {Srt : Type} : ∀ {Γ : List Srt} {s : Srt} (v : Var Γ s), varIndex v < Γ.length
  | _, _, .zero => Nat.succ_pos _
  | _, _, .succ v => Nat.succ_lt_succ (varIndex_lt v)

theorem varIndex_injective {Srt : Type} :
    ∀ {Γ : List Srt} {s : Srt} {v w : Var Γ s}, varIndex v = varIndex w → v = w
  | _, _, .zero, .zero, _ => rfl
  | _, _, .succ v, .succ w, same => by
      rw [varIndex_injective (Nat.succ.inj same)]
  | _, _, .zero, .succ w, same => by simp [varIndex] at same
  | _, _, .succ v, .zero, same => by simp [varIndex] at same

/-! ## Erasure -/

/-- An unknown applied to erased arguments: the unknown itself when there are none, and otherwise
`(@apply $F …)` with the arguments in the specification's order, the outermost binder's first. -/
def metaApp (k : TCalcSpec.VarKey) : List Raw → Raw
  | [] => hoTermOfKey k
  | a :: as => .app "@apply" (hoTermOfKey k :: (a :: as).reverse)

section Erase

variable {V : Type} {decl : V → MetaArity tcalcSignature} (key : V → TCalcSpec.VarKey)

mutual
/-- **Erasure**: a term of the signature extended by a declaration family, as a raw term of the
reference specification. Scopes and sorts are forgotten; variables become indices; metavariables
become unknowns through `key`. -/
def erase : {Γ : Ctx tcalcSignature} → {s : Unit} →
    Term (signature tcalcSignature decl) Γ s → Raw
  | _, _, .var v => .bvar (varIndex v)
  | _, _, .op (.inl (.app f _)) args => .app f.1 (eraseArgs args)
  | _, _, .op (.inl .lam) (.cons body .nil) => .lam (erase body)
  | _, _, .op (.inl (.code i)) _ => .code i
  | _, _, .op (.inl (.str s)) _ => .str s
  | _, _, .op (.inl (.name i)) _ => .name i
  | _, _, .op (.inl (.fresh i)) _ => .fresh i
  | _, _, .op (.inr (.mk v)) args => metaApp (key v) (eraseArgs args)

/-- The erasures of the arguments of an operator, in order. -/
def eraseArgs : {as : List (List Unit × Unit)} → {Γ : Ctx tcalcSignature} →
    Args (signature tcalcSignature decl) as Γ → List Raw
  | _, _, .nil => []
  | _, _, .cons head tail => erase head :: eraseArgs tail
end

theorem eraseArgs_length : ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
    (args : Args (signature tcalcSignature decl) as Γ), (eraseArgs key args).length = as.length
  | _, _, .nil => rfl
  | _, _, .cons _ tail => by simp only [eraseArgs, List.length_cons, eraseArgs_length tail]

/-- The erasure of the substitution a metavariable's arguments give is the erased argument at the
variable's index. -/
theorem erase_argsToSub : ∀ {bs : List Unit} {Γ : Ctx tcalcSignature}
    (args : Args (signature tcalcSignature decl) (bs.map fun b => ([], b)) Γ) (s : Unit) (v : Var bs s),
    erase key (argsToSub args s v) = (eraseArgs key args).getD (varIndex v) (.bvar 0)
  | [], _, .nil, _, v => nomatch v
  | _ :: _, _, .cons _ _, _, .zero => rfl
  | _ :: _, _, .cons _ tail, s, .succ w => by
      simp only [argsToSub, eraseArgs, varIndex, List.getD_cons_succ]
      exact erase_argsToSub tail s w

end Erase

/-! ## Erasure commutes with renaming -/

theorem hoRen_metaApp (F : Nat → Nat) (k : TCalcSpec.VarKey) :
    ∀ ts : List Raw, hoRen F (metaApp k ts) = metaApp k (hoRenList F ts)
  | [] => hoRen_termOfKey F k
  | a :: as => by
      simp only [metaApp, hoRen, hoRenList, hoRen_termOfKey, hoRenList_eq_map, List.map_reverse,
        List.map_cons]

theorem hoSubst_metaApp (G : Nat → Raw) (k : TCalcSpec.VarKey) :
    ∀ ts : List Raw, hoSubst G (metaApp k ts) = metaApp k (hoSubstList G ts)
  | [] => hoSubst_termOfKey G k
  | a :: as => by
      simp only [metaApp, hoSubst, hoSubstList, hoSubst_termOfKey, hoSubstList_eq_map,
        List.map_reverse, List.map_cons]

section Renaming

variable {V : Type} {decl : V → MetaArity tcalcSignature} (key : V → TCalcSpec.VarKey)

/-- A renaming lifted below one binder agrees with the map of indices lifted below it. -/
theorem lift_agrees {Γ Δ : Ctx tcalcSignature} {ρ : (s : Unit) → Var Γ s → Var Δ s}
    {F : Nat → Nat} (agrees : ∀ (s : Unit) (v : Var Γ s), F (varIndex v) = varIndex (ρ s v)) :
    ∀ (s : Unit) (v : Var (() :: Γ) s), hoUp F (varIndex v) = varIndex (liftRen ρ [()] s v)
  | _, .zero => rfl
  | s, .succ w => by
      simp only [varIndex, hoUp, liftRen]
      rw [agrees s w]

/-- An arity list whose arguments bind nothing. -/
def BinderFree (as : List (List Unit × Unit)) : Prop := ∀ p ∈ as, p.1 = []

theorem binderFree_replicate (n : Nat) : BinderFree (List.replicate n (([] : List Unit), ())) := by
  intro p member
  rw [(List.mem_replicate.mp member).2]

theorem binderFree_params (params : List Unit) :
    BinderFree (params.map fun b => (([] : List Unit), b)) := by
  intro p member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  rfl

theorem binderFree_tail {p : List Unit × Unit} {as : List (List Unit × Unit)}
    (free : BinderFree (p :: as)) : BinderFree as :=
  fun q member => free q (List.mem_cons_of_mem _ member)

mutual
/-- **Erasure commutes with renaming**: renaming the variables of a term renames the indices of its
erasure, by any map of indices that agrees with the renaming on the context. -/
theorem erase_rename {Γ Δ : Ctx tcalcSignature} (ρ : (s : Unit) → Var Γ s → Var Δ s)
    (F : Nat → Nat) (agrees : ∀ (s : Unit) (v : Var Γ s), F (varIndex v) = varIndex (ρ s v)) :
    ∀ {s : Unit} (t : Term (signature tcalcSignature decl) Γ s),
      erase key (rename ρ t) = hoRen F (erase key t)
  | _, .var v => by
      simp only [rename, erase, hoRen]
      rw [agrees]
  | _, .op (.inl (.app f n)) args => by
      simp only [rename, erase, hoRen]
      rw [eraseArgs_renameArgs ρ F agrees args (binderFree_replicate n)]
  | _, .op (.inl .lam) (.cons body .nil) => by
      have inner := erase_rename (liftRen ρ [()]) (hoUp F) (lift_agrees agrees) body
      show TCalcSpec.Term.lam (erase key (rename (liftRen ρ [()]) body)) =
        TCalcSpec.Term.lam (hoRen (hoUp F) (erase key body))
      rw [inner]
  | _, .op (.inl (.code _)) _ | _, .op (.inl (.str _)) _ | _, .op (.inl (.name _)) _
  | _, .op (.inl (.fresh _)) _ => by simp only [rename, erase, hoRen]
  | _, .op (.inr (.mk v)) args => by
      simp only [rename, erase]
      rw [eraseArgs_renameArgs ρ F agrees args (binderFree_params _), hoRen_metaApp]

theorem eraseArgs_renameArgs {Γ Δ : Ctx tcalcSignature} (ρ : (s : Unit) → Var Γ s → Var Δ s)
    (F : Nat → Nat) (agrees : ∀ (s : Unit) (v : Var Γ s), F (varIndex v) = varIndex (ρ s v)) :
    ∀ {as : List (List Unit × Unit)} (args : Args (signature tcalcSignature decl) as Γ),
      BinderFree as → eraseArgs key (renameArgs ρ args) = hoRenList F (eraseArgs key args)
  | _, .nil, _ => rfl
  | _, .cons (bs := []) head tail, free => by
      have first := erase_rename ρ F agrees head
      have rest := eraseArgs_renameArgs ρ F agrees tail (binderFree_tail free)
      show erase key (rename ρ head) :: eraseArgs key (renameArgs ρ tail) =
        hoRen F (erase key head) :: hoRenList F (eraseArgs key tail)
      rw [first, rest]
  | _, .cons (bs := _ :: _) _ _, free => absurd (free _ (List.mem_cons_self ..)) (List.cons_ne_nil _ _)
end

end Renaming

/-! ## Erasure commutes with substitution -/

section Substitution

variable {V : Type} {decl : V → MetaArity tcalcSignature} (key : V → TCalcSpec.VarKey)

/-- A substitution lifted below one binder agrees with the raw substitution lifted below it. -/
theorem liftSub_agrees {Γ Δ : Ctx tcalcSignature}
    {θ : Sub (signature tcalcSignature decl) Γ Δ} {G : Nat → Raw}
    (agrees : ∀ (s : Unit) (v : Var Γ s), G (varIndex v) = erase key (θ s v)) :
    ∀ (s : Unit) (v : Var (() :: Γ) s), hoUpS G (varIndex v) = erase key (liftSub θ [()] s v)
  | _, .zero => rfl
  | s, .succ w => by
      show hoRen Nat.succ (G (varIndex w)) =
        erase key (rename (fun (s : Unit) (v : Var Δ s) => (Var.succ v : Var (() :: Δ) s)) (θ s w))
      rw [agrees s w, erase_rename key _ Nat.succ (fun _ _ => rfl)]

mutual
/-- **Erasure commutes with substitution**: substituting for the variables of a term substitutes
for the indices of its erasure, by any raw substitution that agrees with it on the context. -/
theorem erase_bind {Γ Δ : Ctx tcalcSignature} (θ : Sub (signature tcalcSignature decl) Γ Δ)
    (G : Nat → Raw) (agrees : ∀ (s : Unit) (v : Var Γ s), G (varIndex v) = erase key (θ s v)) :
    ∀ {s : Unit} (t : Term (signature tcalcSignature decl) Γ s),
      erase key (bind θ t) = hoSubst G (erase key t)
  | s, .var v => by
      show erase key (θ s v) = G (varIndex v)
      rw [agrees]
  | _, .op (.inl (.app f n)) args => by
      have inner := eraseArgs_bindArgs θ G agrees args (binderFree_replicate n)
      show TCalcSpec.Term.app f.1 (eraseArgs key (bindArgs θ args)) =
        TCalcSpec.Term.app f.1 (hoSubstList G (eraseArgs key args))
      rw [inner]
  | _, .op (.inl .lam) (.cons body .nil) => by
      have inner := erase_bind (liftSub θ [()]) (hoUpS G) (liftSub_agrees key agrees) body
      show TCalcSpec.Term.lam (erase key (Mettapedia.OSLF.Binding.bind (liftSub θ [()]) body)) =
        TCalcSpec.Term.lam (hoSubst (hoUpS G) (erase key body))
      rw [inner]
  | _, .op (.inl (.code _)) _ | _, .op (.inl (.str _)) _ | _, .op (.inl (.name _)) _
  | _, .op (.inl (.fresh _)) _ => rfl
  | _, .op (.inr (.mk v)) args => by
      have inner := eraseArgs_bindArgs θ G agrees args (binderFree_params _)
      show metaApp (key v) (eraseArgs key (bindArgs θ args)) =
        hoSubst G (metaApp (key v) (eraseArgs key args))
      rw [inner, hoSubst_metaApp]

theorem eraseArgs_bindArgs {Γ Δ : Ctx tcalcSignature} (θ : Sub (signature tcalcSignature decl) Γ Δ)
    (G : Nat → Raw) (agrees : ∀ (s : Unit) (v : Var Γ s), G (varIndex v) = erase key (θ s v)) :
    ∀ {as : List (List Unit × Unit)} (args : Args (signature tcalcSignature decl) as Γ),
      BinderFree as → eraseArgs key (bindArgs θ args) = hoSubstList G (eraseArgs key args)
  | _, .nil, _ => rfl
  | _, .cons (bs := []) head tail, free => by
      have first := erase_bind θ G agrees head
      have rest := eraseArgs_bindArgs θ G agrees tail (binderFree_tail free)
      show erase key (Mettapedia.OSLF.Binding.bind θ head) :: eraseArgs key (bindArgs θ tail) =
        hoSubst G (erase key head) :: hoSubstList G (eraseArgs key tail)
      rw [first, rest]
  | _, .cons (bs := _ :: _) _ _, free => absurd (free _ (List.mem_cons_self ..)) (List.cons_ne_nil _ _)
end

/-- The erasure of a term with no free variable is unchanged by every raw substitution. -/
theorem hoSubst_erase_closed (G : Nat → Raw) {s : Unit}
    (t : Term (signature tcalcSignature decl) [] s) :
    hoSubst G (erase key t) = erase key t := by
  have through := erase_bind key (Γ := []) (Δ := []) (fun _ v => nomatch v) G
    (fun _ v => nomatch v) t
  have identity := erase_bind key (Γ := []) (Δ := []) (fun _ v => nomatch v) (fun i => .bvar i)
    (fun _ v => nomatch v) t
  rw [← through, identity, hoSubst_bvar, hoRen_id]

end Substitution

/-! ## Erasure commutes with instantiation -/

section Instantiation

variable {V W : Type} {source : V → MetaArity tcalcSignature} {target : W → MetaArity tcalcSignature}
  (keySource : V → TCalcSpec.VarKey) (keyTarget : W → TCalcSpec.VarKey)

/-- **A solution of the specification represents a contextual assignment** when it gives each
unknown the η-long erasure of its assignment: one binder written out per parameter. -/
def Represents (σ : Assignment source target) (τ : HOSolution) : Prop :=
  ∀ v : V, τ (keySource v) = some (hoLams (source v).1.length (erase keyTarget (σ v)))

theorem keyOf_termOfKey (k : TCalcSpec.VarKey) : hoKeyOf (hoTermOfKey k) = some k := by
  cases k <;> rfl

theorem hoSW_termOfKey (τ : HOSolution) (d : Nat) (k : TCalcSpec.VarKey) :
    hoSW τ d (hoTermOfKey k) = hoSWKey τ d k := by
  cases k <;> rfl

/-- Reversing a list reads its `j`-th entry from the other end. -/
theorem getD_reverse {α : Type} (l : List α) (j : Nat) (default : α) (inside : j < l.length) :
    l.reverse.getD (l.length - 1 - j) default = l.getD j default := by
  have lt : l.length - 1 - j < l.reverse.length := by rw [List.length_reverse]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt,
    List.getElem?_eq_getElem inside, Option.getD_some, Option.getD_some, List.getElem_reverse]
  congr 1
  omega

/-- Writing out an application of a symbol writes out its arguments. -/
theorem hoSW_symbol (τ : HOSolution) (d : Nat) (f : Symbol) (args : List Raw) :
    hoSW τ d (.app f.1 args) = .app f.1 (hoSWList τ d args) := by
  show hoSWAppFrom τ d f.1 args (hoSWList τ d args) = _
  unfold hoSWAppFrom
  rw [ite_eq_right f.2.1]

/-- Writing out an unknown applied to at least one argument applies it to the written arguments. -/
theorem hoSW_applied (τ : HOSolution) (d : Nat) (k : TCalcSpec.VarKey) (r : Raw) (rest : List Raw) :
    hoSW τ d (.app "@apply" (hoTermOfKey k :: r :: rest)) =
      hoSWApply τ d k (hoSWList τ d (r :: rest)) := by
  cases k <;> rfl

/-- An unknown whose value has one binder written out per argument takes the arguments into the
value's body. -/
theorem hoSWApply_lams (τ : HOSolution) (d : Nat) (k : TCalcSpec.VarKey) (n : Nat) (body : Raw)
    (args : List Raw) (value : τ k = some (hoLams n body)) (count : args.length = n) :
    hoSWApply τ d k args = hoSubst (hoBetaMap d args) body := by
  simp only [hoSWApply, value, count, hoPeel_hoLams]

variable {keySource keyTarget}

mutual
/-- **Erasure commutes with instantiation.** Instantiating the metavariables of a term by an
assignment and then erasing is writing the erasure out by structure (`hoSW`), under any solution of
the specification that represents the assignment. Below `d` binders a metavariable without
parameters is its value lifted by `d`. One with parameters takes its arguments into the body of its
value, which is capture-avoiding instantiation. -/
theorem erase_instantiate (σ : Assignment source target) (τ : HOSolution)
    (represents : Represents keySource keyTarget σ τ) :
    ∀ {Γ : Ctx tcalcSignature} {s : Unit} (t : Term (signature tcalcSignature source) Γ s),
      erase keyTarget (instantiate σ t) = hoSW τ Γ.length (erase keySource t)
  | _, _, .var _ => rfl
  | Γ, _, .op (.inl (.app f n)) args => by
      have inner := eraseArgs_instantiateArgs σ τ represents args (binderFree_replicate n)
      show TCalcSpec.Term.app f.1 (eraseArgs keyTarget (instantiateArgs σ args)) =
        hoSW τ Γ.length (TCalcSpec.Term.app f.1 (eraseArgs keySource args))
      rw [inner, hoSW_symbol]
  | Γ, _, .op (.inl .lam) (.cons body .nil) => by
      have inner := erase_instantiate σ τ represents body
      show TCalcSpec.Term.lam (erase keyTarget (instantiate σ body)) =
        TCalcSpec.Term.lam (hoSW τ (Γ.length + 1) (erase keySource body))
      rw [inner]
      rfl
  | _, _, .op (.inl (.code _)) _ | _, _, .op (.inl (.str _)) _ | _, _, .op (.inl (.name _)) _
  | _, _, .op (.inl (.fresh _)) _ => rfl
  | Γ, _, .op (.inr (.mk v)) args => by
      have written := eraseArgs_instantiateArgs σ τ represents args (binderFree_params _)
      have counted : (eraseArgs keySource args).length = (source v).1.length := by
        rw [eraseArgs_length, List.length_map]
      show erase keyTarget (Mettapedia.OSLF.Binding.bind (argsToSub (instantiateArgs σ args)) (σ v)) =
        hoSW τ Γ.length (metaApp (keySource v) (eraseArgs keySource args))
      cases arguments : eraseArgs keySource args with
      | nil =>
          -- no parameter: the value, lifted below the binders
          have none : (source v).1 = [] := by
            rw [arguments] at counted
            exact List.eq_nil_of_length_eq_zero counted.symm
          have zero : (source v).1.length = 0 := by rw [none]; rfl
          have value := represents v
          rw [zero] at value
          rw [erase_bind keyTarget _ (fun i => .bvar (i + Γ.length)) (fun _ w => by
                rw [none] at w; exact nomatch w),
            hoSubst_bvar]
          show _ = hoSW τ Γ.length (hoTermOfKey (keySource v))
          rw [hoSW_termOfKey]
          unfold hoSWKey
          rw [value]
          show _ = hoLift Γ.length (erase keyTarget (σ v))
          rw [hoLift_eq_ren]
      | cons a rest =>
          -- parameters: the arguments are taken into the body of the value
          have reversed : (a :: rest).reverse ≠ [] := by simp
          obtain ⟨r, rr, split⟩ := List.exists_cons_of_ne_nil reversed
          rw [arguments] at written counted
          have lengths : (hoSWList τ Γ.length (r :: rr)).length = (source v).1.length := by
            rw [hoSWList_eq_map, List.length_map, ← split, List.length_reverse, counted]
          have swapped : hoSWList τ Γ.length (r :: rr) =
              (eraseArgs keyTarget (instantiateArgs σ args)).reverse := by
            rw [← split, written, hoSWList_eq_map, hoSWList_eq_map, List.map_reverse]
          have applied : metaApp (keySource v) (a :: rest) =
              TCalcSpec.Term.app "@apply" (hoTermOfKey (keySource v) :: r :: rr) := by
            show TCalcSpec.Term.app "@apply" (hoTermOfKey (keySource v) :: (a :: rest).reverse) = _
            rw [split]
          rw [applied, hoSW_applied, hoSWApply_lams τ Γ.length (keySource v) _ _ _ (represents v)
            lengths]
          apply erase_bind
          intro s w
          have inside : varIndex w < (eraseArgs keyTarget (instantiateArgs σ args)).length := by
            rw [eraseArgs_length, List.length_map]
            exact varIndex_lt w
          rw [erase_argsToSub keyTarget (instantiateArgs σ args) s w, swapped]
          unfold hoBetaMap
          rw [ite_eq_left (by rw [List.length_reverse]; exact inside), List.length_reverse]
          exact getD_reverse _ _ _ inside

theorem eraseArgs_instantiateArgs (σ : Assignment source target) (τ : HOSolution)
    (represents : Represents keySource keyTarget σ τ) :
    ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
      (args : Args (signature tcalcSignature source) as Γ), BinderFree as →
      eraseArgs keyTarget (instantiateArgs σ args) = hoSWList τ Γ.length (eraseArgs keySource args)
  | _, _, .nil, _ => rfl
  | _, Γ, .cons (bs := []) head tail, free => by
      have first := erase_instantiate σ τ represents (Γ := Γ) head
      have rest := eraseArgs_instantiateArgs σ τ represents tail (binderFree_tail free)
      show erase keyTarget (instantiate σ head) :: eraseArgs keyTarget (instantiateArgs σ tail) =
        hoSW τ Γ.length (erase keySource head) :: hoSWList τ Γ.length (eraseArgs keySource tail)
      rw [first, rest]
  | _, _, .cons (bs := _ :: _) _ _, free =>
      absurd (free _ (List.mem_cons_self ..)) (List.cons_ne_nil _ _)
end

end Instantiation

/-! ## Erasure is one to one on the terms of a context -/

section Injective

variable {V : Type} {decl : V → MetaArity tcalcSignature} (key : V → TCalcSpec.VarKey)

theorem hoTermOfKey_injective : Function.Injective hoTermOfKey := by
  intro a b same
  cases a <;> cases b <;> simp_all [hoTermOfKey]

theorem hoTermOfKey_ne_bvar (k : TCalcSpec.VarKey) (i : Nat) : hoTermOfKey k ≠ .bvar i := by
  cases k <;> simp [hoTermOfKey]

theorem hoTermOfKey_ne_app (k : TCalcSpec.VarKey) (f : String) (args : List Raw) :
    hoTermOfKey k ≠ .app f args := by
  cases k <;> simp [hoTermOfKey]

/-- Two unknowns applied to argument lists are one raw term only when they are the same unknown
applied to the same arguments. -/
theorem metaApp_injective {k k' : TCalcSpec.VarKey} {args args' : List Raw}
    (same : metaApp k args = metaApp k' args') : k = k' ∧ args = args' := by
  cases args with
  | nil =>
      cases args' with
      | nil => exact ⟨hoTermOfKey_injective same, rfl⟩
      | cons _ _ => exact absurd same (hoTermOfKey_ne_app _ _ _)
  | cons a rest =>
      cases args' with
      | nil => exact absurd same.symm (hoTermOfKey_ne_app _ _ _)
      | cons b rest' =>
          simp only [metaApp, TCalcSpec.Term.app.injEq, List.cons.injEq, true_and] at same
          exact ⟨hoTermOfKey_injective same.1, List.reverse_inj.mp same.2⟩

/-- An operator applied to erased arguments, as erasure writes it. -/
def opRaw : {s : Unit} → (signature tcalcSignature decl).Op s → List Raw → Raw
  | _, .inl (.app f _), args => .app f.1 args
  | _, .inl .lam, args => .lam (args.headD (.bvar 0))
  | _, .inl (.code i), _ => .code i
  | _, .inl (.str x), _ => .str x
  | _, .inl (.name i), _ => .name i
  | _, .inl (.fresh i), _ => .fresh i
  | _, .inr (.mk v), args => metaApp (key v) args

theorem erase_op {Γ : Ctx tcalcSignature} : ∀ {s : Unit} (o : (signature tcalcSignature decl).Op s)
    (args : Args (signature tcalcSignature decl) ((signature tcalcSignature decl).arity o) Γ),
    erase key (.op o args) = opRaw key o (eraseArgs key args)
  | _, .inl (.app _ _), _ => rfl
  | _, .inl .lam, .cons _ .nil => rfl
  | _, .inl (.code _), _ => rfl
  | _, .inl (.str _), _ => rfl
  | _, .inl (.name _), _ => rfl
  | _, .inl (.fresh _), _ => rfl
  | _, .inr (.mk _), _ => rfl

theorem opRaw_ne_bvar : ∀ {s : Unit} (o : (signature tcalcSignature decl).Op s) (args : List Raw)
    (i : Nat), opRaw key o args ≠ .bvar i
  | _, .inl (.app _ _), _, _ | _, .inl .lam, _, _ | _, .inl (.code _), _, _
  | _, .inl (.str _), _, _ | _, .inl (.name _), _, _ | _, .inl (.fresh _), _, _ => by
      simp [opRaw]
  | _, .inr (.mk _), [], i => hoTermOfKey_ne_bvar _ i
  | _, .inr (.mk _), _ :: _, _ => by simp [opRaw, metaApp]

/-- **The operator and the erased arguments are read back from the raw term**, given that the
argument lists have the operator's length and that, where both operators are metavariables, the
keys tell them apart. -/
theorem opRaw_injective_of :
    ∀ {s : Unit} (o o' : (signature tcalcSignature decl).Op s) (args args' : List Raw),
      args.length = ((signature tcalcSignature decl).arity o).length →
      args'.length = ((signature tcalcSignature decl).arity o').length →
      (∀ m m' : Operator decl s, o = .inr m → o' = .inr m' → key m.key = key m'.key → m = m') →
      opRaw key o args = opRaw key o' args' → o = o' ∧ args = args'
  | _, .inl (.app f n), .inl (.app f' n'), args, args', counted, counted', _, same => by
      simp only [opRaw, TCalcSpec.Term.app.injEq] at same
      obtain ⟨symbols, rfl⟩ := same
      have lengths : n = n' := by
        simp only [signature, tcalcSignature, Head.arity, List.length_replicate] at counted counted'
        omega
      subst lengths
      exact ⟨by rw [Subtype.ext symbols], rfl⟩
  | _, .inl .lam, .inl .lam, args, args', counted, counted', _, same => by
      simp only [opRaw, TCalcSpec.Term.lam.injEq] at same
      refine ⟨rfl, ?_⟩
      match args, args', counted, counted' with
      | [a], [b], _, _ => simp only [List.headD_cons] at same; rw [same]
  | _, .inl (.code _), .inl (.code _), [], [], _, _, _, same
  | _, .inl (.str _), .inl (.str _), [], [], _, _, _, same
  | _, .inl (.name _), .inl (.name _), [], [], _, _, _, same
  | _, .inl (.fresh _), .inl (.fresh _), [], [], _, _, _, same => by
      simp only [opRaw, TCalcSpec.Term.code.injEq, TCalcSpec.Term.str.injEq,
        TCalcSpec.Term.name.injEq, TCalcSpec.Term.fresh.injEq] at same
      rw [same]
      exact ⟨rfl, rfl⟩
  | _, .inr (.mk v), .inr (.mk w), args, args', _, _, separates, same => by
      obtain ⟨keys, rfl⟩ := metaApp_injective same
      obtain rfl : v = w := congrArg Operator.key (separates (.mk v) (.mk w) rfl rfl keys)
      exact ⟨rfl, rfl⟩
  | _, .inl (.app f _), .inl .lam, _, _, _, _, _, same
  | _, .inl (.app f _), .inl (.code _), _, _, _, _, _, same
  | _, .inl (.app f _), .inl (.str _), _, _, _, _, _, same
  | _, .inl (.app f _), .inl (.name _), _, _, _, _, _, same
  | _, .inl (.app f _), .inl (.fresh _), _, _, _, _, _, same
  | _, .inl .lam, .inl (.app _ _), _, _, _, _, _, same
  | _, .inl .lam, .inl (.code _), _, _, _, _, _, same
  | _, .inl .lam, .inl (.str _), _, _, _, _, _, same
  | _, .inl .lam, .inl (.name _), _, _, _, _, _, same
  | _, .inl .lam, .inl (.fresh _), _, _, _, _, _, same
  | _, .inl (.code _), .inl (.app _ _), _, _, _, _, _, same
  | _, .inl (.code _), .inl .lam, _, _, _, _, _, same
  | _, .inl (.code _), .inl (.str _), _, _, _, _, _, same
  | _, .inl (.code _), .inl (.name _), _, _, _, _, _, same
  | _, .inl (.code _), .inl (.fresh _), _, _, _, _, _, same
  | _, .inl (.str _), .inl (.app _ _), _, _, _, _, _, same
  | _, .inl (.str _), .inl .lam, _, _, _, _, _, same
  | _, .inl (.str _), .inl (.code _), _, _, _, _, _, same
  | _, .inl (.str _), .inl (.name _), _, _, _, _, _, same
  | _, .inl (.str _), .inl (.fresh _), _, _, _, _, _, same
  | _, .inl (.name _), .inl (.app _ _), _, _, _, _, _, same
  | _, .inl (.name _), .inl .lam, _, _, _, _, _, same
  | _, .inl (.name _), .inl (.code _), _, _, _, _, _, same
  | _, .inl (.name _), .inl (.str _), _, _, _, _, _, same
  | _, .inl (.name _), .inl (.fresh _), _, _, _, _, _, same
  | _, .inl (.fresh _), .inl (.app _ _), _, _, _, _, _, same
  | _, .inl (.fresh _), .inl .lam, _, _, _, _, _, same
  | _, .inl (.fresh _), .inl (.code _), _, _, _, _, _, same
  | _, .inl (.fresh _), .inl (.str _), _, _, _, _, _, same
  | _, .inl (.fresh _), .inl (.name _), _, _, _, _, _, same => by simp [opRaw] at same
  | _, .inl (.app f _), .inr (.mk _), _, args', _, _, _, same => by
      cases args' with
      | nil => exact absurd same.symm (hoTermOfKey_ne_app _ _ _)
      | cons _ _ =>
          simp only [opRaw, metaApp, TCalcSpec.Term.app.injEq] at same
          exact absurd same.1 f.2.1
  | _, .inr (.mk _), .inl (.app f _), args, _, _, _, _, same => by
      cases args with
      | nil => exact absurd same (hoTermOfKey_ne_app _ _ _)
      | cons _ _ =>
          simp only [opRaw, metaApp, TCalcSpec.Term.app.injEq] at same
          exact absurd same.1.symm f.2.1
  | _, .inl .lam, .inr (.mk v), _, args', _, _, _, same
  | _, .inl (.code _), .inr (.mk v), _, args', _, _, _, same
  | _, .inl (.str _), .inr (.mk v), _, args', _, _, _, same
  | _, .inl (.name _), .inr (.mk v), _, args', _, _, _, same
  | _, .inl (.fresh _), .inr (.mk v), _, args', _, _, _, same => by
      cases args' with
      | nil => cases known : key v <;> simp [opRaw, metaApp, hoTermOfKey, known] at same
      | cons _ _ => simp [opRaw, metaApp] at same
  | _, .inr (.mk v), .inl .lam, args, _, _, _, _, same
  | _, .inr (.mk v), .inl (.code _), args, _, _, _, _, same
  | _, .inr (.mk v), .inl (.str _), args, _, _, _, _, same
  | _, .inr (.mk v), .inl (.name _), args, _, _, _, _, same
  | _, .inr (.mk v), .inl (.fresh _), args, _, _, _, _, same => by
      cases args with
      | nil => cases known : key v <;> simp [opRaw, metaApp, hoTermOfKey, known] at same
      | cons _ _ => simp [opRaw, metaApp] at same

/-- With keys that are one to one, the operator and the erased arguments are read back. -/
theorem opRaw_injective (injective : Function.Injective key) {s : Unit}
    (o o' : (signature tcalcSignature decl).Op s) (args args' : List Raw)
    (counted : args.length = ((signature tcalcSignature decl).arity o).length)
    (counted' : args'.length = ((signature tcalcSignature decl).arity o').length)
    (same : opRaw key o args = opRaw key o' args') : o = o' ∧ args = args' :=
  opRaw_injective_of key o o' args args' counted counted'
    (fun _ _ _ _ keys => Operator.key_injective (injective keys)) same

mutual
/-- **Erasure is one to one** on the terms of one context, when the unknowns of distinct
metavariables are distinct. -/
theorem erase_injective (injective : Function.Injective key) :
    ∀ {Γ : Ctx tcalcSignature} {s : Unit} (t u : Term (signature tcalcSignature decl) Γ s),
      erase key t = erase key u → t = u
  | _, _, .var v, .var w, same => by
      have indices : varIndex v = varIndex w := by
        simpa only [erase, TCalcSpec.Term.bvar.injEq] using same
      rw [varIndex_injective indices]
  | _, _, .var _, .op o args, same => by
      rw [erase_op] at same
      exact absurd same.symm (opRaw_ne_bvar key o _ _)
  | _, _, .op o args, .var _, same => by
      rw [erase_op] at same
      exact absurd same (opRaw_ne_bvar key o _ _)
  | _, _, .op o args, .op o' args', same => by
      rw [erase_op, erase_op] at same
      obtain ⟨rfl, erased⟩ := opRaw_injective key injective o o' _ _ (eraseArgs_length key args)
        (eraseArgs_length key args') same
      rw [eraseArgs_injective injective args args' erased]

theorem eraseArgs_injective (injective : Function.Injective key) :
    ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
      (args args' : Args (signature tcalcSignature decl) as Γ),
      eraseArgs key args = eraseArgs key args' → args = args'
  | _, _, .nil, .nil, _ => rfl
  | _, _, .cons head tail, .cons head' tail', same => by
      simp only [eraseArgs, List.cons.injEq] at same
      rw [erase_injective injective head head' same.1, eraseArgs_injective injective tail tail' same.2]
end

end Injective

/-! ## Solutions of equations

An equation of the calculus between two terms of one context is solved by an assignment when the
two instances are one observation (`ContextualFamily.instantiateObservation`; this is
`Interface.Frames.contextual`'s `Solves`). Through erasure that is exactly the specification's
reading: the two sides written out by structure are one raw term. -/

section Solutions

variable {V W : Type} {source : V → MetaArity tcalcSignature} {target : W → MetaArity tcalcSignature}
  {keySource : V → TCalcSpec.VarKey} {keyTarget : W → TCalcSpec.VarKey}

/-- **An assignment solves an equation exactly when the specification's written-out sides are one
raw term**, under any solution that represents it. -/
theorem solves_iff (injective : Function.Injective keyTarget) (σ : Assignment source target)
    (τ : HOSolution) (represents : Represents keySource keyTarget σ τ) {Γ : Ctx tcalcSignature}
    {s : Unit} (t u : Term (signature tcalcSignature source) Γ s) :
    instantiateObservation σ (observe t) = instantiateObservation σ (observe u) ↔
      hoSW τ Γ.length (erase keySource t) = hoSW τ Γ.length (erase keySource u) := by
  rw [instantiateObservation_observe, instantiateObservation_observe,
    ← erase_instantiate σ τ represents t, ← erase_instantiate σ τ represents u]
  constructor
  · intro same
    rw [observe_injective same]
  · intro same
    rw [erase_injective keyTarget injective _ _ same]

/-- **A store of equations of one context is solved exactly when every equation's written-out
sides agree.** -/
theorem models_iff (injective : Function.Injective keyTarget) (σ : Assignment source target)
    (τ : HOSolution) (represents : Represents keySource keyTarget σ τ) {Γ : Ctx tcalcSignature}
    {s : Unit} (store : List (Term (signature tcalcSignature source) Γ s ×
      Term (signature tcalcSignature source) Γ s)) :
    (∀ e ∈ store, instantiateObservation σ (observe e.1) = instantiateObservation σ (observe e.2)) ↔
      ∀ e ∈ store, hoSW τ Γ.length (erase keySource e.1) = hoSW τ Γ.length (erase keySource e.2) :=
  forall₂_congr fun e _ => solves_iff injective σ τ represents e.1 e.2

end Solutions

/-! ## Controls

One metavariable `F` with one parameter, applied to the literal `1`, and the assignment that sends
`F` to the literal `3`, which ignores its parameter.
* **Positive**: under the η-long solution `F ↦ (lam 3)` the written-out term is the erased instance
  `3` (`etaLong_agrees`), as `erase_instantiate` states.
* **Negative**: the η-short solution `F ↦ 3` is the same function, but writing out by structure
  leaves the stuck application `(@apply 3 1)` (`etaShort_stuck`). So `Represents` cannot drop its
  binders: "up to η" in the specification means η-long values. -/

namespace Controls

/-- One metavariable with one parameter. -/
abbrev oneParameter : Unit → MetaArity tcalcSignature := fun _ => ([()], ())

/-- No metavariables. -/
abbrev noMetas : Empty → MetaArity tcalcSignature := Empty.elim

/-- The literal `i` in any context. -/
abbrev literal {V : Type} {decl : V → MetaArity tcalcSignature} {Γ : Ctx tcalcSignature} (i : Int) :
    Term (signature tcalcSignature decl) Γ () :=
  .op (.inl (.code i)) .nil

/-- `F` applied to the literal `1`. -/
abbrev applied : Term (signature tcalcSignature oneParameter) [] () :=
  .op (.inr (.mk ())) (.cons (literal 1) .nil)

/-- `F ↦ 3`, ignoring the parameter. -/
abbrev constantly : Assignment oneParameter noMetas := fun _ => literal 3

/-- The unknown of `F`. -/
abbrev keyOfF : Unit → TCalcSpec.VarKey := fun _ => .vLocal 0

/-- The η-long solution: `F ↦ (lam 3)`. -/
abbrev etaLong : HOSolution := fun k => if k = .vLocal 0 then some (.lam (.code 3)) else none

/-- The η-short solution: `F ↦ 3`. -/
abbrev etaShort : HOSolution := fun k => if k = .vLocal 0 then some (.code 3) else none

theorem instance_is_three :
    erase (decl := noMetas) Empty.elim (instantiate constantly applied) = .code 3 := rfl

theorem etaLong_represents : Represents keyOfF Empty.elim constantly etaLong := by
  intro v
  rfl

theorem etaLong_agrees : hoSW etaLong 0 (erase keyOfF applied) = .code 3 :=
  (erase_instantiate constantly etaLong etaLong_represents applied).symm.trans instance_is_three

theorem etaShort_stuck : hoSW etaShort 0 (erase keyOfF applied) = .app "@apply" [.code 3, .code 1] :=
  rfl

theorem etaShort_not_instance :
    hoSW etaShort 0 (erase keyOfF applied) ≠ erase (decl := noMetas) Empty.elim (instantiate constantly applied) := by
  rw [etaShort_stuck, instance_is_three]
  simp

end Controls

#print axioms erase_rename
#print axioms erase_bind
#print axioms erase_instantiate
#print axioms hoSubst_erase_closed
#print axioms erase_injective
#print axioms solves_iff
#print axioms models_iff
#print axioms Controls.etaLong_agrees
#print axioms Controls.etaShort_not_instance

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
