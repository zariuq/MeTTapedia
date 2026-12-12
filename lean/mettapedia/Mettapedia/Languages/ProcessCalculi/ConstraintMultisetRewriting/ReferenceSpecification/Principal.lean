module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.WritingOut
public import Mettapedia.OSLF.Syntax.ContextualFamilySupport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Frames

/-!
# The specification's most-general check gives principal answers

The reference specification admits a firing that asks for a most general solution only where its
own check finds the solver's solution most general (`TCalcSpec.HigherOrder.hoGeneralOK`): every
solution of the equations with η-long values is then the solver's solution followed by another
raw solution (`hoGeneralOK_sound`). This file shows that the solver's solution is then the
contextual calculus's principal answer (`Interface.Frames.Principal` at
`Interface.Frames.contextual`) for the equations of closed terms that the check reads, when no
generative name carries a scope level.

The specification's residual is a raw solution; the calculus asks for a contextual assignment.
The residual is read back where the answer is a pattern.
* **An unknown stands for a term** (`Stands`) when, applied below any binders to any arguments, it
  is written out as the erasure of the term with the arguments for its parameters. Erasure
  commutes with instantiation by every assignment whose metavariables stand for their values
  (`erase_instantiate_of_stands`); an η-long value stands for its body (`stands_of_value`), and an
  unknown stands for a metavariable applied to its parameters (`stands_of_unknown`).
* **At a metavariable applied to distinct variables** (`PatternOccurs`), the written-out term
  determines what the residual's unknown stands for: the part of the later term at that place, with
  the variables taken back to the parameters (`stands_of_occurrence`). The place is found once,
  before any key map for the later frame is chosen (`occurrence_of_pattern`).
* **A term is determined by its erasures under all key maps** (`erase_jointly_injective`), so a
  later frame needs no keys of its own, and its metavariables may be uncountably many.

The result is `principal_of_generalOK`. Its hypotheses say what the solver's solution is in the
calculus:
* on the unknowns of the equations it stands for an answer in which every metavariable occurs
  somewhere applied to distinct variables;
* every other metavariable goes to a metavariable of its own, applied to all its parameters.

An answer such as `F := λx. G (c x)`, the pattern step's answer to `F x = G (c x)`, qualifies:
there `G` occurs applied to `c x`, but `G`'s own value applies it to its parameter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open TCalcSpec.HigherOrder

/-! ## Writing out an applied unknown -/

/-- An unknown applied to written arguments below `d` binders, as the specification writes it out:
its value lifted when there is no argument, and otherwise the arguments taken into its value. The
arguments are listed in the order of the parameters, the reverse of the specification's order. -/
def writeApplied (τ : HOSolution) (d : Nat) (k : TCalcSpec.VarKey) : List Raw → Raw
  | [] => hoSWKey τ d k
  | a :: as => hoSWApply τ d k (a :: as).reverse

theorem hoSW_metaApp (τ : HOSolution) (d : Nat) (k : TCalcSpec.VarKey) :
    ∀ as : List Raw, hoSW τ d (metaApp k as) = writeApplied τ d k (hoSWList τ d as)
  | [] => ReferenceSpecification.hoSW_termOfKey τ d k
  | a :: as => by
      obtain ⟨r, rr, split⟩ := List.exists_cons_of_ne_nil (show (a :: as).reverse ≠ [] by simp)
      have applied : metaApp k (a :: as) = .app "@apply" (hoTermOfKey k :: r :: rr) := by
        show TCalcSpec.Term.app "@apply" (hoTermOfKey k :: (a :: as).reverse) = _
        rw [split]
      rw [applied, hoSW_applied, ← split]
      simp only [writeApplied, hoSWList_eq_map, List.map_cons, List.map_reverse]

/-- The first `n` variables, in the order of the parameters. -/
def idSpine (n : Nat) : List Raw := (List.range n).map .bvar

theorem idSpine_length (n : Nat) : (idSpine n).length = n := by simp [idSpine]

theorem idSpine_getD {n j : Nat} (inside : j < n) : (idSpine n).getD j (.bvar 0) = .bvar j := by
  simp [idSpine, List.getD_eq_getElem?_getD, inside]

theorem idSpine_atoms (n : Nat) : ∀ a ∈ idSpine n, hoIsAtom a = true := by
  intro a member
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp member
  rfl

/-- Applying a value to the first `n` variables below `n` binders changes nothing. -/
theorem hoBetaMap_idSpine (n j : Nat) : hoBetaMap n (idSpine n).reverse j = .bvar j := by
  unfold hoBetaMap
  rw [List.length_reverse, idSpine_length]
  split
  · next inside =>
      have reversed := getD_reverse (idSpine n) j (.bvar 0) (by rw [idSpine_length]; exact inside)
      rw [idSpine_length] at reversed
      rw [reversed, idSpine_getD inside]
  · next outside =>
      congr 1
      omega

theorem hoSubst_bvar_self (b : Raw) : hoSubst (fun i => .bvar i) b = b :=
  (hoSubst_bvar (fun i => i) b).trans (hoRen_id b)

theorem hoLift_zero (v : Raw) : hoLift 0 v = v := by
  rw [hoLift_eq_ren]
  exact hoRen_id v

/-- A lifted term is an unknown only when it was that unknown. -/
theorem hoLift_eq_termOfKey {d : Nat} {v : Raw} {k : TCalcSpec.VarKey}
    (same : hoLift d v = hoTermOfKey k) : v = hoTermOfKey k := by
  rw [hoLift_eq_ren] at same
  cases v <;> cases k <;> simp_all [hoRen, hoTermOfKey]

/-- Lists of the same length whose entries are read off one by one are equal. -/
theorem map_range_getD (L : List Raw) (default : Raw) :
    (List.range L.length).map (fun i => L.getD i default) = L := by
  apply List.ext_getElem (by simp)
  intro i _ inside
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]

/-! ## The variables of a context -/

/-- The variables of a context, from the innermost binder out. -/
def varsOf : (Γ : Ctx tcalcSignature) → List (Var Γ ())
  | [] => []
  | _ :: Γ => .zero :: (varsOf Γ).map .succ

theorem varsOf_length : ∀ Γ : Ctx tcalcSignature, (varsOf Γ).length = Γ.length
  | [] => rfl
  | _ :: Γ => by simp [varsOf, varsOf_length Γ]

theorem varsOf_varIndex : ∀ {Γ : Ctx tcalcSignature} (x : Var Γ ()), (varsOf Γ)[varIndex x]? = some x
  | _ :: _, .zero => rfl
  | _ :: _, .succ x => by simp [varsOf, varIndex, varsOf_varIndex x]

theorem varIndex_varsOf : ∀ (Γ : Ctx tcalcSignature) (j : Nat) (inside : j < (varsOf Γ).length),
    varIndex ((varsOf Γ)[j]) = j
  | [], _, inside => by simp [varsOf] at inside
  | _ :: _, 0, _ => rfl
  | _ :: Γ, j + 1, inside => by
      have inner : j < (varsOf Γ).length := by
        simp only [varsOf, List.length_cons, List.length_map] at inside
        omega
      simp only [varsOf, List.getElem_cons_succ, List.getElem_map, varIndex]
      rw [varIndex_varsOf Γ j inner]

theorem varsOf_outside {Γ : Ctx tcalcSignature} {i : Nat} (outside : Γ.length ≤ i) :
    (varsOf Γ)[i]? = none := by
  rw [List.getElem?_eq_none]
  rw [varsOf_length]
  exact outside

/-! ## What an unknown stands for -/

section Stands

variable {T : Type} {target : T → MetaArity tcalcSignature} (key : T → TCalcSpec.VarKey)

/-- **An unknown stands for a term under a solution**: applied below any binders to the erasures of
any arguments, it is written out as the erasure of the term with the arguments for its parameters.
With no parameter, this says that its value, lifted below the binders, is the term's erasure. -/
def Stands (τ : HOSolution) (k : TCalcSpec.VarKey) {Δ : Ctx tcalcSignature} {s : Unit}
    (r : Term (signature tcalcSignature target) Δ s) : Prop :=
  ∀ {Γ : Ctx tcalcSignature}
    (args : Args (signature tcalcSignature target) (Δ.map fun b => ([], b)) Γ),
    writeApplied τ Γ.length k (eraseArgs key args) =
      erase key (Mettapedia.OSLF.Binding.bind (argsToSub args) r)

variable {key}

/-- **An η-long value stands for its body.** -/
theorem stands_of_value {τ : HOSolution} {k : TCalcSpec.VarKey} {Δ : Ctx tcalcSignature} {s : Unit}
    {r : Term (signature tcalcSignature target) Δ s}
    (value : hoValue τ k = hoLams Δ.length (erase key r)) : Stands key τ k r := by
  intro Γ args
  have counted : (eraseArgs key args).length = Δ.length := by
    rw [eraseArgs_length, List.length_map]
  cases arguments : eraseArgs key args with
  | nil =>
      rw [arguments] at counted
      have zero : Δ.length = 0 := counted.symm
      rw [zero] at value
      simp only [writeApplied, hoSWKey_eq, value, hoLams]
      rw [hoLift_eq_ren, erase_bind key (argsToSub args) (fun i => .bvar (i + Γ.length))
        (fun _ w => absurd (varIndex_lt w) (by rw [zero]; omega)), hoSubst_bvar]
  | cons a rest =>
      rw [arguments] at counted
      have nonempty : (a :: rest).reverse ≠ [] := by simp
      simp only [writeApplied]
      rw [hoSWApply_eq τ Γ.length k nonempty, value]
      unfold hoSWApplyV
      rw [List.length_reverse, counted, hoPeel_hoLams]
      simp only
      symm
      apply erase_bind
      intro s' w
      have inside : varIndex w < (a :: rest).length := by rw [counted]; exact varIndex_lt w
      rw [erase_argsToSub key args s' w, arguments]
      unfold hoBetaMap
      rw [ite_eq_left (by rw [List.length_reverse]; exact inside), List.length_reverse]
      exact getD_reverse _ _ _ inside

/-- **An unknown stands for a metavariable applied to the parameters, in order.** -/
theorem stands_of_unknown {τ : HOSolution} {k : TCalcSpec.VarKey} {Δ : Ctx tcalcSignature} (g : T)
    (args₀ : Args (signature tcalcSignature target) ((target g).1.map fun b => ([], b)) Δ)
    (value : hoValue τ k = hoTermOfKey (key g)) (spine : eraseArgs key args₀ = idSpine Δ.length) :
    Stands key τ k (.op (.inr (.mk g)) args₀ : Term (signature tcalcSignature target) Δ (target g).2) := by
  intro Γ args
  have counted : (eraseArgs key args).length = Δ.length := by
    rw [eraseArgs_length, List.length_map]
  have right : erase key (Mettapedia.OSLF.Binding.bind (argsToSub args)
      (.op (.inr (.mk g)) args₀ : Term (signature tcalcSignature target) Δ (target g).2)) =
      metaApp (key g) (eraseArgs key args) := by
    show metaApp (key g) (eraseArgs key (bindArgs (argsToSub args) args₀)) = _
    rw [eraseArgs_bindArgs key (argsToSub args) (fun i => (eraseArgs key args).getD i (.bvar 0))
      (fun s w => (erase_argsToSub key args s w).symm) args₀ (binderFree_params _), spine]
    congr 1
    rw [hoSubstList_eq_map, ← counted]
    conv_rhs => rw [← map_range_getD (eraseArgs key args) (.bvar 0)]
    simp only [idSpine, List.map_map]
    rfl
  rw [right]
  cases arguments : eraseArgs key args with
  | nil =>
      simp only [writeApplied, hoSWKey_eq, value, hoLift_termOfKey, metaApp]
  | cons a rest =>
      simp only [writeApplied]
      rw [hoSWApply_eq τ Γ.length k (by simp), value]
      unfold hoSWApplyV
      have none : hoPeel (a :: rest).reverse.length (hoTermOfKey (key g)) = none := by
        rw [List.length_reverse, List.length_cons]
        cases key g <;> rfl
      rw [none]
      simp only [hoLift_termOfKey, metaApp]

end Stands

/-! ## Erasure commutes with instantiation by what the unknowns stand for -/

section Instantiation

variable {V W : Type} {source : V → MetaArity tcalcSignature} {target : W → MetaArity tcalcSignature}
  {keySource : V → TCalcSpec.VarKey} {keyTarget : W → TCalcSpec.VarKey}

mutual
/-- **Erasure commutes with instantiation** by an assignment whose metavariables, on the support of
the term, stand for their values under a solution of the specification. -/
theorem erase_instantiate_of_stands (σ : Assignment source target) (τ : HOSolution) :
    ∀ {Γ : Ctx tcalcSignature} {s : Unit} (t : Term (signature tcalcSignature source) Γ s),
      (∀ v ∈ support t, Stands keyTarget τ (keySource v) (σ v)) →
      erase keyTarget (instantiate σ t) = hoSW τ Γ.length (erase keySource t)
  | _, _, .var _, _ => rfl
  | Γ, _, .op (.inl (.app f n)) args, stands => by
      have inner := eraseArgs_instantiateArgs_of_stands σ τ args (binderFree_replicate n)
        (fun v member => stands v (by simpa [support] using member))
      show TCalcSpec.Term.app f.1 (eraseArgs keyTarget (instantiateArgs σ args)) =
        hoSW τ Γ.length (TCalcSpec.Term.app f.1 (eraseArgs keySource args))
      rw [inner, hoSW_symbol]
  | Γ, _, .op (.inl .lam) (.cons body .nil), stands => by
      have inner := erase_instantiate_of_stands σ τ body
        (fun v member => stands v (by simpa [support, supportArgs] using member))
      show TCalcSpec.Term.lam (erase keyTarget (instantiate σ body)) =
        TCalcSpec.Term.lam (hoSW τ (Γ.length + 1) (erase keySource body))
      rw [inner]
      rfl
  | _, _, .op (.inl (.code _)) _, _ | _, _, .op (.inl (.str _)) _, _
  | _, _, .op (.inl (.name _)) _, _ | _, _, .op (.inl (.fresh _)) _, _ => rfl
  | Γ, _, .op (.inr (.mk v)) args, stands => by
      have written := eraseArgs_instantiateArgs_of_stands σ τ args (binderFree_params _)
        (fun w member => stands w (by simp [support, member]))
      show erase keyTarget
          (Mettapedia.OSLF.Binding.bind (argsToSub (instantiateArgs σ args)) (σ v)) =
        hoSW τ Γ.length (metaApp (keySource v) (eraseArgs keySource args))
      rw [hoSW_metaApp, ← written]
      exact (stands v (by simp [support]) (instantiateArgs σ args)).symm

theorem eraseArgs_instantiateArgs_of_stands (σ : Assignment source target) (τ : HOSolution) :
    ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
      (args : Args (signature tcalcSignature source) as Γ), BinderFree as →
      (∀ v ∈ supportArgs args, Stands keyTarget τ (keySource v) (σ v)) →
      eraseArgs keyTarget (instantiateArgs σ args) = hoSWList τ Γ.length (eraseArgs keySource args)
  | _, _, .nil, _, _ => rfl
  | _, Γ, .cons (bs := []) head tail, free, stands => by
      have first := erase_instantiate_of_stands σ τ (Γ := Γ) head
        (fun v member => stands v (List.mem_append_left _ member))
      have rest := eraseArgs_instantiateArgs_of_stands σ τ tail (binderFree_tail free)
        (fun v member => stands v (List.mem_append_right _ member))
      show erase keyTarget (instantiate σ head) :: eraseArgs keyTarget (instantiateArgs σ tail) =
        hoSW τ Γ.length (erase keySource head) :: hoSWList τ Γ.length (eraseArgs keySource tail)
      rw [first, rest]
  | _, _, .cons (bs := _ :: _) _ _, free, _ =>
      absurd (free _ (List.mem_cons_self ..)) (List.cons_ne_nil _ _)
end

end Instantiation

/-! ## Reading erasures back -/

section Inversion

variable {V : Type} {decl : V → MetaArity tcalcSignature} (key : V → TCalcSpec.VarKey)

/-- The parameters of a metavariable, in order, erase to the first variables. -/
theorem eraseArgs_selfArgs : ∀ Δ : Ctx tcalcSignature,
    eraseArgs key (selfArgs (T := signature tcalcSignature decl) Δ) = idSpine Δ.length
  | [] => rfl
  | u :: Δ => by
      have unfolded : eraseArgs key (selfArgs (T := signature tcalcSignature decl) (u :: Δ)) =
          TCalcSpec.Term.bvar 0 :: eraseArgs key (renameArgs (S := signature tcalcSignature decl)
            (fun _ index => Var.succ index) (selfArgs (T := signature tcalcSignature decl) Δ)) :=
        rfl
      rw [unfolded, eraseArgs_renameArgs key (fun _ index => Var.succ index) Nat.succ
        (fun _ _ => rfl) _ (binderFree_params _), eraseArgs_selfArgs Δ]
      simp [idSpine, hoRenList_eq_map, hoRen, List.range_succ_eq_map]

/-- A binder that is an erasure is the erasure of a binder. -/
theorem erase_eq_lam {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s) {b : Raw} (same : erase key t = .lam b) :
    ∃ body : Term (signature tcalcSignature decl) (() :: Γ) (),
      t = .op (.inl .lam) (.cons body .nil) ∧ erase key body = b := by
  match t, same with
  | .op (.inl .lam) (.cons body .nil), same => exact ⟨body, rfl, TCalcSpec.Term.lam.inj same⟩
  | .var _, same => simp [erase] at same
  | .op (.inl (.app _ _)) _, same => simp [erase] at same
  | .op (.inl (.code _)) _, same => simp [erase] at same
  | .op (.inl (.str _)) _, same => simp [erase] at same
  | .op (.inl (.name _)) _, same => simp [erase] at same
  | .op (.inl (.fresh _)) _, same => simp [erase] at same
  | .op (.inr (.mk v)) args, same =>
      cases arguments : eraseArgs key args with
      | nil =>
          rw [show erase key (.op (.inr (.mk v)) args : Term (signature tcalcSignature decl) Γ _) =
            metaApp (key v) (eraseArgs key args) from rfl, arguments] at same
          cases known : key v <;> simp [metaApp, hoTermOfKey, known] at same
      | cons _ _ =>
          rw [show erase key (.op (.inr (.mk v)) args : Term (signature tcalcSignature decl) Γ _) =
            metaApp (key v) (eraseArgs key args) from rfl, arguments] at same
          simp [metaApp] at same

/-- An application of a symbol that is an erasure is the erasure of that symbol applied. -/
theorem erase_eq_symbol {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s) (f : Symbol) {L : List Raw} (n : Nat)
    (counted : L.length = n) (same : erase key t = .app f.1 L) :
    ∃ args : Args (signature tcalcSignature decl) (List.replicate n ([], ())) Γ,
      t = .op (.inl (.app f n)) args ∧ eraseArgs key args = L := by
  match t, same with
  | .op (.inl (.app f' n')) args, same =>
      have parts := TCalcSpec.Term.app.inj same
      have symbols : f' = f := Subtype.ext parts.1
      subst symbols
      have lengths : n' = n := by
        have arity := eraseArgs_length key args
        rw [parts.2, counted] at arity
        simp only [Head.arity, List.length_replicate] at arity
        exact arity.symm
      subst lengths
      exact ⟨args, rfl, parts.2⟩
  | .var _, same => simp [erase] at same
  | .op (.inl .lam) (.cons body .nil), same =>
      have binder : erase key (.op (.inl .lam) (.cons body .nil) :
          Term (signature tcalcSignature decl) Γ s) = .lam (erase key body) := rfl
      rw [binder] at same
      cases same
  | .op (.inl (.code _)) _, same => simp [erase] at same
  | .op (.inl (.str _)) _, same => simp [erase] at same
  | .op (.inl (.name _)) _, same => simp [erase] at same
  | .op (.inl (.fresh _)) _, same => simp [erase] at same
  | .op (.inr (.mk v)) args, same =>
      cases arguments : eraseArgs key args with
      | nil =>
          rw [show erase key (.op (.inr (.mk v)) args : Term (signature tcalcSignature decl) Γ _) =
            metaApp (key v) (eraseArgs key args) from rfl, arguments] at same
          exact absurd same (hoTermOfKey_ne_app _ _ _)
      | cons _ _ =>
          rw [show erase key (.op (.inr (.mk v)) args : Term (signature tcalcSignature decl) Γ _) =
            metaApp (key v) (eraseArgs key args) from rfl, arguments] at same
          simp only [metaApp, TCalcSpec.Term.app.injEq] at same
          exact absurd same.1.symm f.2.1

/-- An unknown applied to arguments that is an erasure is the erasure of a metavariable applied. -/
theorem erase_eq_apply {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s) {h : Raw} {L : List Raw}
    (same : erase key t = .app "@apply" (h :: L)) :
    ∃ (v : V) (args : Args (signature tcalcSignature decl) ((decl v).1.map fun b => ([], b)) Γ),
      t = .op (.inr (.mk v)) args ∧ h = hoTermOfKey (key v) ∧ (eraseArgs key args).reverse = L := by
  match t, same with
  | .op (.inr (.mk v)) args, same =>
      rw [show erase key (.op (.inr (.mk v)) args : Term (signature tcalcSignature decl) Γ _) =
        metaApp (key v) (eraseArgs key args) from rfl] at same
      cases arguments : eraseArgs key args with
      | nil =>
          rw [arguments] at same
          exact absurd same (hoTermOfKey_ne_app _ _ _)
      | cons a rest =>
          rw [arguments] at same
          simp only [metaApp, TCalcSpec.Term.app.injEq, List.cons.injEq, true_and] at same
          exact ⟨v, args, rfl, same.1.symm, by rw [arguments]; exact same.2⟩
  | .var _, same => simp [erase] at same
  | .op (.inl (.app f _)) _, same =>
      simp only [erase, TCalcSpec.Term.app.injEq] at same
      exact absurd same.1 f.2.1
  | .op (.inl .lam) (.cons body .nil), same =>
      have binder : erase key (.op (.inl .lam) (.cons body .nil) :
          Term (signature tcalcSignature decl) Γ s) = .lam (erase key body) := rfl
      rw [binder] at same
      cases same
  | .op (.inl (.code _)) _, same => simp [erase] at same
  | .op (.inl (.str _)) _, same => simp [erase] at same
  | .op (.inl (.name _)) _, same => simp [erase] at same
  | .op (.inl (.fresh _)) _, same => simp [erase] at same

/-- An erasure applies only unknowns. -/
theorem erase_apply_head {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s) :
    ∀ h rest, erase key t = .app "@apply" (h :: rest) → ∃ k, h = hoTermOfKey k := by
  intro h rest same
  obtain ⟨v, _, _, head, _⟩ := erase_eq_apply key t same
  exact ⟨key v, head⟩

end Inversion

/-! ## A term is determined by its erasures under all key maps -/

section Joint

variable {T : Type} {target : T → MetaArity tcalcSignature}

mutual
/-- **A term is determined by its erasures under all key maps**: no key map need be one to one. -/
theorem erase_jointly_injective :
    ∀ {Γ : Ctx tcalcSignature} {s : Unit} (t u : Term (signature tcalcSignature target) Γ s),
      (∀ κ : T → TCalcSpec.VarKey, erase κ t = erase κ u) → t = u
  | _, _, .var v, .var w, same => by
      have indices : varIndex v = varIndex w := by
        simpa only [erase, TCalcSpec.Term.bvar.injEq] using same (fun _ => .vLocal 0)
      rw [varIndex_injective indices]
  | _, _, .var _, .op o args, same => by
      have one := same (fun _ => .vLocal 0)
      rw [erase_op] at one
      exact absurd one.symm (opRaw_ne_bvar _ o _ _)
  | _, _, .op o args, .var _, same => by
      have one := same (fun _ => .vLocal 0)
      rw [erase_op] at one
      exact absurd one (opRaw_ne_bvar _ o _ _)
  | _, _, .op o args, .op o' args', same => by
      classical
      have read : ∀ κ : T → TCalcSpec.VarKey,
          (∀ m m' : Operator target _, o = .inr m → o' = .inr m' → κ m.key = κ m'.key → m = m') →
            o = o' ∧ eraseArgs κ args = eraseArgs κ args' := fun κ separates =>
        opRaw_injective_of κ o o' _ _ (eraseArgs_length κ args) (eraseArgs_length κ args')
          separates (by rw [← erase_op, ← erase_op]; exact same κ)
      obtain rfl : o = o' := by
        cases o with
        | inl _ => exact (read (fun _ => .vLocal 0) (fun _ _ inr _ _ => by cases inr)).1
        | inr m =>
            cases o' with
            | inl _ => exact (read (fun _ => .vLocal 0) (fun _ _ _ inr _ => by cases inr)).1
            | inr m' =>
                refine (read (fun x => if x = m.key then .vLocal 0 else .vLocal 1) ?_).1
                intro n n' first second keys
                obtain rfl := Sum.inr.inj first
                obtain rfl := Sum.inr.inj second
                by_cases same' : m'.key = m.key
                · exact Operator.key_injective same'.symm
                · simp [same'] at keys
      have all : ∀ κ : T → TCalcSpec.VarKey, eraseArgs κ args = eraseArgs κ args' := fun κ =>
        (read κ (fun _ _ first second _ => Sum.inr.inj (first.symm.trans second))).2
      rw [eraseArgs_jointly_injective args args' all]

theorem eraseArgs_jointly_injective :
    ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
      (args args' : Args (signature tcalcSignature target) as Γ),
      (∀ κ : T → TCalcSpec.VarKey, eraseArgs κ args = eraseArgs κ args') → args = args'
  | _, _, .nil, .nil, _ => rfl
  | _, _, .cons head tail, .cons head' tail', same => by
      have heads : ∀ κ : T → TCalcSpec.VarKey, erase κ head = erase κ head' := fun κ =>
        (List.cons.inj (same κ)).1
      have tails : ∀ κ : T → TCalcSpec.VarKey, eraseArgs κ tail = eraseArgs κ tail' := fun κ =>
        (List.cons.inj (same κ)).2
      rw [erase_jointly_injective head head' heads, eraseArgs_jointly_injective tail tail' tails]
end

end Joint

/-! ## Taking a renaming back on its image -/

section LeftInverse

variable {T : Type} {target : T → MetaArity tcalcSignature}

open Classical in
/-- A substitution that takes a renaming back on its image: each variable of the image to the
variable it came from, and every other variable to the literal `0`. -/
noncomputable def leftInverse {Δ Γ : Ctx tcalcSignature} (π : Ren tcalcSignature Δ Γ) :
    Sub (signature tcalcSignature target) Γ Δ := fun s y =>
  if found : ∃ x, π s x = y then .var found.choose else .op (.inl (.code 0)) .nil

theorem leftInverse_spine {Δ Γ : Ctx tcalcSignature} {π : Ren tcalcSignature Δ Γ}
    (injective : ∀ s, Function.Injective (π s)) (s : Unit) (x : Var Δ s) :
    leftInverse (target := target) π s (π s x) = .var x := by
  have found : ∃ x', π s x' = π s x := ⟨x, rfl⟩
  unfold leftInverse
  rw [dite_eq_left found]
  exact congrArg Term.var (injective s found.choose_spec)

/-- Where the renaming reaches every variable, renaming after taking back is the identity. -/
theorem rename_leftInverse {Δ Γ : Ctx tcalcSignature} {π : Ren tcalcSignature Δ Γ}
    (injective : ∀ s, Function.Injective (π s)) (onto : ∀ s (y : Var Γ s), ∃ x, π s x = y)
    {s : Unit} (t : Term (signature tcalcSignature target) Γ s) :
    rename (S := signature tcalcSignature target) π
      (Mettapedia.OSLF.Binding.bind (leftInverse (target := target) π) t) = t := by
  rw [rename_bind]
  have identity : (fun (s : Unit) (y : Var Γ s) =>
      rename (S := signature tcalcSignature target) π (leftInverse (target := target) π s y)) =
      fun (s : Unit) (y : Var Γ s) =>
        (Term.var y : Term (signature tcalcSignature target) Γ s) := by
    funext s y
    obtain ⟨x, rfl⟩ := onto s y
    rw [leftInverse_spine injective]
    rfl
  rw [identity, bind_id]

/-- The raw substitution of `leftInverse`: an index of the context goes to the erasure of what the
variable is taken back to, and an index beyond the context moves past the parameters. -/
noncomputable def readBackSubst (key : T → TCalcSpec.VarKey) {Δ Γ : Ctx tcalcSignature}
    (π : Ren tcalcSignature Δ Γ) (i : Nat) : Raw :=
  match (varsOf Γ)[i]? with
  | some y => erase key (leftInverse (target := target) π () y)
  | none => .bvar (i - Γ.length + Δ.length)

theorem readBackSubst_var (key : T → TCalcSpec.VarKey) {Δ Γ : Ctx tcalcSignature}
    (π : Ren tcalcSignature Δ Γ) (y : Var Γ ()) :
    readBackSubst (target := target) key π (varIndex y) =
      erase key (leftInverse (target := target) π () y) := by
  unfold readBackSubst
  rw [varsOf_varIndex]

theorem readBackSubst_outside (key : T → TCalcSpec.VarKey) {Δ Γ : Ctx tcalcSignature}
    (π : Ren tcalcSignature Δ Γ) {i : Nat} (outside : Γ.length ≤ i) :
    readBackSubst (target := target) key π i = .bvar (i - Γ.length + Δ.length) := by
  unfold readBackSubst
  rw [varsOf_outside outside]

end LeftInverse

/-! ## What the residual's unknown stands for, read off one occurrence -/

section ReadBack

variable {T : Type} {target : T → MetaArity tcalcSignature} (key : T → TCalcSpec.VarKey)

/-- **An unknown applied to distinct variables, read back.** If the unknown `k`, applied to the
variables `π` picks for the parameters, is written out as the erasure of a later term, then `k`
stands for that term with the variables taken back to the parameters. -/
theorem stands_of_spine {Δ Γ : Ctx tcalcSignature} (π : Ren tcalcSignature Δ Γ)
    (injective : ∀ x, Function.Injective (π x)) {s : Unit}
    (part : Term (signature tcalcSignature target) Γ s) (δ : HOSolution) (k : TCalcSpec.VarKey)
    (spine : List Raw) (spineLength : spine.length = Δ.length)
    (spineAt : ∀ x : Var Δ (), spine.getD (varIndex x) (.bvar 0) = .bvar (varIndex (π () x)))
    (reads : writeApplied δ Γ.length k spine = erase key part) :
    Stands key δ k
      (Mettapedia.OSLF.Binding.bind (leftInverse (target := target) π) part) := by
  have bound : ∀ (s' : Unit) (y : Var Γ s'),
      readBackSubst (target := target) key π (varIndex y) =
        erase key (leftInverse (target := target) π s' y) := by
    intro s' y
    cases s'
    exact readBackSubst_var key π y
  have instanceEq :
      erase key (Mettapedia.OSLF.Binding.bind (leftInverse (target := target) π) part) =
        hoSubst (readBackSubst (target := target) key π) (erase key part) :=
    erase_bind key (leftInverse (target := target) π) (readBackSubst (target := target) key π)
      bound part
  have atIndex : ∀ j, j < Δ.length →
      hoSubst (readBackSubst (target := target) key π) (spine.getD j (.bvar 0)) = .bvar j := by
    intro j inside
    have index := varIndex_varsOf Δ j (by rw [varsOf_length]; exact inside)
    rw [← index, spineAt]
    show readBackSubst (target := target) key π (varIndex (π () _)) = _
    rw [readBackSubst_var, leftInverse_spine injective]
    rfl
  have back : ∀ j, hoSubst (readBackSubst (target := target) key π)
      (hoBetaMap Γ.length spine.reverse j) = .bvar j := by
    intro j
    unfold hoBetaMap
    rw [List.length_reverse, spineLength]
    split
    · next inside =>
        have reversed := getD_reverse spine j (.bvar 0) (by rw [spineLength]; exact inside)
        rw [spineLength] at reversed
        rw [reversed]
        exact atIndex j inside
    · next outside =>
        show readBackSubst (target := target) key π _ = _
        rw [readBackSubst_outside key π (by omega)]
        congr 1
        omega
  have identity : ∀ b, hoSubst (readBackSubst (target := target) key π)
      (hoSubst (hoBetaMap Γ.length spine.reverse) b) = b := by
    intro b
    rw [hoSubst_subst]
    have pointwise : (fun i => hoSubst (readBackSubst (target := target) key π)
        (hoBetaMap Γ.length spine.reverse i)) = fun i => .bvar i := funext back
    rw [pointwise]
    exact hoSubst_bvar_self b
  cases spine with
  | nil =>
      have zero : Δ.length = 0 := spineLength.symm
      apply stands_of_value
      rw [zero, hoLams, instanceEq, ← reads]
      simp only [writeApplied, hoSWKey_eq]
      have lifted : hoLift Γ.length (hoValue δ k) =
          hoSubst (hoBetaMap Γ.length ([] : List Raw).reverse) (hoValue δ k) := by
        rw [hoLift_eq_ren, ← hoSubst_bvar]
        congr 1
      rw [lifted, identity]
  | cons a rest =>
      simp only [writeApplied] at reads
      rw [hoSWApply_eq δ Γ.length k (by simp)] at reads
      unfold hoSWApplyV at reads
      rw [List.length_reverse, spineLength] at reads
      cases peeled : hoPeel Δ.length (hoValue δ k) with
      | some b =>
          rw [peeled] at reads
          simp only at reads
          apply stands_of_value
          rw [hoPeel_lams _ _ _ peeled, instanceEq, ← reads, identity]
      | none =>
          rw [peeled] at reads
          simp only at reads
          obtain ⟨g, targs, rfl, head, reversed⟩ := erase_eq_apply key part reads.symm
          have value : hoValue δ k = hoTermOfKey (key g) := hoLift_eq_termOfKey head
          have spineArgs : eraseArgs key targs = a :: rest := by
            rw [← List.reverse_reverse (eraseArgs key targs), reversed, List.reverse_reverse]
          have spineFact : eraseArgs key (bindArgs (leftInverse (target := target) π) targs) =
              idSpine Δ.length := by
            rw [eraseArgs_bindArgs key (leftInverse (target := target) π)
              (readBackSubst (target := target) key π) bound targs (binderFree_params _), spineArgs,
              hoSubstList_eq_map]
            apply List.ext_getElem (by rw [List.length_map, idSpine_length, spineLength])
            intro j _ inside
            rw [idSpine_length] at inside
            have at' := atIndex j inside
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [spineLength]; exact inside), Option.getD_some] at at'
            rw [List.getElem_map, at']
            simp [idSpine]
          intro Γ' args
          exact stands_of_unknown g (bindArgs (leftInverse (target := target) π) targs) value
            spineFact args

variable {W : Type} {answer : W → MetaArity tcalcSignature} (keyAns : W → TCalcSpec.VarKey)

/-- **What the residual's unknown stands for, read off one occurrence.** Where a metavariable
applied to distinct variables is written out as the erasure of a later term, the metavariable's
unknown stands for that term with the variables taken back to the parameters. -/
theorem stands_of_occurrence (w : W) {Γ : Ctx tcalcSignature}
    (π : Ren tcalcSignature (answer w).1 Γ) (injective : ∀ x, Function.Injective (π x))
    (part : Term (signature tcalcSignature target) Γ (answer w).2) (δ : HOSolution)
    (reads : hoSW δ Γ.length (erase keyAns
      (rename (S := signature tcalcSignature answer) π (generator answer w))) = erase key part) :
    Stands key δ (keyAns w)
      (Mettapedia.OSLF.Binding.bind (leftInverse (target := target) π) part) := by
  have spineAt : ∀ x : Var (answer w).1 (),
      (eraseArgs keyAns (renameArgs (S := signature tcalcSignature answer) π
        (selfArgs (T := signature tcalcSignature answer) (answer w).1))).getD (varIndex x)
          (.bvar 0) = .bvar (varIndex (π () x)) := by
    intro x
    rw [← erase_argsToSub keyAns _ () x, argsToSub_renameArgs, argsToSub_selfArgs]
    rfl
  have spineLength : (eraseArgs keyAns (renameArgs (S := signature tcalcSignature answer) π
      (selfArgs (T := signature tcalcSignature answer) (answer w).1))).length =
      (answer w).1.length := by
    rw [eraseArgs_length, List.length_map]
  have atoms : ∀ a ∈ eraseArgs keyAns (renameArgs (S := signature tcalcSignature answer) π
      (selfArgs (T := signature tcalcSignature answer) (answer w).1)), hoIsAtom a = true := by
    intro a member
    obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
    have inner : j < (varsOf (answer w).1).length := by
      rw [varsOf_length, ← spineLength]
      exact inside
    have value := spineAt ((varsOf (answer w).1)[j]'inner)
    rw [varIndex_varsOf _ j inner, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside,
      Option.getD_some] at value
    rw [value]
    rfl
  have written : hoSW δ Γ.length (erase keyAns
      (rename (S := signature tcalcSignature answer) π (generator answer w))) =
      writeApplied δ Γ.length (keyAns w) (eraseArgs keyAns
        (renameArgs (S := signature tcalcSignature answer) π
          (selfArgs (T := signature tcalcSignature answer) (answer w).1))) := by
    show hoSW δ Γ.length (metaApp (keyAns w) _) = _
    rw [hoSW_metaApp, hoSWList_atoms δ Γ.length _ atoms]
  intro Γ' args
  exact stands_of_spine key π injective part δ (keyAns w) _ spineLength spineAt
    (written.symm.trans reads) args

end ReadBack

/-! ## Finding the occurrence before the key map -/

section Occurrences

variable {W : Type} {answer : W → MetaArity tcalcSignature} {T : Type}
  {target : T → MetaArity tcalcSignature}

mutual
/-- **A metavariable occurs as a pattern**: somewhere in the term, outside the arguments of every
metavariable, it is applied to distinct variables. Elsewhere it may occur applied to anything. -/
def PatternOccurs (w : W) : {Γ : Ctx tcalcSignature} → {s : Unit} →
    Term (signature tcalcSignature answer) Γ s → Prop
  | _, _, .var _ => False
  | _, _, .op (.inl _) args => PatternOccursArgs w args
  | Γ, _, .op (.inr (.mk w')) args =>
      ∃ (_ : w' = w) (π : Ren tcalcSignature (answer w').1 Γ), (∀ x, Function.Injective (π x)) ∧
        args = renameArgs (S := signature tcalcSignature answer) π
          (selfArgs (T := signature tcalcSignature answer) (answer w').1)

/-- The metavariable occurs as a pattern in one of the arguments. -/
def PatternOccursArgs (w : W) : {as : List (List Unit × Unit)} → {Γ : Ctx tcalcSignature} →
    Args (signature tcalcSignature answer) as Γ → Prop
  | _, _, .nil => False
  | _, _, .cons head tail => PatternOccurs w head ∨ PatternOccursArgs w tail
end

mutual
theorem support_of_patternOccurs (w : W) : ∀ {Γ : Ctx tcalcSignature} {s : Unit}
    (u : Term (signature tcalcSignature answer) Γ s), PatternOccurs w u → w ∈ support u
  | _, _, .var _, occurs => occurs.elim
  | _, _, .op (.inl _) args, occurs => by
      simpa [support] using support_of_patternOccursArgs w args occurs
  | _, _, .op (.inr (.mk _)) _, occurs => by
      obtain ⟨rfl, -⟩ := occurs
      simp [support]

theorem support_of_patternOccursArgs (w : W) : ∀ {as : List (List Unit × Unit)}
    {Γ : Ctx tcalcSignature} (args : Args (signature tcalcSignature answer) as Γ),
    PatternOccursArgs w args → w ∈ supportArgs args
  | _, _, .nil, occurs => occurs.elim
  | _, _, .cons head tail, occurs => by
      rcases occurs with inHead | inTail
      · exact List.mem_append_left _ (support_of_patternOccurs w head inHead)
      · exact List.mem_append_right _ (support_of_patternOccursArgs w tail inTail)
end

variable (keyAns : W → TCalcSpec.VarKey)

/-- **A place of a metavariable, read off a later term.** The metavariable `w` occurs applied to
distinct variables (`spine`); wherever `premise` holds of a key map and a solution, the occurrence
written out under the solution is the erasure of `part` under the key map. -/
structure Occurrence (w : W) (premise : (T → TCalcSpec.VarKey) → HOSolution → Prop) where
  context : Ctx tcalcSignature
  spine : Ren tcalcSignature (answer w).1 context
  injective : ∀ x, Function.Injective (spine x)
  part : Term (signature tcalcSignature target) context (answer w).2
  reads : ∀ κ δ, premise κ δ →
    hoSW δ context.length (erase keyAns
      (rename (S := signature tcalcSignature answer) spine (generator answer w))) = erase κ part

variable {keyAns}

/-- A place read under a premise is read under every stronger premise. -/
def Occurrence.weaken {w : W} {P Q : (T → TCalcSpec.VarKey) → HOSolution → Prop}
    (o : Occurrence (answer := answer) (target := target) keyAns w P)
    (implies : ∀ κ δ, Q κ δ → P κ δ) :
    Occurrence (answer := answer) (target := target) keyAns w Q :=
  ⟨o.context, o.spine, o.injective, o.part, fun κ δ q => o.reads κ δ (implies κ δ q)⟩

variable (keyAns) in
/-- Under a premise that never holds, any place serves. -/
def Occurrence.junk (w : W) {P : (T → TCalcSpec.VarKey) → HOSolution → Prop}
    (impossible : ∀ κ δ, ¬ P κ δ) : Occurrence (answer := answer) (target := target) keyAns w P :=
  ⟨(answer w).1, fun _ x => x, fun _ _ _ same => same, .op (.inl (.code 0)) .nil,
    fun κ δ p => absurd p (impossible κ δ)⟩

variable (keyAns)

mutual
/-- **The place of a metavariable's pattern occurrence, found before any key map.** For every later
term of the same context there is a place such that, wherever the term written out under a solution
is the later term's erasure, the metavariable's occurrence written out is the erasure of the part
of the later term at that place. -/
theorem occurrence_of_pattern (w : W) :
    ∀ {Γ : Ctx tcalcSignature} {s : Unit} (u : Term (signature tcalcSignature answer) Γ s),
      PatternOccurs w u → ∀ t : Term (signature tcalcSignature target) Γ s,
        Nonempty (Occurrence (answer := answer) (target := target) keyAns w fun κ δ =>
          hoSW δ Γ.length (erase keyAns u) = erase κ t)
  | _, _, .var _, occurs, _ => occurs.elim
  | Γ, s, .op (.inl (.app f n)) args, occurs, t => by
      classical
      by_cases shaped : ∃ (f' : Symbol)
          (targs : Args (signature tcalcSignature target) (List.replicate n ([], ())) Γ),
          t = .op (.inl (.app f' n)) targs
      · obtain ⟨f', targs, rfl⟩ := shaped
        obtain ⟨occurrence⟩ := occurrence_of_patternArgs w args (binderFree_replicate n) occurs
          targs
        refine ⟨occurrence.weaken fun κ δ same => ?_⟩
        have written : TCalcSpec.Term.app f.1 (hoSWList δ Γ.length (eraseArgs keyAns args)) =
            TCalcSpec.Term.app f'.1 (eraseArgs κ targs) := by
          rw [← hoSW_symbol]
          exact same
        exact (TCalcSpec.Term.app.inj written).2
      · refine ⟨Occurrence.junk keyAns w fun κ δ same => shaped ?_⟩
        have written : hoSW δ Γ.length (erase keyAns
            (.op (.inl (.app f n)) args : Term (signature tcalcSignature answer) Γ s)) =
            .app f.1 (hoSWList δ Γ.length (eraseArgs keyAns args)) :=
          hoSW_symbol δ Γ.length f (eraseArgs keyAns args)
        obtain ⟨targs, equal, -⟩ := erase_eq_symbol κ t f n
          (by rw [hoSWList_length, eraseArgs_length]; simp [Head.arity])
          (same.symm.trans written)
        exact ⟨f, targs, equal⟩
  | Γ, s, .op (.inl .lam) (.cons body .nil), occurs, t => by
      classical
      by_cases shaped : ∃ tbody : Term (signature tcalcSignature target) (() :: Γ) (),
          t = .op (.inl .lam) (.cons tbody .nil)
      · obtain ⟨tbody, rfl⟩ := shaped
        have inBody : PatternOccurs w body := occurs.elim id False.elim
        obtain ⟨occurrence⟩ := occurrence_of_pattern w body inBody tbody
        refine ⟨occurrence.weaken fun κ δ same => ?_⟩
        have written : TCalcSpec.Term.lam (hoSW δ (Γ.length + 1) (erase keyAns body)) =
            TCalcSpec.Term.lam (erase κ tbody) := same
        exact TCalcSpec.Term.lam.inj written
      · refine ⟨Occurrence.junk keyAns w fun κ δ same => shaped ?_⟩
        obtain ⟨tbody, equal, -⟩ := erase_eq_lam κ t
          (show erase κ t = .lam (hoSW δ (Γ.length + 1) (erase keyAns body)) from same.symm)
        exact ⟨tbody, equal⟩
  | _, _, .op (.inl (.code _)) .nil, occurs, _
  | _, _, .op (.inl (.str _)) .nil, occurs, _
  | _, _, .op (.inl (.name _)) .nil, occurs, _
  | _, _, .op (.inl (.fresh _)) .nil, occurs, _ => occurs.elim
  | Γ, _, .op (.inr (.mk _)) args, occurs, t => by
      obtain ⟨rfl, π, injective, rfl⟩ := occurs
      exact ⟨⟨Γ, π, injective, t, fun κ δ same => same⟩⟩

theorem occurrence_of_patternArgs (w : W) :
    ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
      (args : Args (signature tcalcSignature answer) as Γ), BinderFree as →
      PatternOccursArgs w args → ∀ targs : Args (signature tcalcSignature target) as Γ,
        Nonempty (Occurrence (answer := answer) (target := target) keyAns w fun κ δ =>
          hoSWList δ Γ.length (eraseArgs keyAns args) = eraseArgs κ targs)
  | _, _, .nil, _, occurs, _ => occurs.elim
  | _, Γ, .cons (bs := []) head tail, free, occurs, .cons thead ttail => by
      rcases occurs with inHead | inTail
      · obtain ⟨occurrence⟩ := occurrence_of_pattern w head inHead thead
        exact ⟨occurrence.weaken fun κ δ same => (List.cons.inj same).1⟩
      · obtain ⟨occurrence⟩ := occurrence_of_patternArgs w tail (binderFree_tail free) inTail
          ttail
        exact ⟨occurrence.weaken fun κ δ same => (List.cons.inj same).2⟩
  | _, _, .cons (bs := _ :: _) _ _, free, _, _ =>
      absurd (free _ (List.mem_cons_self ..)) (List.cons_ne_nil _ _)
end

end Occurrences

/-! ## The residual at one unknown -/

/-- **The residual at one unknown.** Let the solver's value for `k`, applied to the first `n`
variables, be written out as an erasure `e`, and let a later solution's value for `k`, `n` binders
around `c`, be the solver's value written out under `δ`. Then `c` is `e` written out under `δ`.
This covers a solver's value that is an unknown, η-short: there `δ`'s value is η-long. -/
theorem factor_value {σ δ : HOSolution} {k : TCalcSpec.VarKey} {n : Nat} {c e : Raw}
    (through : hoLams n c = hoSW δ 0 (hoValue σ k))
    (applied : writeApplied σ n k (idSpine n) = e)
    (erasure : ∀ h rest, e = .app "@apply" (h :: rest) → ∃ k', h = hoTermOfKey k') :
    c = hoSW δ n e := by
  cases n with
  | zero =>
      have value : hoValue σ k = e := by
        rw [← applied]
        simp only [idSpine, List.range_zero, List.map_nil, writeApplied, hoSWKey_eq, hoLift_zero]
      rw [← value]
      simpa only [hoLams] using through
  | succ n =>
      have nonempty : (idSpine (n + 1)).reverse ≠ [] := by
        simp [idSpine]
      have identityMap : hoBetaMap (n + 1) (idSpine (n + 1)).reverse = fun i => .bvar i :=
        funext (hoBetaMap_idSpine (n + 1))
      obtain ⟨a, rest, split⟩ : ∃ a rest, idSpine (n + 1) = a :: rest :=
        List.exists_cons_of_ne_nil (by simp [idSpine])
      have written : writeApplied σ (n + 1) k (idSpine (n + 1)) =
          hoSWApplyV (n + 1) (hoValue σ k) (idSpine (n + 1)).reverse := by
        rw [split]
        simp only [writeApplied]
        rw [← split, hoSWApply_eq σ (n + 1) k nonempty]
      rw [written] at applied
      unfold hoSWApplyV at applied
      rw [List.length_reverse, idSpine_length] at applied
      cases peeled : hoPeel (n + 1) (hoValue σ k) with
      | some b =>
          rw [peeled] at applied
          simp only [identityMap, hoSubst_bvar_self] at applied
          rw [hoPeel_lams _ _ _ peeled, hoSW_lams, Nat.zero_add] at through
          have bodies := congrArg (hoPeel (n + 1)) through
          rw [hoPeel_hoLams, hoPeel_hoLams] at bodies
          rw [Option.some.inj bodies, applied]
      | none =>
          rw [peeled] at applied
          simp only at applied
          obtain ⟨k', head⟩ := erasure _ _ applied.symm
          have value : hoValue σ k = hoTermOfKey k' := hoLift_eq_termOfKey head
          rw [value, TCalcSpec.HigherOrder.hoSW_termOfKey] at through
          have later : δ k' = some (hoLams (n + 1) c) := by
            unfold hoValue at through
            cases known : δ k' with
            | none =>
                rw [known] at through
                cases k' <;> simp [hoTermOfKey, hoLams] at through
            | some v =>
                rw [known] at through
                simp only [Option.getD_some] at through
                rw [through]
          obtain ⟨r, rr, revSplit⟩ := List.exists_cons_of_ne_nil nonempty
          have atoms : ∀ x ∈ r :: rr, hoIsAtom x = true := by
            rw [← revSplit]
            intro x member
            exact idSpine_atoms (n + 1) x (List.mem_reverse.mp member)
          rw [← applied, head, revSplit, hoSW_applied, hoSWList_atoms δ (n + 1) (r :: rr) atoms,
            hoSWApply_lams δ (n + 1) k' (n + 1) c (r :: rr) later
              (by rw [← revSplit, List.length_reverse, idSpine_length]),
            ← revSplit, identityMap, hoSubst_bvar_self]

/-! ## The most-general check gives a principal answer -/

section Principal

variable {V W : Type} {source : V → MetaArity tcalcSignature}
  {answer : W → MetaArity tcalcSignature} {keySource : V → TCalcSpec.VarKey}
  {keyAns : W → TCalcSpec.VarKey}

/-- The erasures of a store of equations between closed terms. -/
def eraseStore (keySource : V → TCalcSpec.VarKey)
    (store : List (Term (signature tcalcSignature source) [] () ×
      Term (signature tcalcSignature source) [] ())) : List (Raw × Raw) :=
  store.map fun e => (erase keySource e.1, erase keySource e.2)

/-- The same store, as equations of the contextual calculus. -/
def observeStore
    (store : List (Term (signature tcalcSignature source) [] () ×
      Term (signature tcalcSignature source) [] ())) :
    List (Observation tcalcSignature source × Observation tcalcSignature source) :=
  store.map fun e => (observe e.1, observe e.2)

/-- **The specification's most-general check gives the calculus's principal answer.** Take
equations between closed terms whose unknowns are the metavariables of `source`, and a solver's
solution `σ` that the check finds most general (`hoGeneralOK`), with no generative name at a scope
level. Let `σc` be what `σ` is in the calculus:
* it solves the equations (`sound`);
* on each unknown of the equations, `σ` stands for `σc`'s value (`stands`);
* each metavariable in those values occurs, in one of them, applied to distinct variables
  (`occurs`); elsewhere it may be applied to anything;
* every other metavariable goes to a metavariable of its own applied to all its parameters, which
  occurs nowhere else (`untouched`).
Then `σc` is a principal answer of the equations at `Frames.contextual`: every solution into every
later frame is `σc` followed by a contextual assignment. -/
theorem principal_of_generalOK (injective : Function.Injective keySource)
    (store : List (Term (signature tcalcSignature source) [] () ×
      Term (signature tcalcSignature source) [] ()))
    {lv : HOScope} {fuel : Nat} {σ : HOSolution} (σc : Assignment source answer)
    (general : hoGeneralOK lv fuel (eraseStore keySource store)
      (hoEquationKeys (eraseStore keySource store)) σ = true)
    (unleveled : ∀ m, lv.name m = 0)
    (sound : ∀ e ∈ store, instantiate σc e.1 = instantiate σc e.2)
    (stands : ∀ v, keySource v ∈ hoEquationKeys (eraseStore keySource store) →
      Stands keyAns σ (keySource v) (σc v))
    (occurs : ∀ v, keySource v ∈ hoEquationKeys (eraseStore keySource store) →
      ∀ w ∈ support (σc v), ∃ v₀, keySource v₀ ∈ hoEquationKeys (eraseStore keySource store) ∧
        PatternOccurs w (σc v₀))
    (untouched : ∀ v, keySource v ∉ hoEquationKeys (eraseStore keySource store) →
      ∃ (w : W) (π : Ren tcalcSignature (answer w).1 (source v).1),
        (∀ x, Function.Injective (π x)) ∧ (∀ x (y : Var (source v).1 x), ∃ z, π x z = y) ∧
        σc v = rename (S := signature tcalcSignature answer) π (generator answer w) ∧
        ∀ v', v' ≠ v → w ∉ support (σc v')) :
    (Interface.Frames.contextual tcalcSignature).Principal (a := ⟨V, source⟩)
      (m := ⟨W, answer⟩) (observeStore store) σc := by
  classical
  constructor
  · intro e member
    obtain ⟨e₀, inside, rfl⟩ := List.mem_map.mp member
    show instantiateObservation σc (observe e₀.1) = instantiateObservation σc (observe e₀.2)
    rw [instantiateObservation_observe, instantiateObservation_observe, sound e₀ inside]
  · intro G f models
    have solved : ∀ e ∈ store, instantiate f e.1 = instantiate f e.2 := by
      intro e inside
      have one : instantiateObservation f (observe e.1) = instantiateObservation f (observe e.2) :=
        models (observe e.1, observe e.2) (List.mem_map.mpr ⟨e, inside, rfl⟩)
      rw [instantiateObservation_observe, instantiateObservation_observe] at one
      exact observe_injective one
    -- for every key map of the later frame, the specification's factorization
    have through : ∀ κ : G.Names → TCalcSpec.VarKey, ∃ δ : HOSolution,
        ∀ v, keySource v ∈ hoEquationKeys (eraseStore keySource store) →
          erase κ (f v) = hoSW δ (source v).1.length (erase keyAns (σc v)) := by
      intro κ
      have represents := solutionOf_represents (keyTarget := κ) injective f
      have keeps : lv.Keeps (solutionOf keySource κ f) := fun _ _ _ m _ => by
        rw [unleveled m]
        exact Nat.zero_le _
      have equal : ∀ p ∈ eraseStore keySource store,
          hoSW (solutionOf keySource κ f) 0 p.1 = hoSW (solutionOf keySource κ f) 0 p.2 := by
        intro p member
        obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
        have one := erase_instantiate f (solutionOf keySource κ f) represents e.1
        have two := erase_instantiate f (solutionOf keySource κ f) represents e.2
        simp only [List.length_nil] at one two
        show hoSW _ 0 (erase keySource e.1) = hoSW _ 0 (erase keySource e.2)
        rw [← one, ← two, solved e inside]
      have long : ∀ p ∈ eraseStore keySource store,
          HOLongOn (solutionOf keySource κ f) p.1 ∧ HOLongOn (solutionOf keySource κ f) p.2 := by
        intro p member
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
        exact ⟨(solutionOf_etaLong (keyTarget := κ) injective f e.1).long,
          (solutionOf_etaLong (keyTarget := κ) injective f e.2).long⟩
      obtain ⟨δ, factors, -⟩ := hoGeneralOK_sound general _ keeps equal long
      refine ⟨δ, fun v member =>
        factor_value (σ := σ) (k := keySource v) ?_ ?_ (erase_apply_head keyAns (σc v))⟩
      · rw [← factors _ member]
        simp only [hoValue, represents v, Option.getD_some]
      · have applied :=
          stands v member (selfArgs (T := signature tcalcSignature answer) (source v).1)
        rw [eraseArgs_selfArgs] at applied
        rw [applied]
        have identity : argsToSub (selfArgs (T := signature tcalcSignature answer) (source v).1) =
            fun (s : Unit) (x : Var (source v).1 s) =>
              (Term.var x : Term (signature tcalcSignature answer) (source v).1 s) := by
          funext s x
          exact argsToSub_selfArgs _ s x
        rw [identity, bind_id]
    -- the place of each metavariable of the answer on the equations' unknowns
    have places : ∀ (w : W) (h : ∃ v, keySource v ∈ hoEquationKeys (eraseStore keySource store) ∧
        PatternOccurs w (σc v)),
        Nonempty (Occurrence (answer := answer) (target := G.arity) keyAns w fun κ δ =>
          hoSW δ (source h.choose).1.length (erase keyAns (σc h.choose)) =
            erase κ (f h.choose)) :=
      fun w h => occurrence_of_pattern keyAns w (σc h.choose) h.choose_spec.2 (f h.choose)
    obtain ⟨residual, residualIs⟩ : ∃ residual : Assignment answer G.arity, residual = fun w =>
        if h : ∃ v, keySource v ∈ hoEquationKeys (eraseStore keySource store) ∧
            PatternOccurs w (σc v) then
          Mettapedia.OSLF.Binding.bind (leftInverse (places w h).some.spine) (places w h).some.part
        else if h' : ∃ v, keySource v ∉ hoEquationKeys (eraseStore keySource store) ∧
            ∃ π : Ren tcalcSignature (answer w).1 (source v).1, (∀ x, Function.Injective (π x)) ∧
              (∀ x (y : Var (source v).1 x), ∃ z, π x z = y) ∧
              σc v = rename (S := signature tcalcSignature answer) π (generator answer w) then
          Mettapedia.OSLF.Binding.bind (leftInverse h'.choose_spec.2.choose) (f h'.choose)
        else .op (.inl (.code 0)) .nil := ⟨_, rfl⟩
    have components : ∀ v, f v = instantiate residual (σc v) := by
      intro v
      by_cases member : keySource v ∈ hoEquationKeys (eraseStore keySource store)
      · apply erase_jointly_injective
        intro κ
        obtain ⟨δ, factors⟩ := through κ
        rw [factors v member]
        symm
        apply erase_instantiate_of_stands residual δ (σc v)
        intro w inside
        have h : ∃ v, keySource v ∈ hoEquationKeys (eraseStore keySource store) ∧
            PatternOccurs w (σc v) := occurs v member w inside
        have value : residual w = Mettapedia.OSLF.Binding.bind
            (leftInverse (places w h).some.spine) (places w h).some.part := by
          rw [residualIs]
          simp only
          rw [dite_eq_left h]
        rw [value]
        intro Γ' args
        exact stands_of_occurrence κ keyAns w (places w h).some.spine (places w h).some.injective
          (places w h).some.part δ ((places w h).some.reads κ δ (factors _ h.choose_spec.1).symm)
          args
      · obtain ⟨w, π, injective', onto, shape, unique⟩ := untouched v member
        have notKey : ¬ ∃ v', keySource v' ∈ hoEquationKeys (eraseStore keySource store) ∧
            PatternOccurs w (σc v') := by
          rintro ⟨v', member', inside⟩
          exact unique v' (fun same => member (same ▸ member'))
            (support_of_patternOccurs w (σc v') inside)
        have h' : ∃ v', keySource v' ∉ hoEquationKeys (eraseStore keySource store) ∧
            ∃ π : Ren tcalcSignature (answer w).1 (source v').1, (∀ x, Function.Injective (π x)) ∧
              (∀ x (y : Var (source v').1 x), ∃ z, π x z = y) ∧
              σc v' = rename (S := signature tcalcSignature answer) π (generator answer w) :=
          ⟨v, member, π, injective', onto, shape⟩
        have chosen : h'.choose = v := by
          by_contra different
          have inside : w ∈ support (σc h'.choose) := by
            rw [h'.choose_spec.2.choose_spec.2.2, support_rename, support_generator]
            exact List.mem_singleton_self w
          exact unique _ different inside
        have value : residual w = Mettapedia.OSLF.Binding.bind
            (leftInverse h'.choose_spec.2.choose) (f h'.choose) := by
          rw [residualIs]
          simp only
          rw [dite_eq_right notKey, dite_eq_left h']
        rw [← chosen, h'.choose_spec.2.choose_spec.2.2, ContextualFamily.instantiate_rename,
          ContextualFamily.instantiate_generator, value,
          rename_leftInverse h'.choose_spec.2.choose_spec.1 h'.choose_spec.2.choose_spec.2.1]
    exact ⟨residual, fun t =>
      (factor_observation f σc residual components t).trans
        (instantiateObservation_comp σc residual t)⟩

end Principal

#print axioms leftInverse_spine
#print axioms rename_leftInverse
#print axioms stands_of_spine
#print axioms stands_of_occurrence
#print axioms occurrence_of_pattern
#print axioms factor_value
#print axioms principal_of_generalOK
#print axioms hoSW_metaApp
#print axioms stands_of_value
#print axioms stands_of_unknown
#print axioms erase_instantiate_of_stands
#print axioms eraseArgs_selfArgs
#print axioms erase_eq_lam
#print axioms erase_eq_symbol
#print axioms erase_eq_apply
#print axioms erase_jointly_injective

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
