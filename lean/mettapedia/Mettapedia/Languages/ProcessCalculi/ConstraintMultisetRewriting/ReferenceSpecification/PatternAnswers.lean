module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.Principal
public import Mettapedia.OSLF.Syntax.ContextualSupportSubstitution

/-!
# The solver's checked solution is the calculus's principal answer

The reference specification asks a firing for a most general solution through its check
(`TCalcSpec.HigherOrder.hoGeneralOK`): the check solves the firing's equations with its own pattern
unifier (`hoPatUnify`) and verifies that the solver's solution renames onto the unifier's answer.
`principal_of_generalOK` showed that a reading of the solver's solution as a contextual assignment
is then a principal answer, when the reading meets three conditions. This file proves that the
solver's solution always has such a reading, on equations between closed erased terms, when the
solution solves them and no generative name carries a scope level (`principal_of_solution`).

* **The unifier's answers are erasures** (`hoPatUnify_reads`). Each binding the pattern unifier
  makes is the η-long erasure of a term in the parameters of the metavariable it binds, and that
  term mentions only metavariables of the equations that the unifier leaves unbound. Each step of
  the unifier keeps this:
  - the pattern step takes the other side's variables back to the parameters, a substitution of
    variables for variables (`patStep_reads`);
  - writing a binding into the remaining equations and bindings is the calculus's instantiation
    (`substSide_reads`);
  - taking apart two binders, or two applications of one symbol, gives erased equations again
    (`rigidParts_read`).
* **The solver's solution through the renaming the check verifies.** On a metavariable of the
  equations that the unifier leaves unbound, the solver's value is an unknown
  (`hoRenameKeys_eq_termOfKey`); on a bound one it has a binder for each parameter
  (`hoRenameKeys_eq_lams`).
* **The solver's solution factors through the unifier's answer.** The solver's solution is not
  η-long where it leaves an applied metavariable standing for an unknown. Its η-expansion there
  (`etaExpand`) writes out every erased term alike (`hoSW_erase_congr`) and is η-long, so the
  unifier's law that every solution factors through its answer (`hoPatUnify_binds`) applies.

The reading is the unifier's answer read back (`principal_of_solution`): each bound metavariable
goes to its read-back value and every other metavariable to itself. The solver's unknowns stand
for it (`Stands`), with each unbound metavariable read as the unknown the solver leaves it standing
for (`answerKey`), and it is a principal answer at `Frames.contextual`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open TCalcSpec.HigherOrder

/-! ## Renaming unknowns -/

/-- A term whose unknowns renamed give an unknown is an unknown, which the renaming takes there. -/
theorem hoRenameKeys_eq_termOfKey {ρ : TCalcSpec.VarKey → Option TCalcSpec.VarKey} {t : Raw}
    {k : TCalcSpec.VarKey} (same : hoRenameKeys ρ t = hoTermOfKey k) :
    ∃ k', t = hoTermOfKey k' ∧ (ρ k').getD k' = k := by
  cases t with
  | var i =>
      refine ⟨.vFrame i, rfl, ?_⟩
      exact hoTermOfKey_injective ((hoRenameKeys_termOfKey ρ (.vFrame i)).symm.trans same)
  | loc i =>
      refine ⟨.vLocal i, rfl, ?_⟩
      exact hoTermOfKey_injective ((hoRenameKeys_termOfKey ρ (.vLocal i)).symm.trans same)
  | lam _ => cases k <;> simp [hoRenameKeys, hoTermOfKey] at same
  | app _ _ => cases k <;> simp [hoRenameKeys, hoTermOfKey] at same
  | bvar _ => cases k <;> simp [hoRenameKeys, hoTermOfKey] at same
  | code _ => cases k <;> simp [hoRenameKeys, hoTermOfKey] at same
  | str _ => cases k <;> simp [hoRenameKeys, hoTermOfKey] at same
  | name _ => cases k <;> simp [hoRenameKeys, hoTermOfKey] at same
  | fresh _ => cases k <;> simp [hoRenameKeys, hoTermOfKey] at same

/-- A term whose unknowns renamed have `n` binders written out has them itself, around a body
whose unknowns renamed are the other body. -/
theorem hoRenameKeys_eq_lams {ρ : TCalcSpec.VarKey → Option TCalcSpec.VarKey} :
    ∀ (n : Nat) {t b : Raw}, hoRenameKeys ρ t = hoLams n b →
      ∃ b', t = hoLams n b' ∧ hoRenameKeys ρ b' = b
  | 0, t, _, same => ⟨t, rfl, same⟩
  | n + 1, t, b, same => by
      cases t with
      | lam t' =>
          have inner : hoRenameKeys ρ t' = hoLams n b := by
            simpa [hoRenameKeys, hoLams] using same
          obtain ⟨b', rfl, renamed⟩ := hoRenameKeys_eq_lams n inner
          exact ⟨b', rfl, renamed⟩
      | var i =>
          cases known : ρ (.vFrame i) with
          | none => simp [hoRenameKeys, known, hoLams] at same
          | some k => cases k <;> simp [hoRenameKeys, known, hoLams, hoTermOfKey] at same
      | loc i =>
          cases known : ρ (.vLocal i) with
          | none => simp [hoRenameKeys, known, hoLams] at same
          | some k => cases k <;> simp [hoRenameKeys, known, hoLams, hoTermOfKey] at same
      | app _ _ => simp [hoRenameKeys, hoLams] at same
      | bvar _ => simp [hoRenameKeys, hoLams] at same
      | code _ => simp [hoRenameKeys, hoLams] at same
      | str _ => simp [hoRenameKeys, hoLams] at same
      | name _ => simp [hoRenameKeys, hoLams] at same
      | fresh _ => simp [hoRenameKeys, hoLams] at same

/-- A term whose unknowns renamed give a bound variable is that bound variable. -/
theorem hoRenameKeys_eq_bvar {ρ : TCalcSpec.VarKey → Option TCalcSpec.VarKey} :
    ∀ {t : Raw} {i : Nat}, hoRenameKeys ρ t = .bvar i → t = .bvar i
  | .bvar _, _, same => by simpa [hoRenameKeys] using same
  | .var j, _, same => by
      cases known : ρ (.vFrame j) with
      | none => simp [hoRenameKeys, known] at same
      | some k => cases k <;> simp [hoRenameKeys, known, hoTermOfKey] at same
  | .loc j, _, same => by
      cases known : ρ (.vLocal j) with
      | none => simp [hoRenameKeys, known] at same
      | some k => cases k <;> simp [hoRenameKeys, known, hoTermOfKey] at same
  | .lam _, _, same | .app _ _, _, same | .code _, _, same | .str _, _, same | .name _, _, same
  | .fresh _, _, same => by simp [hoRenameKeys] at same

mutual
/-- **Renaming unknowns makes no bound variable the head of an application.** -/
theorem hoNoBVarHead_renameKeys (ρ : TCalcSpec.VarKey → Option TCalcSpec.VarKey) :
    ∀ t : Raw, hoNoBVarHead (hoRenameKeys ρ t) = hoNoBVarHead t
  | .lam b => by simp only [hoRenameKeys, hoNoBVarHead]; exact hoNoBVarHead_renameKeys ρ b
  | .app f args => by
      have inner := hoNoBVarHeadList_renameKeys ρ args
      simp only [hoRenameKeys, hoNoBVarHead, inner]
      congr 1
      by_cases isApply : f = "@apply"
      · simp only [isApply, ↓reduceIte]
        split
        · next renamed =>
            -- the renamed arguments start with a bound variable and one more: so do the arguments
            rcases args with _ | ⟨a, _ | ⟨b, more⟩⟩
            · simp [hoRenameKeysList] at renamed
            · simp [hoRenameKeysList] at renamed
            · simp only [hoRenameKeysList, List.cons.injEq] at renamed
              rw [hoRenameKeys_eq_bvar renamed.1]
        · next other =>
            -- otherwise neither do the arguments
            split
            · exact (other _ _ _ rfl).elim
            · rfl
      · simp only [isApply, ↓reduceIte]
  | .var j => by
      cases known : ρ (.vFrame j) with
      | none => simp [hoRenameKeys, known, hoNoBVarHead]
      | some k => cases k <;> simp [hoRenameKeys, known, hoTermOfKey, hoNoBVarHead]
  | .loc j => by
      cases known : ρ (.vLocal j) with
      | none => simp [hoRenameKeys, known, hoNoBVarHead]
      | some k => cases k <;> simp [hoRenameKeys, known, hoTermOfKey, hoNoBVarHead]
  | .bvar _ | .code _ | .str _ | .name _ | .fresh _ => rfl

theorem hoNoBVarHeadList_renameKeys (ρ : TCalcSpec.VarKey → Option TCalcSpec.VarKey) :
    ∀ ts : List Raw, hoNoBVarHeadList (hoRenameKeysList ρ ts) = hoNoBVarHeadList ts
  | [] => rfl
  | t :: ts => by
      simp only [hoRenameKeysList, hoNoBVarHeadList]
      rw [hoNoBVarHead_renameKeys ρ t, hoNoBVarHeadList_renameKeys ρ ts]
end

/-- A value with `n` binders, `n` positive, is a value the solution gives, not the unknown itself. -/
theorem some_of_value_lams {τ : HOSolution} {k : TCalcSpec.VarKey} {n : Nat} {b : Raw}
    (positive : 0 < n) (value : hoValue τ k = hoLams n b) : τ k = some (hoLams n b) := by
  unfold hoValue at value
  cases known : τ k with
  | none =>
      rw [known] at value
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      cases k <;> simp [hoTermOfKey, hoLams] at value
  | some v =>
      rw [known] at value
      simp only [Option.getD_some] at value
      rw [value]

/-! ## Bindings looked up -/

theorem lookupVar_none {k : TCalcSpec.VarKey} : ∀ {μ : List (TCalcSpec.VarKey × Raw)},
    k ∉ μ.map Prod.fst → TCalcSpec.lookupVar k μ = none
  | [], _ => rfl
  | (k', _) :: rest, absent => by
      simp only [List.map_cons, List.mem_cons, not_or] at absent
      simp only [TCalcSpec.lookupVar]
      rw [ite_eq_right (by simpa using absent.1)]
      exact lookupVar_none absent.2

theorem lookupVar_some {k : TCalcSpec.VarKey} : ∀ {μ : List (TCalcSpec.VarKey × Raw)},
    k ∈ μ.map Prod.fst → ∃ v, TCalcSpec.lookupVar k μ = some v
  | [], present => by simp at present
  | (k', v) :: rest, present => by
      simp only [TCalcSpec.lookupVar]
      by_cases same : k = k'
      · subst same
        exact ⟨v, by simp⟩
      · rw [ite_eq_right (by simpa using same)]
        simp only [List.map_cons, List.mem_cons] at present
        exact lookupVar_some (present.resolve_left same)

/-! ## The unknowns of an erased term are its metavariables' -/

mutual
theorem mem_hoKeys : ∀ (t : Raw) (acc : List TCalcSpec.VarKey) (k : TCalcSpec.VarKey),
    k ∈ hoKeys t acc ↔ k ∈ hoKeys t [] ∨ k ∈ acc
  | .var _, _, _ => by simp [hoKeys]
  | .loc _, _, _ => by simp [hoKeys]
  | .lam b, acc, k => by simpa only [hoKeys] using mem_hoKeys b acc k
  | .app _ args, acc, k => by
      simp only [hoKeys]
      rw [mem_hoKeysList args acc k, mem_hoKeysList args [] k]
      simp
  | .bvar _, _, _ | .code _, _, _ | .str _, _, _ | .name _, _, _ | .fresh _, _, _ => by
      simp [hoKeys]

theorem mem_hoKeysList : ∀ (ts : List Raw) (acc : List TCalcSpec.VarKey) (k : TCalcSpec.VarKey),
    k ∈ hoKeysList ts acc ↔ (∃ t ∈ ts, k ∈ hoKeys t []) ∨ k ∈ acc
  | [], _, _ => by simp [hoKeysList]
  | t :: ts, acc, k => by
      simp only [hoKeysList]
      rw [mem_hoKeysList ts (hoKeys t acc) k, mem_hoKeys t acc k]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (found | found | found)
        exacts [Or.inl (Or.inr found), Or.inl (Or.inl found), Or.inr found]
      · rintro ((found | found) | found)
        exacts [Or.inr (Or.inl found), Or.inl found, Or.inr (Or.inr found)]
end

theorem mem_hoKeys_termOfKey (k k' : TCalcSpec.VarKey) : k' ∈ hoKeys (hoTermOfKey k) [] ↔ k' = k := by
  cases k <;> simp [hoTermOfKey, hoKeys]

theorem mem_hoKeys_metaApp (k k' : TCalcSpec.VarKey) : ∀ L : List Raw,
    k' ∈ hoKeys (metaApp k L) [] ↔ k' = k ∨ ∃ t ∈ L, k' ∈ hoKeys t []
  | [] => by
      show k' ∈ hoKeys (hoTermOfKey k) [] ↔ _
      rw [mem_hoKeys_termOfKey]
      simp
  | a :: as => by
      show k' ∈ hoKeysList (hoTermOfKey k :: (a :: as).reverse) [] ↔ _
      rw [mem_hoKeysList]
      have reversed : (∃ t ∈ (a :: as).reverse, k' ∈ hoKeys t []) ↔
          ∃ t ∈ a :: as, k' ∈ hoKeys t [] := by
        simp only [List.mem_reverse]
      constructor
      · rintro (⟨t, inside, found⟩ | impossible)
        · rcases List.mem_cons.mp inside with rfl | later
          · exact Or.inl ((mem_hoKeys_termOfKey k k').mp found)
          · exact Or.inr (reversed.mp ⟨t, later, found⟩)
        · simp at impossible
      · rintro (rfl | found)
        · exact Or.inl ⟨_, List.mem_cons_self .., (mem_hoKeys_termOfKey _ _).mpr rfl⟩
        · obtain ⟨t, inside, found⟩ := reversed.mpr found
          exact Or.inl ⟨t, List.mem_cons_of_mem _ inside, found⟩

theorem mem_foldl_hoKeys : ∀ (eqs : List (Raw × Raw)) (acc : List TCalcSpec.VarKey)
    (k : TCalcSpec.VarKey),
    k ∈ eqs.foldl (fun acc p => hoKeys p.2 (hoKeys p.1 acc)) acc ↔
      (∃ p ∈ eqs, k ∈ hoKeys p.1 [] ∨ k ∈ hoKeys p.2 []) ∨ k ∈ acc
  | [], _, _ => by simp
  | p :: eqs, acc, k => by
      simp only [List.foldl_cons]
      rw [mem_foldl_hoKeys eqs _ k, mem_hoKeys p.2 _ k, mem_hoKeys p.1 acc k]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (found | found | found | found)
        exacts [Or.inl (Or.inr found), Or.inl (Or.inl (Or.inr found)),
          Or.inl (Or.inl (Or.inl found)), Or.inr found]
      · rintro (((found | found) | found) | found)
        exacts [Or.inr (Or.inr (Or.inl found)), Or.inr (Or.inl found), Or.inl found,
          Or.inr (Or.inr (Or.inr found))]

section Keys

variable {V : Type} {decl : V → MetaArity tcalcSignature} (key : V → TCalcSpec.VarKey)

mutual
/-- **The unknowns of an erased term are the unknowns of its metavariables.** -/
theorem mem_hoKeys_erase : ∀ {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s) (k : TCalcSpec.VarKey),
    k ∈ hoKeys (erase key t) [] ↔ ∃ v ∈ support t, key v = k
  | _, _, .var _, _ => by simp [erase, hoKeys, support]
  | _, _, .op (.inl (.app _ _)) args, k => by
      have inner := mem_hoKeys_eraseArgs args k
      show k ∈ hoKeysList (eraseArgs key args) [] ↔ ∃ v ∈ supportArgs args, key v = k
      rw [mem_hoKeysList, ← inner]
      simp
  | _, _, .op (.inl .lam) (.cons body .nil), k => by
      have inner := mem_hoKeys_erase body k
      show k ∈ hoKeys (erase key body) [] ↔ ∃ v ∈ support body ++ [], key v = k
      rw [List.append_nil]
      exact inner
  | _, _, .op (.inl (.code _)) .nil, _ | _, _, .op (.inl (.str _)) .nil, _
  | _, _, .op (.inl (.name _)) .nil, _ | _, _, .op (.inl (.fresh _)) .nil, _ => by
      simp [erase, hoKeys, support, supportArgs]
  | _, _, .op (.inr (.mk v)) args, k => by
      have inner := mem_hoKeys_eraseArgs args k
      show k ∈ hoKeys (metaApp (key v) (eraseArgs key args)) [] ↔
        ∃ u ∈ v :: supportArgs args, key u = k
      rw [mem_hoKeys_metaApp, inner]
      simp [eq_comm]

theorem mem_hoKeys_eraseArgs : ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
    (args : Args (signature tcalcSignature decl) as Γ) (k : TCalcSpec.VarKey),
    (∃ t ∈ eraseArgs key args, k ∈ hoKeys t []) ↔ ∃ v ∈ supportArgs args, key v = k
  | _, _, .nil, _ => by simp [eraseArgs, supportArgs]
  | _, _, .cons head tail, k => by
      have first := mem_hoKeys_erase head k
      have rest := mem_hoKeys_eraseArgs tail k
      simp only [eraseArgs, supportArgs, List.mem_cons, List.mem_append, or_and_right, exists_or,
        exists_eq_left]
      rw [first, rest]
end

/-- The unknowns of a store's erased equations are the unknowns of the metavariables in it. -/
theorem mem_equationKeys (store : List (Term (signature tcalcSignature decl) [] () ×
      Term (signature tcalcSignature decl) [] ())) (k : TCalcSpec.VarKey) :
    k ∈ hoEquationKeys (eraseStore key store) ↔
      ∃ e ∈ store, ∃ v, (v ∈ support e.1 ∨ v ∈ support e.2) ∧ key v = k := by
  unfold hoEquationKeys eraseStore
  rw [mem_foldl_hoKeys]
  simp only [List.mem_map, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p, ⟨e, inside, rfl⟩, found⟩
    refine ⟨e, inside, ?_⟩
    rcases found with found | found
    · obtain ⟨v, occurs, same⟩ := (mem_hoKeys_erase key e.1 k).mp found
      exact ⟨v, Or.inl occurs, same⟩
    · obtain ⟨v, occurs, same⟩ := (mem_hoKeys_erase key e.2 k).mp found
      exact ⟨v, Or.inr occurs, same⟩
  · rintro ⟨e, inside, v, occurs, same⟩
    refine ⟨_, ⟨e, inside, rfl⟩, ?_⟩
    rcases occurs with occurs | occurs
    · exact Or.inl ((mem_hoKeys_erase key e.1 k).mpr ⟨v, occurs, same⟩)
    · exact Or.inr ((mem_hoKeys_erase key e.2 k).mpr ⟨v, occurs, same⟩)

end Keys

/-! ## Erasure is one to one where the key map is -/

section InjectiveOn

variable {V : Type} {decl : V → MetaArity tcalcSignature} (key : V → TCalcSpec.VarKey)

theorem mem_support_op_of_args : ∀ {Γ : Ctx tcalcSignature} {s : Unit}
    (o : (signature tcalcSignature decl).Op s)
    (args : Args (signature tcalcSignature decl) ((signature tcalcSignature decl).arity o) Γ)
    {m : V}, m ∈ supportArgs args → m ∈ support (Term.op o args)
  | _, _, .inl _, _, _, inside => inside
  | _, _, .inr (.mk _), _, _, inside => List.mem_cons_of_mem _ inside

theorem key_mem_support_op : ∀ {Γ : Ctx tcalcSignature} {s : Unit} (m : Operator decl s)
    (args : Args (signature tcalcSignature decl)
      ((signature tcalcSignature decl).arity (Sum.inr m)) Γ),
    m.key ∈ support (Term.op (S := signature tcalcSignature decl) (Sum.inr m) args)
  | _, _, .mk _, _ => List.mem_cons_self ..

mutual
/-- **Erasure is one to one on two terms** whose metavariables the key map tells apart. -/
theorem erase_injective_on :
    ∀ {Γ : Ctx tcalcSignature} {s : Unit} (t u : Term (signature tcalcSignature decl) Γ s),
      (∀ m ∈ support t, ∀ m' ∈ support u, key m = key m' → m = m') →
        erase key t = erase key u → t = u
  | _, _, .var v, .var w, _, same => by
      have indices : varIndex v = varIndex w := by
        simpa only [erase, TCalcSpec.Term.bvar.injEq] using same
      rw [varIndex_injective indices]
  | _, _, .var _, .op o _, _, same => by
      rw [erase_op] at same
      exact absurd same.symm (opRaw_ne_bvar key o _ _)
  | _, _, .op o _, .var _, _, same => by
      rw [erase_op] at same
      exact absurd same (opRaw_ne_bvar key o _ _)
  | _, _, .op o args, .op o' args', separate, same => by
      rw [erase_op, erase_op] at same
      have heads : ∀ m m' : Operator decl _, o = .inr m → o' = .inr m' →
          key m.key = key m'.key → m = m' := by
        intro m m' first second keys
        subst first second
        exact Operator.key_injective
          (separate _ (key_mem_support_op m args) _ (key_mem_support_op m' args') keys)
      obtain ⟨rfl, erased⟩ := opRaw_injective_of key o o' _ _ (eraseArgs_length key args)
        (eraseArgs_length key args') heads same
      rw [eraseArgs_injective_on args args'
        (fun m inside m' inside' => separate m (mem_support_op_of_args o args inside) m'
          (mem_support_op_of_args o args' inside')) erased]

theorem eraseArgs_injective_on :
    ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
      (args args' : Args (signature tcalcSignature decl) as Γ),
      (∀ m ∈ supportArgs args, ∀ m' ∈ supportArgs args', key m = key m' → m = m') →
        eraseArgs key args = eraseArgs key args' → args = args'
  | _, _, .nil, .nil, _, _ => rfl
  | _, _, .cons head tail, .cons head' tail', separate, same => by
      simp only [eraseArgs, List.cons.injEq] at same
      rw [erase_injective_on head head' (fun m inside m' inside' =>
          separate m (List.mem_append_left _ inside) m' (List.mem_append_left _ inside')) same.1,
        eraseArgs_injective_on tail tail' (fun m inside m' inside' =>
          separate m (List.mem_append_right _ inside) m' (List.mem_append_right _ inside')) same.2]
end

end InjectiveOn

/-! ## Reading erasures back -/

section ReadBack

variable {V : Type} {decl : V → MetaArity tcalcSignature} (key : V → TCalcSpec.VarKey)

/-- An unknown that is an erasure is the erasure of a metavariable without arguments. -/
theorem erase_eq_termOfKey {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s) {k : TCalcSpec.VarKey}
    (same : erase key t = hoTermOfKey k) :
    ∃ (v : V) (args : Args (signature tcalcSignature decl) ((decl v).1.map fun b => ([], b)) Γ),
      t = .op (.inr (.mk v)) args ∧ key v = k ∧ eraseArgs key args = [] := by
  match t, same with
  | .op (.inr (.mk v)) args, same =>
      rw [show erase key (.op (.inr (.mk v)) args : Term (signature tcalcSignature decl) Γ _) =
        metaApp (key v) (eraseArgs key args) from rfl] at same
      cases arguments : eraseArgs key args with
      | nil =>
          rw [arguments] at same
          exact ⟨v, args, rfl, hoTermOfKey_injective same, arguments⟩
      | cons _ _ =>
          rw [arguments] at same
          cases k <;> simp [metaApp, hoTermOfKey] at same
  | .var _, same => cases k <;> simp [erase, hoTermOfKey] at same
  | .op (.inl (.app _ _)) _, same => cases k <;> simp [erase, hoTermOfKey] at same
  | .op (.inl .lam) (.cons body .nil), same =>
      have binder : erase key (.op (.inl .lam) (.cons body .nil) :
          Term (signature tcalcSignature decl) Γ s) = .lam (erase key body) := rfl
      rw [binder] at same
      cases k <;> cases same
  | .op (.inl (.code _)) _, same => cases k <;> simp [erase, hoTermOfKey] at same
  | .op (.inl (.str _)) _, same => cases k <;> simp [erase, hoTermOfKey] at same
  | .op (.inl (.name _)) _, same => cases k <;> simp [erase, hoTermOfKey] at same
  | .op (.inl (.fresh _)) _, same => cases k <;> simp [erase, hoTermOfKey] at same

/-- A pattern that is an erasure is the erasure of a metavariable applied: the pattern's
arguments are its erased arguments, in the specification's order. -/
theorem erase_eq_patTerm {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s) {x : TCalcSpec.VarKey} {ys : List Raw}
    (same : erase key t = hoPatTerm x ys) :
    ∃ (v : V) (args : Args (signature tcalcSignature decl) ((decl v).1.map fun b => ([], b)) Γ),
      t = .op (.inr (.mk v)) args ∧ key v = x ∧ (eraseArgs key args).reverse = ys := by
  by_cases empty : ys = []
  · subst empty
    obtain ⟨v, args, rfl, isKey, none⟩ :=
      erase_eq_termOfKey key t (by simpa [hoPatTerm] using same)
    exact ⟨v, args, rfl, isKey, by rw [none]; rfl⟩
  · have applied : erase key t = .app "@apply" (hoTermOfKey x :: ys) := by
      simpa [hoPatTerm, empty] using same
    obtain ⟨v, args, rfl, head, reversed⟩ := erase_eq_apply key t applied
    exact ⟨v, args, rfl, (hoTermOfKey_injective head).symm, reversed⟩

/-- An application that is an erasure and applies no unknown is the erasure of a symbol
applied. -/
theorem erase_eq_rigid_app {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s) {f : String} {L : List Raw}
    (same : erase key t = .app f L) (rigid : hoFlexSide (.app f L) = false) :
    ∃ (g : Symbol) (n : Nat)
      (args : Args (signature tcalcSignature decl) (List.replicate n ([], ())) Γ),
      t = .op (.inl (.app g n)) args ∧ g.1 = f ∧ eraseArgs key args = L := by
  match t, same with
  | .op (.inl (.app g n)) args, same =>
      have parts := TCalcSpec.Term.app.inj same
      exact ⟨g, n, args, rfl, parts.1, parts.2⟩
  | .op (.inr (.mk v)) args, same =>
      rw [show erase key (.op (.inr (.mk v)) args : Term (signature tcalcSignature decl) Γ _) =
        metaApp (key v) (eraseArgs key args) from rfl] at same
      cases arguments : eraseArgs key args with
      | nil =>
          rw [arguments] at same
          exact absurd same (hoTermOfKey_ne_app _ _ _)
      | cons a rest =>
          rw [arguments] at same
          obtain ⟨r, rr, split⟩ := reverse_split a rest
          simp only [metaApp] at same
          rw [split] at same
          obtain ⟨rfl, rfl⟩ := TCalcSpec.Term.app.inj same
          cases known : key v <;> simp [hoFlexSide, hoTermOfKey, hoKeyOf, known] at rigid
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

/-- Each erased argument of an operator binding nothing is the erasure of a term of the context,
whose metavariables are the arguments'. -/
theorem mem_eraseArgs_read : ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
    (args : Args (signature tcalcSignature decl) as Γ), BinderFree as →
    ∀ e ∈ eraseArgs key args, ∃ t : Term (signature tcalcSignature decl) Γ (),
      erase key t = e ∧ ∀ u ∈ support t, u ∈ supportArgs args
  | _, _, .nil, _, e, member => by simp [eraseArgs] at member
  | _, _, .cons (bs := []) head tail, free, e, member => by
      simp only [eraseArgs, List.mem_cons] at member
      rcases member with same | later
      · exact ⟨head, same.symm, fun u inside => List.mem_append_left _ inside⟩
      · obtain ⟨t, same, inside⟩ := mem_eraseArgs_read tail (binderFree_tail free) e later
        exact ⟨t, same, fun u m => List.mem_append_right _ (inside u m)⟩
  | _, _, .cons (bs := _ :: _) _ _, free, _, _ =>
      absurd (free _ (List.mem_cons_self ..)) (List.cons_ne_nil _ _)

end ReadBack

/-! ## Taking variables back to parameters is substituting -/

theorem hoUpP_agrees {P : Nat → Option Nat} {G : Nat → Raw}
    (agrees : ∀ i j, P i = some j → G i = .bvar j) :
    ∀ i j, hoUpP P i = some j → hoUpS G i = .bvar j
  | 0, j, found => by
      simp only [hoUpP, Option.some.injEq] at found
      subst found
      rfl
  | i + 1, j, found => by
      simp only [hoUpP, Option.map_eq_some_iff] at found
      obtain ⟨j', inner, rfl⟩ := found
      simp [hoUpS, agrees i j' inner, hoRen]

mutual
/-- **Taking indices back is substituting.** Where `hoUnren` takes the indices of a term back by a
partial map and turns no name into an index, its result is the term with each index substituted
by any map that agrees with the partial one where that one is defined. -/
theorem hoUnren_eq_subst : ∀ (P N : Nat → Option Nat) (G : Nat → Raw) (x : TCalcSpec.VarKey),
    (∀ m, N m = none) → (∀ i j, P i = some j → G i = .bvar j) →
    ∀ (t r : Raw), hoUnren P N x t = some r → r = hoSubst G t
  | _, _, _, _, _, agrees, .bvar i, r, found => by
      simp only [hoUnren, Option.map_eq_some_iff] at found
      obtain ⟨j, inner, rfl⟩ := found
      simp [hoSubst, agrees i j inner]
  | _, _, _, _, noNames, _, .name m, r, found => by
      simp only [hoUnren, noNames m, Option.some.injEq] at found
      subst found
      rfl
  | P, N, G, x, noNames, agrees, .lam b, r, found => by
      simp only [hoUnren, Option.map_eq_some_iff] at found
      obtain ⟨b', inner, rfl⟩ := found
      simp only [hoSubst]
      rw [← hoUnren_eq_subst (hoUpP P) (fun m => (N m).map (· + 1)) (hoUpS G) x
        (fun m => by simp [noNames m]) (hoUpP_agrees agrees) b b' inner]
  | _, _, _, _, _, _, .var _, r, found => by
      simp only [hoUnren] at found
      split at found
      · cases found
      · simp only [Option.some.injEq] at found
        subst found
        rfl
  | _, _, _, _, _, _, .loc _, r, found => by
      simp only [hoUnren] at found
      split at found
      · cases found
      · simp only [Option.some.injEq] at found
        subst found
        rfl
  | P, N, G, x, noNames, agrees, .app _ args, r, found => by
      simp only [hoUnren, Option.map_eq_some_iff] at found
      obtain ⟨args', inner, rfl⟩ := found
      simp only [hoSubst]
      rw [hoUnrenList_eq_subst P N G x noNames agrees args args' inner]
  | _, _, _, _, _, _, .code _, r, found | _, _, _, _, _, _, .str _, r, found
  | _, _, _, _, _, _, .fresh _, r, found => by
      simp only [hoUnren, Option.some.injEq] at found
      subst found
      rfl

theorem hoUnrenList_eq_subst : ∀ (P N : Nat → Option Nat) (G : Nat → Raw) (x : TCalcSpec.VarKey),
    (∀ m, N m = none) → (∀ i j, P i = some j → G i = .bvar j) →
    ∀ (ts rs : List Raw), hoUnrenList P N x ts = some rs → rs = hoSubstList G ts
  | _, _, _, _, _, _, [], rs, found => by
      simp only [hoUnrenList, Option.some.injEq] at found
      subst found
      rfl
  | P, N, G, x, noNames, agrees, t :: ts, rs, found => by
      simp only [hoUnrenList] at found
      split at found
      · next t' ts' first rest =>
          simp only [Option.some.injEq] at found
          subst found
          simp only [hoSubstList]
          rw [← hoUnren_eq_subst P N G x noNames agrees t t' first,
            ← hoUnrenList_eq_subst P N G x noNames agrees ts ts' rest]
      · cases found
end

mutual
/-- **The occurs check.** Where `hoUnren` succeeds for the unknown `x`, `x` does not occur. -/
theorem hoUnren_absent : ∀ (P N : Nat → Option Nat) (x : TCalcSpec.VarKey) (t r : Raw),
    hoUnren P N x t = some r → x ∉ hoKeys t []
  | _, _, _, .var _, _, found => by
      simp only [hoUnren] at found
      split at found
      · cases found
      · next different =>
          simp only [hoKeys, List.mem_singleton]
          exact fun same => different same.symm
  | _, _, _, .loc _, _, found => by
      simp only [hoUnren] at found
      split at found
      · cases found
      · next different =>
          simp only [hoKeys, List.mem_singleton]
          exact fun same => different same.symm
  | P, N, x, .lam b, _, found => by
      simp only [hoUnren, Option.map_eq_some_iff] at found
      obtain ⟨b', inner, -⟩ := found
      simpa only [hoKeys] using hoUnren_absent (hoUpP P) (fun m => (N m).map (· + 1)) x b b' inner
  | P, N, x, .app _ args, _, found => by
      simp only [hoUnren, Option.map_eq_some_iff] at found
      obtain ⟨args', inner, -⟩ := found
      simp only [hoKeys]
      rw [mem_hoKeysList]
      simp only [List.not_mem_nil, or_false, not_exists, not_and]
      exact hoUnrenList_absent P N x args args' inner
  | _, _, _, .bvar _, _, _ | _, _, _, .code _, _, _ | _, _, _, .str _, _, _
  | _, _, _, .name _, _, _ | _, _, _, .fresh _, _, _ => by simp [hoKeys]

theorem hoUnrenList_absent : ∀ (P N : Nat → Option Nat) (x : TCalcSpec.VarKey) (ts rs : List Raw),
    hoUnrenList P N x ts = some rs → ∀ t ∈ ts, x ∉ hoKeys t []
  | _, _, _, [], _, _, _, inside => by simp at inside
  | P, N, x, t :: ts, rs, found, t', inside => by
      simp only [hoUnrenList] at found
      split at found
      · next t'' ts'' first rest =>
          rcases List.mem_cons.mp inside with same | later
          · rw [same]
            exact hoUnren_absent P N x t t'' first
          · exact hoUnrenList_absent P N x ts ts'' rest t' later
      · cases found
end

/-- Below `d` binders, an index the spine's way back places points at a binder of the value. -/
theorem hoSpineInv_lt {d i j : Nat} {ys : List Raw} (inside : i < d)
    (found : hoSpineInv d ys i = some j) : j < ys.length := by
  unfold hoSpineInv at found
  rw [ite_eq_left inside, Option.map_eq_some_iff] at found
  obtain ⟨pos, position, rfl⟩ := found
  have := (hoFindIdx_spec _ _ _ position).1
  omega

/-- A spine of variables places no name. -/
theorem hoNameInv_bvars {ys : List Raw} (bvars : ∀ a ∈ ys, ∃ y, a = .bvar y) (m : Nat) :
    hoNameInv ys m = none := by
  unfold hoNameInv
  cases found : hoFindIdx (.name m) ys with
  | none => rfl
  | some pos =>
      obtain ⟨inside, atPosition⟩ := hoFindIdx_spec _ _ _ found
      have member : ys.getD pos (.bvar 0) ∈ ys := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]
        exact List.getElem_mem inside
      rw [atPosition] at member
      obtain ⟨y, same⟩ := bvars _ member
      cases same

/-- Without scope levels the arguments of a pattern are bound variables. -/
theorem patArgs_bvars {lv : HOScope} (unleveled : ∀ m, lv.name m = 0) {d : Nat}
    {x : TCalcSpec.VarKey} {ys : List Raw} (pattern : HOPatArgs lv d x ys) :
    ∀ a ∈ ys, ∃ y, a = .bvar y := by
  intro a member
  rcases pattern.2 a member with ⟨y, rfl, -⟩ | ⟨m, rfl, above⟩
  · exact ⟨y, rfl⟩
  · rw [unleveled m] at above
    exact absurd above (Nat.not_lt_zero _)

/-! ## The pattern step reads back -/

section PatternStep

variable {V : Type} {source : V → MetaArity tcalcSignature} (keySource : V → TCalcSpec.VarKey)

/-- The raw map that takes a pattern's variables back to the parameters of its value, as the
pattern step does; an index it places nowhere goes to the literal `0`, which a successful step
never meets. -/
def spineBackRaw (d : Nat) (ys : List Raw) (i : Nat) : Raw :=
  match hoSpineInv d ys i with
  | some j => .bvar j
  | none => .code 0

/-- The substitution that takes a pattern's variables back to the parameters: a variable of the
spine goes to the parameter at its place, every other variable to the literal `0`. -/
def spineBack (d : Nat) (ys : List Raw) {Γ : Ctx tcalcSignature} (Δ : Ctx tcalcSignature) :
    Sub (signature tcalcSignature source) Γ Δ := fun _ y =>
  match hoSpineInv d ys (varIndex y) with
  | some j =>
      if inside : j < Δ.length then
        .var ((varsOf Δ)[j]'(by rw [varsOf_length]; exact inside))
      else .op (.inl (.code 0)) .nil
  | none => .op (.inl (.code 0)) .nil

theorem spineBack_agrees (d : Nat) (ys : List Raw) {Γ Δ : Ctx tcalcSignature}
    (depth : Γ.length = d) (counted : ys.length = Δ.length) :
    ∀ (s : Unit) (y : Var Γ s), spineBackRaw d ys (varIndex y) =
      erase keySource (spineBack (source := source) d ys Δ s y) := by
  intro s y
  unfold spineBackRaw spineBack
  cases found : hoSpineInv d ys (varIndex y) with
  | none => rfl
  | some j =>
      have inside : j < Δ.length := by
        rw [← counted]
        exact hoSpineInv_lt (by rw [← depth]; exact varIndex_lt y) found
      simp only [inside, ↓reduceDIte]
      show TCalcSpec.Term.bvar j = .bvar (varIndex ((varsOf Δ)[j]'_))
      rw [varIndex_varsOf]

theorem support_spineBack (d : Nat) (ys : List Raw) {Γ Δ : Ctx tcalcSignature} (s : Unit)
    (y : Var Γ s) : support (spineBack (source := source) d ys Δ s y) = [] := by
  unfold spineBack
  split
  · split <;> rfl
  · rfl

/-- **The pattern step reads back.** Where one side of an erased equation below `Γ` is a pattern
for an unknown and the pattern step solves for that unknown against the other side, the unknown is
that of a metavariable of the pattern side. Its value is the η-long erasure of a term in that
metavariable's parameters: the other side with the pattern's variables taken back to the
parameters. That term mentions only metavariables of the other side, never the one solved for. -/
theorem patStep_reads {lv : HOScope} (unleveled : ∀ m, lv.name m = 0) {Γ : Ctx tcalcSignature}
    (a b : Term (signature tcalcSignature source) Γ ()) {x : TCalcSpec.VarKey} {ys : List Raw}
    {w : Raw} (side : hoPatSide lv Γ.length (erase keySource a) = some (x, ys))
    (step : hoPatTry lv Γ.length x ys (erase keySource b) = some (x, w)) :
    ∃ v ∈ support a, x = keySource v ∧
      ∃ r : Term (signature tcalcSignature source) (source v).1 (source v).2,
        w = hoLams (source v).1.length (erase keySource r) ∧
          ∀ u ∈ support r, u ∈ support b ∧ u ≠ v := by
  obtain ⟨shape, pattern⟩ := hoPatSide_spec side
  obtain ⟨v, args, rfl, isKey, reversed⟩ := erase_eq_patTerm keySource a shape
  have counted : ys.length = (source v).1.length := by
    rw [← reversed, List.length_reverse, eraseArgs_length, List.length_map]
  unfold hoPatTry at step
  split at step
  · next r₀ unrenamed =>
      split at step
      · simp only [Option.some.injEq, Prod.mk.injEq] at step
        obtain ⟨-, rfl⟩ := step
        have noNames : ∀ m, hoNameInv ys m = none :=
          hoNameInv_bvars (patArgs_bvars unleveled pattern)
        have asSubst := hoUnren_eq_subst _ _ (spineBackRaw Γ.length ys) x noNames
          (fun i j found => by simp [spineBackRaw, found]) _ _ unrenamed
        rw [← erase_bind keySource (spineBack (source := source) Γ.length ys (source v).1)
          (spineBackRaw Γ.length ys) (spineBack_agrees keySource Γ.length ys rfl counted) b]
          at asSubst
        refine ⟨v, List.mem_cons_self .., isKey.symm,
          Mettapedia.OSLF.Binding.bind (spineBack (source := source) Γ.length ys (source v).1) b,
          by rw [asSubst, counted], ?_⟩
        intro u inside
        have fromB : u ∈ support b :=
          bounded_bind (fun u => u ∈ support b) _ b (fun _ member => member)
            (fun s y u member => by rw [support_spineBack] at member; cases member) u inside
        refine ⟨fromB, ?_⟩
        rintro rfl
        exact hoUnren_absent _ _ x _ _ unrenamed
          ((mem_hoKeys_erase keySource b x).mpr ⟨u, fromB, isKey⟩)
      · cases step
  · cases step

end PatternStep

/-! ## Writing a binding in is instantiating -/

section Substitution

variable {V : Type} {source : V → MetaArity tcalcSignature} {keySource : V → TCalcSpec.VarKey}

open Classical in
/-- The assignment that gives `v` the value `r` and every other metavariable itself. -/
noncomputable def single (v : V)
    (r : Term (signature tcalcSignature source) (source v).1 (source v).2) :
    Assignment source source := fun u =>
  if same : u = v then same ▸ r else generator source u

theorem single_self (v : V) (r : Term (signature tcalcSignature source) (source v).1 (source v).2) :
    single v r v = r := by
  simp [single]

theorem single_other {v u : V} (r : Term (signature tcalcSignature source) (source v).1 (source v).2)
    (different : u ≠ v) : single v r u = generator source u := by
  simp [single, different]

/-- **Writing a binding into an erased term is instantiating.** Writing the value of `v`, the
η-long erasure of `r`, into the erasure of `t` is the erasure of `t` with `r` for `v`. -/
theorem substSide_reads (injective : Function.Injective keySource) {v : V}
    (r : Term (signature tcalcSignature source) (source v).1 (source v).2) {Γ : Ctx tcalcSignature}
    {s : Unit} (t : Term (signature tcalcSignature source) Γ s) :
    hoSW (hoSingle (keySource v) (hoLams (source v).1.length (erase keySource r))) Γ.length
      (erase keySource t) = erase keySource (instantiate (single v r) t) := by
  symm
  apply erase_instantiate_of_stands
  intro u _
  by_cases same : u = v
  · subst same
    rw [single_self]
    apply stands_of_value
    simp [hoValue, hoSingle]
  · rw [single_other r same]
    exact stands_of_unknown u (selfArgs (T := signature tcalcSignature source) (source u).1)
      (by simp [hoValue, hoSingle, injective.ne same]) (eraseArgs_selfArgs keySource (source u).1)

theorem hoSubstSide_eq {x : TCalcSpec.VarKey} {w : Raw} {d : Nat} {t t' : Raw}
    (substituted : hoSubstSide x w d t = some t') : t' = hoSW (hoSingle x w) d t := by
  unfold hoSubstSide at substituted
  split at substituted
  · exact (Option.some.inj substituted).symm
  · cases substituted

/-- Instantiating `v` by `r` keeps a term within a set of metavariables that holds `r`'s and the
term's other than `v`. -/
theorem bounded_single {v : V} (r : Term (signature tcalcSignature source) (source v).1 (source v).2)
    {before after : V → Prop} (boundR : Bounded after r) (widen : ∀ u, before u → u ≠ v → after u)
    {Γ : Ctx tcalcSignature} {s : Unit} (t : Term (signature tcalcSignature source) Γ s)
    (boundT : Bounded before t) : Bounded after (instantiate (single v r) t) := by
  apply bounded_instantiate after (single v r) t
  intro u inside
  by_cases same : u = v
  · subst same
    rw [single_self]
    exact boundR
  · rw [single_other r same]
    intro u' member
    rw [support_generator, List.mem_singleton] at member
    subst member
    exact widen _ (boundT _ inside) same

end Substitution

/-! ## The unifier's worklist, read as equations of the calculus -/

section Unifier

variable {V : Type} (source : V → MetaArity tcalcSignature) (keySource : V → TCalcSpec.VarKey)

/-- The metavariables of the equations that a list of bindings leaves unbound. -/
def Unbound (equational : V → Prop) (acc : List (TCalcSpec.VarKey × Raw)) (u : V) : Prop :=
  equational u ∧ keySource u ∉ acc.map Prod.fst

/-- An equation of the unifier's worklist below `e.1` binders, read as an equation of the
calculus between erased terms whose metavariables are among `allowed`. -/
def ReadEquation (allowed : V → Prop) (e : Nat × Raw × Raw) : Prop :=
  ∃ (Γ : Ctx tcalcSignature) (a b : Term (signature tcalcSignature source) Γ ()),
    Γ.length = e.1 ∧ erase keySource a = e.2.1 ∧ erase keySource b = e.2.2 ∧
      Bounded allowed a ∧ Bounded allowed b

/-- A binding of the unifier, read as the η-long erasure of a term in the parameters of the
metavariable it binds, a metavariable of the equations, the term's metavariables among
`allowed`. -/
def ReadBinding (equational allowed : V → Prop) (p : TCalcSpec.VarKey × Raw) : Prop :=
  ∃ v, p.1 = keySource v ∧ equational v ∧
    ∃ r : Term (signature tcalcSignature source) (source v).1 (source v).2,
      p.2 = hoLams (source v).1.length (erase keySource r) ∧ Bounded allowed r

variable {source keySource}

/-- **Taking two erased sides apart gives erased equations.** -/
theorem rigidParts_read (allowed : V → Prop) {Γ : Ctx tcalcSignature}
    (a b : Term (signature tcalcSignature source) Γ ()) (boundA : Bounded allowed a)
    (boundB : Bounded allowed b) (rigidA : hoFlexSide (erase keySource a) = false)
    (rigidB : hoFlexSide (erase keySource b) = false) {parts : List (Nat × Raw × Raw)}
    (taken : hoRigidParts Γ.length (erase keySource a) (erase keySource b) = some parts) :
    ∀ e ∈ parts, ReadEquation source keySource allowed e := by
  cases ea : erase keySource a with
  | lam a' =>
      cases eb : erase keySource b with
      | lam b' =>
          rw [ea, eb] at taken
          simp only [hoRigidParts, Option.some.injEq] at taken
          subst taken
          intro e inside
          rw [List.mem_singleton] at inside
          subst inside
          obtain ⟨bodyA, rfl, erasedA⟩ := erase_eq_lam keySource a ea
          obtain ⟨bodyB, rfl, erasedB⟩ := erase_eq_lam keySource b eb
          exact ⟨() :: Γ, bodyA, bodyB, rfl, erasedA, erasedB,
            fun u member => boundA u (by simpa [support, supportArgs] using member),
            fun u member => boundB u (by simpa [support, supportArgs] using member)⟩
      | _ => rw [ea, eb] at taken; simp [hoRigidParts] at taken
  | app f as =>
      cases eb : erase keySource b with
      | app g bs =>
          rw [ea, eb] at taken
          simp only [hoRigidParts] at taken
          split at taken
          · next same =>
              obtain ⟨rfl, -⟩ := same
              simp only [Option.some.injEq] at taken
              subst taken
              rw [ea] at rigidA
              rw [eb] at rigidB
              obtain ⟨_, nA, argsA, rfl, -, erasedA⟩ := erase_eq_rigid_app keySource a ea rigidA
              obtain ⟨_, nB, argsB, rfl, -, erasedB⟩ := erase_eq_rigid_app keySource b eb rigidB
              intro e inside
              obtain ⟨⟨pa, pb⟩, pairIn, rfl⟩ := List.mem_map.mp inside
              have zipped := List.of_mem_zip pairIn
              obtain ⟨tA, eA, sA⟩ := mem_eraseArgs_read keySource argsA (binderFree_replicate nA)
                pa (by rw [erasedA]; exact zipped.1)
              obtain ⟨tB, eB, sB⟩ := mem_eraseArgs_read keySource argsB (binderFree_replicate nB)
                pb (by rw [erasedB]; exact zipped.2)
              exact ⟨Γ, tA, tB, rfl, eA, eB, fun u member => boundA u (sA u member),
                fun u member => boundB u (sB u member)⟩
          · cases taken
      | _ => rw [ea, eb] at taken; simp [hoRigidParts] at taken
  | _ => rw [ea] at taken; simp [hoRigidParts] at taken

/-- **The unifier's answers are erasures.** If the pattern unifier solves a worklist of erased
equations, each binding of its answer is the η-long erasure of a term in the parameters of the
metavariable it binds, a metavariable of the equations, and that term mentions only metavariables
of the equations that the answer leaves unbound. -/
theorem hoPatUnify_reads (injective : Function.Injective keySource) {lv : HOScope}
    (unleveled : ∀ m, lv.name m = 0) (equational : V → Prop) :
    ∀ (k : Nat) (eqs : List (Nat × Raw × Raw)) (acc μ : List (TCalcSpec.VarKey × Raw)),
      hoPatUnify lv k eqs acc = .solved μ →
      (∀ e ∈ eqs, ReadEquation source keySource (Unbound keySource equational acc) e) →
      (∀ p ∈ acc, ReadBinding source keySource equational (Unbound keySource equational acc) p) →
      ∀ p ∈ μ, ReadBinding source keySource equational (Unbound keySource equational μ) p
  | 0, _, _, _, solved, _, _ => by simp [hoPatUnify] at solved
  | _ + 1, [], acc, μ, solved, _, bindings => by
      simp only [hoPatUnify, HOPatAnswer.solved.injEq] at solved
      subst solved
      exact bindings
  | k + 1, (d, a, b) :: rest, acc, μ, solved, equations, bindings => by
      have first := equations _ List.mem_cons_self
      have later : ∀ e ∈ rest, ReadEquation source keySource (Unbound keySource equational acc) e :=
        fun e inside => equations e (List.mem_cons_of_mem _ inside)
      simp only [hoPatUnify] at solved
      split at solved
      · exact hoPatUnify_reads injective unleveled equational k rest acc μ solved later bindings
      · split at solved
        · next x w choice =>
            split at solved
            · next rest' acc' substituted rebound =>
                obtain ⟨Γ, ta, tb, depth, ea, eb, boundA, boundB⟩ := first
                subst depth ea eb
                obtain ⟨v, occurs, isKey, r, value, rSupport⟩ : ∃ v,
                    (v ∈ support ta ∨ v ∈ support tb) ∧ x = keySource v ∧
                    ∃ r : Term (signature tcalcSignature source) (source v).1 (source v).2,
                      w = hoLams (source v).1.length (erase keySource r) ∧
                        ∀ u ∈ support r, (u ∈ support ta ∨ u ∈ support tb) ∧ u ≠ v := by
                  rcases hoPatChoice_cases choice with ⟨ys, side, step⟩ | ⟨zs, side, step⟩
                  · obtain ⟨v, occurs, isKey, r, value, rSupport⟩ :=
                      patStep_reads keySource unleveled ta tb side step
                    exact ⟨v, Or.inl occurs, isKey, r, value,
                      fun u member => ⟨Or.inr (rSupport u member).1, (rSupport u member).2⟩⟩
                  · obtain ⟨v, occurs, isKey, r, value, rSupport⟩ :=
                      patStep_reads keySource unleveled tb ta side step
                    exact ⟨v, Or.inr occurs, isKey, r, value,
                      fun u member => ⟨Or.inl (rSupport u member).1, (rSupport u member).2⟩⟩
                subst isKey value
                have vUnbound : Unbound keySource equational acc v := by
                  rcases occurs with member | member
                  · exact boundA v member
                  · exact boundB v member
                have keysOf : ∀ q ∈ acc', q.1 ∈ acc.map Prod.fst := by
                  intro q inside
                  obtain ⟨q₀, q₀In, sameKey, -⟩ := hoSubstBinds_spec rebound q inside
                  exact List.mem_map.mpr ⟨q₀, q₀In, sameKey.symm⟩
                have widen : ∀ u, Unbound keySource equational acc u → u ≠ v →
                    Unbound keySource equational
                      (acc' ++ [(keySource v, hoLams (source v).1.length (erase keySource r))]) u := by
                  intro u unbound different
                  refine ⟨unbound.1, ?_⟩
                  intro member
                  rw [List.map_append, List.mem_append] at member
                  rcases member with old | new
                  · obtain ⟨q, qIn, same⟩ := List.mem_map.mp old
                    exact unbound.2 (same ▸ keysOf q qIn)
                  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at new
                    exact different (injective new)
                have boundR : Bounded (Unbound keySource equational
                    (acc' ++ [(keySource v, hoLams (source v).1.length (erase keySource r))])) r := by
                  intro u member
                  obtain ⟨occursU, different⟩ := rSupport u member
                  rcases occursU with inA | inB
                  · exact widen u (boundA u inA) different
                  · exact widen u (boundB u inB) different
                refine hoPatUnify_reads injective unleveled equational k rest' _ μ solved ?_ ?_
                · intro e' inside
                  obtain ⟨e, eIn, sameDepth, sideA, sideB⟩ := hoSubstEqs_spec substituted e' inside
                  obtain ⟨Γe, te₁, te₂, depthE, erased₁, erased₂, bound₁, bound₂⟩ := later e eIn
                  refine ⟨Γe, instantiate (single v r) te₁, instantiate (single v r) te₂,
                    by rw [depthE, sameDepth], ?_, ?_, bounded_single r boundR widen te₁ bound₁,
                    bounded_single r boundR widen te₂ bound₂⟩
                  · rw [hoSubstSide_eq sideA, ← erased₁, ← depthE]
                    exact (substSide_reads injective r te₁).symm
                  · rw [hoSubstSide_eq sideB, ← erased₂, ← depthE]
                    exact (substSide_reads injective r te₂).symm
                · intro p inside
                  rcases List.mem_append.mp inside with old | new
                  · obtain ⟨q, qIn, sameKey, sideQ⟩ := hoSubstBinds_spec rebound p old
                    obtain ⟨v', keyQ, equationalQ, r', valueQ, boundQ⟩ := bindings q qIn
                    refine ⟨v', by rw [sameKey, keyQ], equationalQ, instantiate (single v r) r',
                      ?_, bounded_single r boundR widen r' boundQ⟩
                    rw [hoSubstSide_eq sideQ, valueQ, hoSW_lams, Nat.zero_add,
                      substSide_reads injective r r']
                  · rw [List.mem_singleton] at new
                    subst new
                    exact ⟨v, rfl, vUnbound.1, r, rfl, boundR⟩
            · cases solved
        · split at solved
          · cases solved
          · next flexible =>
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at flexible
              split at solved
              · next parts taken =>
                  obtain ⟨Γ, ta, tb, depth, ea, eb, boundA, boundB⟩ := first
                  subst depth ea eb
                  refine hoPatUnify_reads injective unleveled equational k (parts ++ rest) acc μ
                    solved ?_ bindings
                  intro e inside
                  rcases List.mem_append.mp inside with part | other
                  · exact rigidParts_read _ ta tb boundA boundB flexible.1 flexible.2 taken e part
                  · exact later e other
              · cases solved

end Unifier

/-! ## Writing out alike -/

/-- Two solutions write an unknown out alike: applied below any binders to any `n` written
arguments, it is written out as one term under both. -/
def WritesAlike (τ τ' : HOSolution) (k : TCalcSpec.VarKey) (n : Nat) : Prop :=
  ∀ (d : Nat) (as : List Raw), as.length = n → writeApplied τ d k as = writeApplied τ' d k as

theorem writesAlike_of_eq {τ τ' : HOSolution} {k : TCalcSpec.VarKey} (n : Nat)
    (same : τ k = τ' k) : WritesAlike τ τ' k n := by
  intro d as _
  cases as with
  | nil => simp only [writeApplied, hoSWKey, same]
  | cons a rest => simp only [writeApplied, hoSWApply, same]

/-- Applying the first `n` variables, read in place by `hoBetaMap`, gives back the arguments. -/
theorem hoSubstList_idSpine (d : Nat) (L : List Raw) :
    hoSubstList (hoBetaMap d L.reverse) (idSpine L.length) = L := by
  rw [hoSubstList_eq_map]
  conv_rhs => rw [← map_range_getD L (.bvar 0)]
  simp only [idSpine, List.map_map]
  apply List.map_congr_left
  intro j member
  have inside : j < L.length := List.mem_range.mp member
  simp only [Function.comp, hoSubst]
  unfold hoBetaMap
  rw [List.length_reverse, ite_eq_left inside]
  exact getD_reverse L j (.bvar 0) inside

/-- **An unknown standing for an unknown writes out as its η-expansion.** Where `τ` leaves `k`
standing for the unknown `w`, and `τ'` gives `k` the value `w` applied to `n` parameters below
`n` binders, the two write `k` out alike. -/
theorem writesAlike_expand {τ τ' : HOSolution} {k w : TCalcSpec.VarKey} (n : Nat)
    (stuck : hoValue τ k = hoTermOfKey w)
    (expanded : τ' k = some (hoLams n (metaApp w (idSpine n)))) :
    WritesAlike τ τ' k n := by
  intro d as counted
  cases as with
  | nil =>
      subst counted
      show hoSWKey τ d k = hoSWKey τ' d k
      rw [hoSWKey_eq, hoSWKey_eq, stuck]
      simp [hoValue, expanded, hoLams, idSpine, metaApp]
  | cons a rest =>
      have nonempty : (a :: rest).reverse ≠ [] := by simp
      simp only [writeApplied]
      rw [hoSWApply_eq τ d k nonempty, hoSWApply_eq τ' d k nonempty, stuck]
      have value : hoValue τ' k = hoLams n (metaApp w (idSpine n)) := by simp [hoValue, expanded]
      rw [value]
      unfold hoSWApplyV
      have none : hoPeel (a :: rest).reverse.length (hoTermOfKey w) = none := by
        rw [List.length_reverse, List.length_cons]
        cases w <;> rfl
      rw [none, List.length_reverse, counted, hoPeel_hoLams]
      simp only [hoLift_termOfKey]
      rw [hoSubst_metaApp, ← counted, hoSubstList_idSpine]
      rfl

section Agreement

variable {V : Type} {source : V → MetaArity tcalcSignature} (keySource : V → TCalcSpec.VarKey)

mutual
/-- **Solutions that write each metavariable's unknown alike write every erased term alike.** -/
theorem hoSW_erase_congr {τ τ' : HOSolution} :
    ∀ {Γ : Ctx tcalcSignature} {s : Unit} (t : Term (signature tcalcSignature source) Γ s),
      (∀ v ∈ support t, WritesAlike τ τ' (keySource v) (source v).1.length) →
      hoSW τ Γ.length (erase keySource t) = hoSW τ' Γ.length (erase keySource t)
  | _, _, .var _, _ => rfl
  | Γ, _, .op (.inl (.app f n)) args, alike => by
      have inner := hoSWList_eraseArgs_congr args (binderFree_replicate n)
        (fun v member => alike v (by simpa [support] using member))
      show hoSW τ Γ.length (.app f.1 (eraseArgs keySource args)) =
        hoSW τ' Γ.length (.app f.1 (eraseArgs keySource args))
      rw [hoSW_symbol, hoSW_symbol, inner]
  | Γ, _, .op (.inl .lam) (.cons body .nil), alike => by
      have inner := hoSW_erase_congr body
        (fun v member => alike v (by simpa [support, supportArgs] using member))
      show TCalcSpec.Term.lam (hoSW τ (Γ.length + 1) (erase keySource body)) =
        TCalcSpec.Term.lam (hoSW τ' (Γ.length + 1) (erase keySource body))
      exact congrArg TCalcSpec.Term.lam inner
  | _, _, .op (.inl (.code _)) _, _ | _, _, .op (.inl (.str _)) _, _
  | _, _, .op (.inl (.name _)) _, _ | _, _, .op (.inl (.fresh _)) _, _ => rfl
  | Γ, _, .op (.inr (.mk v)) args, alike => by
      have inner := hoSWList_eraseArgs_congr args (binderFree_params _)
        (fun w member => alike w (by simp [support, member]))
      show hoSW τ Γ.length (metaApp (keySource v) (eraseArgs keySource args)) =
        hoSW τ' Γ.length (metaApp (keySource v) (eraseArgs keySource args))
      rw [hoSW_metaApp, hoSW_metaApp, inner]
      exact alike v (by simp [support]) Γ.length _
        (by rw [hoSWList_length, eraseArgs_length, List.length_map])

theorem hoSWList_eraseArgs_congr {τ τ' : HOSolution} :
    ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
      (args : Args (signature tcalcSignature source) as Γ), BinderFree as →
      (∀ v ∈ supportArgs args, WritesAlike τ τ' (keySource v) (source v).1.length) →
      hoSWList τ Γ.length (eraseArgs keySource args) =
        hoSWList τ' Γ.length (eraseArgs keySource args)
  | _, _, .nil, _, _ => rfl
  | _, Γ, .cons (bs := []) head tail, free, alike => by
      have first := hoSW_erase_congr (Γ := Γ) head
        (fun v member => alike v (List.mem_append_left _ member))
      have rest := hoSWList_eraseArgs_congr tail (binderFree_tail free)
        (fun v member => alike v (List.mem_append_right _ member))
      show hoSW τ Γ.length (erase keySource head) :: hoSWList τ Γ.length (eraseArgs keySource tail) =
        hoSW τ' Γ.length (erase keySource head) :: hoSWList τ' Γ.length (eraseArgs keySource tail)
      rw [first, rest]
  | _, _, .cons (bs := _ :: _) _ _, free, _ =>
      absurd (free _ (List.mem_cons_self ..)) (List.cons_ne_nil _ _)
end

end Agreement

/-! ## The solver's solution, made η-long -/

section Expansion

variable {V : Type} (source : V → MetaArity tcalcSignature) (keySource : V → TCalcSpec.VarKey)

open Classical in
/-- **The η-expansion of a solution on a set of metavariables.** The unknown of each metavariable
`u` with `free u` gets the value `keyAns u` applied to `u`'s parameters, with a binder for each;
every other unknown keeps its value. -/
noncomputable def etaExpand (σ : HOSolution) (free : V → Prop) (keyAns : V → TCalcSpec.VarKey) :
    HOSolution := fun k =>
  if found : ∃ u, free u ∧ keySource u = k then
    some (hoLams (source found.choose).1.length
      (metaApp (keyAns found.choose) (idSpine (source found.choose).1.length)))
  else σ k

variable {source keySource}

theorem etaExpand_free (injective : Function.Injective keySource) {σ : HOSolution}
    {free : V → Prop} {keyAns : V → TCalcSpec.VarKey} {u : V} (isFree : free u) :
    etaExpand source keySource σ free keyAns (keySource u) =
      some (hoLams (source u).1.length (metaApp (keyAns u) (idSpine (source u).1.length))) := by
  have found : ∃ u', free u' ∧ keySource u' = keySource u := ⟨u, isFree, rfl⟩
  unfold etaExpand
  rw [dite_eq_left found, injective found.choose_spec.2]

theorem etaExpand_other {σ : HOSolution} {free : V → Prop} {keyAns : V → TCalcSpec.VarKey}
    {k : TCalcSpec.VarKey} (absent : ¬ ∃ u, free u ∧ keySource u = k) :
    etaExpand source keySource σ free keyAns k = σ k := by
  unfold etaExpand
  rw [dite_eq_right absent]

end Expansion

/-! ## The solver's checked solution is a principal answer -/

section Solution

variable {V : Type} {source : V → MetaArity tcalcSignature} {keySource : V → TCalcSpec.VarKey}

/-- **The unknown a metavariable is read as**: the unknown the solution leaves it standing for,
where it is one, and the metavariable's own unknown otherwise. -/
def answerKey (σ : HOSolution) (keySource : V → TCalcSpec.VarKey) (u : V) : TCalcSpec.VarKey :=
  (hoKeyOf (hoValue σ (keySource u))).getD (keySource u)

theorem answerKey_of_stuck {σ : HOSolution} {u : V} {w : TCalcSpec.VarKey}
    (stuck : hoValue σ (keySource u) = hoTermOfKey w) : answerKey σ keySource u = w := by
  unfold answerKey
  rw [stuck, keyOf_termOfKey]
  rfl

/-- A metavariable occurs as a pattern in its own generator. -/
theorem patternOccurs_generator {W : Type} {answer : W → MetaArity tcalcSignature} (w : W) :
    PatternOccurs w (generator answer w) :=
  ⟨rfl, fun _ x => x, fun _ _ _ same => same, (renameArgs_id _).symm⟩

/-- The metavariables of a store's equations: those whose unknowns its erased equations mention. -/
abbrev Equational (keySource : V → TCalcSpec.VarKey)
    (store : List (Term (signature tcalcSignature source) [] () ×
      Term (signature tcalcSignature source) [] ())) (u : V) : Prop :=
  keySource u ∈ hoEquationKeys (eraseStore keySource store)

/-- **What the most-general check says about the solver's solution**, on equations between closed
erased terms with no generative name at a scope level. The check's own unifier solves the
equations, with an answer `μ`.
* On a metavariable of the equations that `μ` leaves unbound, the solver's solution leaves an
  unknown, the metavariable's `answerKey`; distinct such metavariables are left distinct unknowns.
* On one that `μ` binds, `μ`'s value is the η-long erasure of a term whose metavariables `μ` leaves
  unbound, and the solver's value has a binder for each parameter, around a body that applies no
  bound variable.
* Every value of the solver's solution on the unknowns of the equations is written out. -/
theorem generalOK_reading (injective : Function.Injective keySource)
    (store : List (Term (signature tcalcSignature source) [] () ×
      Term (signature tcalcSignature source) [] ()))
    {lv : HOScope} {fuel : Nat} {σ : HOSolution}
    (general : hoGeneralOK lv fuel (eraseStore keySource store)
      (hoEquationKeys (eraseStore keySource store)) σ = true)
    (unleveled : ∀ m, lv.name m = 0) :
    ∃ μ : List (TCalcSpec.VarKey × Raw),
      hoPatUnify lv fuel ((eraseStore keySource store).map fun p => (0, p.1, p.2)) [] =
          .solved μ ∧
      (∀ u, Unbound keySource (Equational keySource store) μ u →
        hoValue σ (keySource u) = hoTermOfKey (answerKey σ keySource u)) ∧
      (∀ u u', Unbound keySource (Equational keySource store) μ u →
        Unbound keySource (Equational keySource store) μ u' →
        answerKey σ keySource u = answerKey σ keySource u' → u = u') ∧
      (∀ u, Equational keySource store u → ¬ Unbound keySource (Equational keySource store) μ u →
        ∃ r : Term (signature tcalcSignature source) (source u).1 (source u).2,
          TCalcSpec.lookupVar (keySource u) μ =
            some (hoLams (source u).1.length (erase keySource r)) ∧
          Bounded (Unbound keySource (Equational keySource store) μ) r ∧
          ∃ b, hoValue σ (keySource u) = hoLams (source u).1.length b ∧ hoNoBVarHead b = true) ∧
      (∀ k ∈ hoEquationKeys (eraseStore keySource store), hoIsNormal (hoValue σ k) = true) := by
  classical
  let equational : V → Prop := Equational keySource store
  have equational_of_support : ∀ e ∈ store, ∀ u, u ∈ support e.1 ∨ u ∈ support e.2 →
      equational u := fun e inside u occurs =>
    (mem_equationKeys keySource store (keySource u)).mpr ⟨e, inside, u, occurs, rfl⟩
  -- the check's answer and the renaming it verifies
  obtain ⟨μ, solved, normal, renames⟩ : ∃ μ, hoPatUnify lv fuel
      ((eraseStore keySource store).map fun p => (0, p.1, p.2)) [] = .solved μ ∧
      (∀ k ∈ hoEquationKeys (eraseStore keySource store), hoIsNormal (hoValue σ k) = true) ∧
      hoRenamesOnto ((hoEquationKeys (eraseStore keySource store)).map (hoValue σ))
        ((hoEquationKeys (eraseStore keySource store)).map (hoValue (hoBindsSol μ))) = true := by
    have unpacked := general
    unfold hoGeneralOK at unpacked
    split at unpacked
    · next μ found =>
        simp only [Bool.and_eq_true, List.all_eq_true] at unpacked
        exact ⟨μ, found, unpacked.1, unpacked.2⟩
    · cases unpacked
  obtain ⟨ρ, renamed⟩ := hoRenamesOnto_spec renames
  have through : ∀ k ∈ hoEquationKeys (eraseStore keySource store),
      hoRenameKeys ρ (hoValue σ k) = hoValue (hoBindsSol μ) k := by
    intro k member
    have one := renamed _ (zip_map_mem (hoValue σ) (hoValue (hoBindsSol μ)) member)
    rwa [hoSW_keySol] at one
  -- the unifier's answer reads back
  have reads := hoPatUnify_reads (source := source) injective unleveled equational fuel _ [] μ
    solved (by
      intro e inside
      obtain ⟨p, pIn, rfl⟩ := List.mem_map.mp inside
      obtain ⟨e₀, e₀In, rfl⟩ := List.mem_map.mp pIn
      refine ⟨[], e₀.1, e₀.2, rfl, rfl, rfl, ?_, ?_⟩
      · intro u member
        exact ⟨equational_of_support e₀ e₀In u (Or.inl member), by simp⟩
      · intro u member
        exact ⟨equational_of_support e₀ e₀In u (Or.inr member), by simp⟩)
    (by simp)
  -- on an unbound metavariable the solver leaves an unknown, which the renaming takes back
  have freeStuck : ∀ u, Unbound keySource equational μ u → hoValue σ (keySource u) =
      hoTermOfKey (answerKey σ keySource u) ∧
        (ρ (answerKey σ keySource u)).getD (answerKey σ keySource u) = keySource u := by
    intro u isFree
    have unbound : hoValue (hoBindsSol μ) (keySource u) = hoTermOfKey (keySource u) := by
      simp [hoValue, hoBindsSol, lookupVar_none isFree.2]
    obtain ⟨w, stuck, back⟩ :=
      hoRenameKeys_eq_termOfKey ((through _ isFree.1).trans unbound)
    rw [answerKey_of_stuck stuck]
    exact ⟨stuck, back⟩
  refine ⟨μ, solved, fun u isFree => (freeStuck u isFree).1, ?_, ?_, normal⟩
  · intro u u' isFree isFree' keys
    apply injective
    rw [← (freeStuck u isFree).2, ← (freeStuck u' isFree').2, keys]
  · -- on a bound one, the unifier's value read back, and the solver's value through the renaming
    intro u isEquational notFree
    have present : keySource u ∈ μ.map Prod.fst := by
      by_contra absent
      exact notFree ⟨isEquational, absent⟩
    obtain ⟨wu, found⟩ := lookupVar_some present
    obtain ⟨u', sameKey, -, r, value, boundR⟩ := reads _ (lookupVar_mem found)
    obtain rfl : u = u' := injective sameKey
    refine ⟨r, found.trans (congrArg some value), boundR, ?_⟩
    have unifierValue : hoValue (hoBindsSol μ) (keySource u) =
        hoLams (source u).1.length (erase keySource r) := by
      have value' : wu = hoLams (source u).1.length (erase keySource r) := value
      simp [hoValue, hoBindsSol, found, value']
    obtain ⟨b, same, renamedBody⟩ :=
      hoRenameKeys_eq_lams _ ((through _ isEquational).trans unifierValue)
    refine ⟨b, same, ?_⟩
    rw [← hoNoBVarHead_renameKeys ρ b, renamedBody]
    exact erase_noBVarHead keySource r

/-- **The solver's checked solution is the calculus's principal answer.** Take equations between
closed erased terms and a solution `σ` of them that the specification's check finds most general
(`hoGeneralOK`), with no generative name at a scope level. Then the unifier's answer, read back as
a contextual assignment `σc`, is a principal answer of the equations at `Frames.contextual`, and
on every metavariable of the equations the solver's unknown stands for it (`Stands`), each unbound
metavariable read as the unknown the solver leaves it standing for (`answerKey`). Every other
metavariable goes to itself. The values on the equations' metavariables mention only metavariables
of a set `free` on which `answerKey` is one to one, so erasure under `answerKey` is one to one on
what `σc` writes out from them. -/
theorem principal_of_solution (injective : Function.Injective keySource)
    (store : List (Term (signature tcalcSignature source) [] () ×
      Term (signature tcalcSignature source) [] ()))
    {lv : HOScope} {fuel : Nat} {σ : HOSolution}
    (general : hoGeneralOK lv fuel (eraseStore keySource store)
      (hoEquationKeys (eraseStore keySource store)) σ = true)
    (unleveled : ∀ m, lv.name m = 0)
    (solves : ∀ e ∈ store, hoSW σ 0 (erase keySource e.1) = hoSW σ 0 (erase keySource e.2)) :
    ∃ (σc : Assignment source source) (free : V → Prop),
      (∀ v, Equational keySource store v →
        Stands (answerKey σ keySource) σ (keySource v) (σc v)) ∧
      (∀ v, ¬ Equational keySource store v → σc v = generator source v) ∧
      (∀ v, Equational keySource store v → Bounded free (σc v)) ∧
      (∀ m m', free m → free m' → answerKey σ keySource m = answerKey σ keySource m' → m = m') ∧
      (∀ m, free m → Equational keySource store m ∧
        hoValue σ (keySource m) = hoTermOfKey (answerKey σ keySource m)) ∧
      (Interface.Frames.contextual tcalcSignature).Principal (a := ⟨V, source⟩)
        (m := ⟨V, source⟩) (observeStore store) σc := by
  classical
  let equational : V → Prop := Equational keySource store
  have equational_of_support : ∀ e ∈ store, ∀ u, u ∈ support e.1 ∨ u ∈ support e.2 →
      equational u := fun e inside u occurs =>
    (mem_equationKeys keySource store (keySource u)).mpr ⟨e, inside, u, occurs, rfl⟩
  obtain ⟨μ, solved, freeStuck, freeInjective, boundRead, -⟩ :=
    generalOK_reading injective store general unleveled
  let free : V → Prop := Unbound keySource equational μ
  -- the reading
  let σc : Assignment source source := fun u =>
    if bound : equational u ∧ ¬ free u then (boundRead u bound.1 bound.2).choose
    else generator source u
  have σcFree : ∀ u, free u → σc u = generator source u := by
    intro u isFree
    simp only [σc]
    rw [dite_eq_right (fun bound => bound.2 isFree)]
  have σcOutside : ∀ u, ¬ equational u → σc u = generator source u := by
    intro u outside
    simp only [σc]
    rw [dite_eq_right (fun bound => outside bound.1)]
  have σcBound : ∀ u (isEquational : equational u) (notFree : ¬ free u),
      σc u = (boundRead u isEquational notFree).choose := by
    intro u isEquational notFree
    simp only [σc]
    rw [dite_eq_left ⟨isEquational, notFree⟩]
  have boundedσc : ∀ u, equational u → Bounded free (σc u) := by
    intro u isEquational
    by_cases isFree : free u
    · rw [σcFree u isFree]
      intro u' member
      rw [support_generator, List.mem_singleton] at member
      subst member
      exact isFree
    · rw [σcBound u isEquational isFree]
      exact (boundRead u isEquational isFree).choose_spec.2.1
  -- the solver's solution made η-long on the unbound metavariables
  let σ' : HOSolution := etaExpand source keySource σ free (answerKey σ keySource)
  have alike : ∀ u, WritesAlike σ σ' (keySource u) (source u).1.length := by
    intro u
    by_cases isFree : free u
    · exact writesAlike_expand _ (freeStuck u isFree) (etaExpand_free injective isFree)
    · apply writesAlike_of_eq
      symm
      apply etaExpand_other
      rintro ⟨u', freeU', sameKey⟩
      exact isFree (injective sameKey ▸ freeU')
  have congr : ∀ {Γ : Ctx tcalcSignature} {s : Unit}
      (t : Term (signature tcalcSignature source) Γ s),
      hoSW σ' Γ.length (erase keySource t) = hoSW σ Γ.length (erase keySource t) :=
    fun t => (hoSW_erase_congr keySource t (fun u _ => alike u)).symm
  have keeps : lv.Keeps σ' := fun _ _ _ m _ => by
    rw [unleveled m]
    exact Nat.zero_le _
  have boundLong : ∀ u, equational u → ¬ free u → 0 < (source u).1.length →
      ∃ s, σ (keySource u) = some (hoLams (source u).1.length s) := by
    intro u isEquational notFree positive
    obtain ⟨-, -, -, s, value, -⟩ := boundRead u isEquational notFree
    exact ⟨s, some_of_value_lams positive value⟩
  have long : ∀ e ∈ store, ∀ t ∈ [e.1, e.2], HOLongOn σ' (erase keySource t) := by
    intro e inside t tIn s sIn
    obtain ⟨p, pIn, rfl⟩ := List.mem_map.mp sIn
    obtain ⟨u, uIn, isKey, counted⟩ := heads_erase keySource t p pIn
    have positive : 0 < p.2.length := by
      have := hoSigs_args_pos sIn
      simpa [hoSig] using this
    have isEquational : equational u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at tIn
      rcases tIn with rfl | rfl
      · exact equational_of_support e inside u (Or.inl uIn)
      · exact equational_of_support e inside u (Or.inr uIn)
    simp only [hoSig]
    rw [isKey, counted]
    by_cases isFree : free u
    · exact ⟨_, etaExpand_free injective isFree, by simp [hoPeel_hoLams]⟩
    · obtain ⟨s', value⟩ := boundLong u isEquational isFree (counted ▸ positive)
      have same : σ' (keySource u) = σ (keySource u) :=
        etaExpand_other (fun ⟨u', freeU', sameKey⟩ => isFree (injective sameKey ▸ freeU'))
      exact ⟨hoLams (source u).1.length s', same.trans value, by simp [hoPeel_hoLams]⟩
  have factors := hoPatUnify_binds lv σ' keeps fuel _ [] μ solved
    (by
      intro e inside
      obtain ⟨p, pIn, rfl⟩ := List.mem_map.mp inside
      obtain ⟨e₀, e₀In, rfl⟩ := List.mem_map.mp pIn
      show hoSW σ' 0 (erase keySource e₀.1) = hoSW σ' 0 (erase keySource e₀.2)
      exact (congr e₀.1).trans ((solves e₀ e₀In).trans (congr e₀.2).symm))
    (by
      intro e inside
      obtain ⟨p, pIn, rfl⟩ := List.mem_map.mp inside
      obtain ⟨e₀, e₀In, rfl⟩ := List.mem_map.mp pIn
      exact ⟨long e₀ e₀In _ (by simp), long e₀ e₀In _ (by simp)⟩)
    (by simp)
  -- what the solver's unknowns stand for
  have standsFree : ∀ u, free u →
      Stands (answerKey σ keySource) σ (keySource u) (generator source u) := by
    intro u isFree
    exact stands_of_unknown u (selfArgs (T := signature tcalcSignature source) (source u).1)
      (freeStuck u isFree) (eraseArgs_selfArgs (answerKey σ keySource) (source u).1)
  have stands : ∀ v, equational v → Stands (answerKey σ keySource) σ (keySource v) (σc v) := by
    intro v isEquational
    by_cases isFree : free v
    · rw [σcFree v isFree]
      exact standsFree v isFree
    · rw [σcBound v isEquational isFree]
      obtain ⟨found, boundR, -⟩ := (boundRead v isEquational isFree).choose_spec
      set r := (boundRead v isEquational isFree).choose
      have factor := factors _ (lookupVar_mem found)
      simp only at factor
      have same : σ' (keySource v) = σ (keySource v) :=
        etaExpand_other (fun ⟨u', freeU', sameKey⟩ => isFree (injective sameKey ▸ freeU'))
      have valueSame : hoValue σ' (keySource v) = hoValue σ (keySource v) := by
        simp only [hoValue, same]
      apply stands_of_value
      rw [← valueSame]
      refine factor.trans ?_
      rw [hoSW_lams, Nat.zero_add, congr r,
        ← erase_instantiate_of_stands (generator source) σ r
          (fun u member => standsFree u (boundR u member)), instantiate_identity]
  -- the reading solves the equations
  have sound : ∀ e ∈ store, instantiate σc e.1 = instantiate σc e.2 := by
    intro e inside
    have written : ∀ t ∈ [e.1, e.2],
        erase (answerKey σ keySource) (instantiate σc t) = hoSW σ 0 (erase keySource t) := by
      intro t tIn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at tIn
      apply erase_instantiate_of_stands σc σ t
      intro u member
      apply stands u
      rcases tIn with rfl | rfl
      · exact equational_of_support e inside u (Or.inl member)
      · exact equational_of_support e inside u (Or.inr member)
    have boundedSide : ∀ t ∈ [e.1, e.2], Bounded free (instantiate σc t) := by
      intro t tIn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at tIn
      apply bounded_instantiate free σc t
      intro u member
      apply boundedσc u
      rcases tIn with rfl | rfl
      · exact equational_of_support e inside u (Or.inl member)
      · exact equational_of_support e inside u (Or.inr member)
    apply erase_injective_on (answerKey σ keySource)
    · intro m inM m' inM' keys
      have freeM := boundedSide e.1 (by simp) m inM
      have freeM' := boundedSide e.2 (by simp) m' inM'
      exact freeInjective m m' freeM freeM' keys
    · rw [written e.1 (by simp), written e.2 (by simp)]
      exact solves e inside
  refine ⟨σc, free, stands, σcOutside, boundedσc, freeInjective,
    fun m isFree => ⟨isFree.1, freeStuck m isFree⟩, ?_⟩
  refine principal_of_generalOK injective store σc general unleveled sound stands ?_ ?_
  · intro v isEquational w member
    have freeW := boundedσc v isEquational w member
    refine ⟨w, freeW.1, ?_⟩
    rw [σcFree w freeW]
    exact patternOccurs_generator w
  · intro v outside
    refine ⟨v, fun _ x => x, fun _ _ _ same => same, fun _ y => ⟨y, rfl⟩, ?_, ?_⟩
    · rw [σcOutside v outside, rename_id]
    · intro v' different member
      by_cases isEquational : equational v'
      · exact outside (boundedσc v' isEquational v member).1
      · rw [σcOutside v' isEquational, support_generator, List.mem_singleton] at member
        exact different member.symm

end Solution

#print axioms hoRenameKeys_eq_termOfKey
#print axioms hoRenameKeys_eq_lams
#print axioms mem_hoKeys_erase
#print axioms mem_equationKeys
#print axioms erase_injective_on
#print axioms hoUnren_eq_subst
#print axioms hoUnren_absent
#print axioms patStep_reads
#print axioms substSide_reads
#print axioms rigidParts_read
#print axioms hoPatUnify_reads
#print axioms writesAlike_expand
#print axioms hoSW_erase_congr
#print axioms hoNoBVarHead_renameKeys
#print axioms generalOK_reading
#print axioms principal_of_solution

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
