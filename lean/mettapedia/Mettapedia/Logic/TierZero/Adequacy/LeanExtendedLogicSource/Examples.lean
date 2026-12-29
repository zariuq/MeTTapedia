module

public import Mettapedia.Languages.Lean.Spec.AdmissionControls
public import Mettapedia.Languages.Lean.Spec.BlockCheck
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Declarations
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Page

/-!
# What `And` and a dependent pair add to the page

The inferences that an environment adds for `And` and for `Sigma`, computed from their declarations and written out:

* from `h ≡ k : And a b` follow `h.0 ≡ k.0 : a` and `h.1 ≡ k.1 : b`;
* from `p ≡ q : Sigma α β` follow `p.0 ≡ q.0 : α` and `p.1 ≡ q.1 : β p.0`: the type of the second field mentions the
  first field, and the projection is put in for it;
* a projection of `And.intro a b h k` or of `Sigma.mk α β a b` is its argument;
* an element is the constructor of its projections.

Both structures are declared in the environments that Lean's admission of their declarations builds (`and_declared`,
`sigma_declared`).

Then derivations on the page:

* `let x : Type := Prop; x` has the type `Type` and is equal to `Prop`;
* `a b : Prop, h : a, k : b ⊢ (And.intro a b h k).0 ≡ h : a` (`projection_reduces`);
* `a b : Prop, p : And a b ⊢ p ≡ And.intro a b p.0 p.1 : And a b` (`pair_is_intro`);
* `α : Type, β : α → Type, p : Sigma α β ⊢ p.1 : β p.0` (`second_typed`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Examples

open Lean (DefinitionSafety)
open Lean4Lean (VLevel recName)
open Mettapedia.Languages.Lean.Spec

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : ℕ} {safety : DefinitionSafety}

/-! ## Arguments put in for variables -/

theorem substArgs_lift (a : Expr) : ∀ args : List Expr, (a.liftN args.length).substArgs args = a
  | [] => a.liftN_zero 0
  | b :: args => by
    rw [Expr.substArgs_cons, List.length_cons,
      Expr.inst_liftN_gap a b args.length 0 args.length (Nat.zero_le _) (by omega)]
    exact substArgs_lift a args

/-- The variable of the outermost argument of a telescope stands for this argument. -/
theorem substArgs_outer (a : Expr) (args : List Expr) : (Expr.bvar args.length).substArgs (a :: args) = a := by
  rw [Expr.substArgs_cons, Expr.inst_bvar_self, substArgs_lift]

/-- A more recent variable does not stand for the outermost argument. -/
theorem substArgs_inner (a : Expr) (args : List Expr) {k : ℕ} (small : k < args.length) :
    (Expr.bvar k).substArgs (a :: args) = (Expr.bvar k).substArgs args := by
  rw [Expr.substArgs_cons, Expr.inst_bvar_lt small]

theorem substArgs_application (f x : Expr) : ∀ args : List Expr,
    (Expr.app f x).substArgs args = .app (f.substArgs args) (x.substArgs args)
  | [] => rfl
  | a :: args => by
    rw [Expr.substArgs_cons, Expr.inst, substArgs_application _ _ args, Expr.substArgs_cons, Expr.substArgs_cons]

/-- `Prop`. -/
abbrev prop : Expr := .sort .zero

/-- `Type`. -/
abbrev type : Expr := .sort (.succ .zero)

/-! ## `And` -/

/-- `And : (a b : Prop) → Prop` with `And.intro : (a b : Prop) → (left : a) → (right : b) → And a b`. -/
def And : StructureDecl where
  name := `And
  levels := 0
  params := 2
  indices := 0
  signature := [prop, prop]
  sort := .zero
  recursive := false
  ctor := `And.intro
  ctorLevels := 0
  fields := 2
  telescope := [prop, prop, .bvar 1, .bvar 1]
  result := .app (.app (.const `And []) (.bvar 3)) (.bvar 2)

/-- `And a b`. -/
abbrev and (a b : Expr) : Expr := .app (.app (.const `And []) a) b

/-- `And.intro a b h k`. -/
abbrev intro (a b h k : Expr) : Expr := .app (.app (.app (.app (.const `And.intro []) a) b) h) k

theorem and_first (a b h : Expr) : And.fieldType [] [a, b] h 0 = a := substArgs_outer a [b]

theorem and_second (a b h : Expr) : And.fieldType [] [a, b] h 1 = b :=
  (substArgs_inner a [b, .proj `And 0 h] (Nat.lt_succ_self 1)).trans (substArgs_outer b [.proj `And 0 h])

/-- `h ≡ k : And a b` gives `h.0 ≡ k.0 : a`. -/
theorem and_left (declared : And.DeclaredIn E) (a b h k : Expr) :
    Added pg E eqs U safety [typed (and a b) prop, h ≡ k : and a b, typed a prop]
      (.proj `And 0 h ≡ .proj `And 0 k : a) := by
  have := Added.proofField (pg := pg) (eqs := eqs) (U := U) (safety := safety) (ls := []) (params := [a, b])
    (indices := []) (e := h) (e' := k) (i := 0) (l := .zero) (v := .zero) declared (And.stands_of_written rfl rfl)
    (by decide) (by decide) rfl rfl rfl rfl nofun rfl
  rw [and_first] at this
  exact this

/-- `h ≡ k : And a b` gives `h.1 ≡ k.1 : b`. No later field mentions the first one, so nothing is asked of it. -/
theorem and_right (declared : And.DeclaredIn E) (a b h k : Expr) :
    Added pg E eqs U safety [typed (and a b) prop, h ≡ k : and a b, typed b prop]
      (.proj `And 1 h ≡ .proj `And 1 k : b) := by
  have := Added.proofField (pg := pg) (eqs := eqs) (U := U) (safety := safety) (ls := []) (params := [a, b])
    (indices := []) (e := h) (e' := k) (i := 1) (l := .zero) (v := .zero) declared (And.stands_of_written rfl rfl)
    (by decide) (by decide) rfl rfl rfl rfl nofun rfl
  rw [and_second] at this
  exact this

/-- `(And.intro a b h k).0 ≡ h : a`. -/
theorem and_left_intro (declared : And.DeclaredIn E) (a b h k : Expr) :
    Added pg E eqs U safety [typed (.proj `And 0 (intro a b h k)) a, typed h a,
      typed a prop, typed b prop, typed h a, typed k b] (.proj `And 0 (intro a b h k) ≡ h : a) := by
  have := Added.constructed (pg := pg) (eqs := eqs) (U := U) (safety := safety) (ls := []) (args := [a, b, h, k])
    (a := h) (A := a) (i := 0) declared (by decide) rfl rfl rfl
  have third : And.argType [] [a, b] = a := substArgs_outer a [b]
  have fourth : And.argType [] [a, b, h] = b :=
    (substArgs_inner a [b, h] (Nat.lt_succ_self 1)).trans (substArgs_outer b [h])
  have arguments : [a, b, h, k].mapIdx (fun n arg => typed arg (And.argType [] ([a, b, h, k].take n))) =
      [typed a prop, typed b prop, typed h (And.argType [] [a, b]), typed k (And.argType [] [a, b, h])] := rfl
  rw [arguments, third, fourth] at this
  exact this

/-- `h ≡ And.intro a b h.0 h.1 : And a b`. -/
theorem and_eta (declared : And.DeclaredIn E) (a b h : Expr) :
    Added pg E eqs U safety [typed h (and a b), typed (intro a b (.proj `And 0 h) (.proj `And 1 h)) (and a b)]
      (h ≡ intro a b (.proj `And 0 h) (.proj `And 1 h) : and a b) :=
  .eta (ls := []) (params := [a, b]) declared rfl rfl rfl rfl

/-! ## A dependent pair -/

/-- `Sigma.{u,v} : (α : Type u) → (β : α → Type v) → Type (max u v)` with
`Sigma.mk.{u,v} : (α : Type u) → (β : α → Type v) → (fst : α) → (snd : β fst) → Sigma α β`. -/
def Sigma : StructureDecl where
  name := `Sigma
  levels := 2
  params := 2
  indices := 0
  signature := [.sort (.succ (.param 0)), .forallE (.bvar 0) (.sort (.succ (.param 1)))]
  sort := .succ (.max (.param 0) (.param 1))
  recursive := false
  ctor := `Sigma.mk
  ctorLevels := 2
  fields := 2
  telescope :=
    [.sort (.succ (.param 0)), .forallE (.bvar 0) (.sort (.succ (.param 1))), .bvar 1, .app (.bvar 1) (.bvar 0)]
  result := .app (.app (.const `Sigma [.param 0, .param 1]) (.bvar 3)) (.bvar 2)

/-- `Sigma.{u,v} α β`. -/
abbrev sigma (u v : VLevel) (α β : Expr) : Expr := .app (.app (.const `Sigma [u, v]) α) β

/-- `Sigma.mk.{u,v} α β a b`. -/
abbrev mk (u v : VLevel) (α β a b : Expr) : Expr := .app (.app (.app (.app (.const `Sigma.mk [u, v]) α) β) a) b

section Pair

variable {u v : VLevel} (α β : Expr)

theorem sigma_first (p : Expr) : Sigma.fieldType [u, v] [α, β] p 0 = α := substArgs_outer α [β]

/-- The declared type `β fst` of the second field, after the arguments `α`, `β` and `a`. -/
theorem sigma_fourth (a : Expr) : Sigma.argType [u, v] [α, β, a] = .app β a := by
  have outer : (Expr.bvar 1).substArgs [α, β, a] = β :=
    (substArgs_inner α [β, a] (Nat.lt_succ_self 1)).trans (substArgs_outer β [a])
  have inner : (Expr.bvar 0).substArgs [α, β, a] = a :=
    (substArgs_inner α [β, a] (Nat.succ_pos 1)).trans
      ((substArgs_inner β [a] Nat.one_pos).trans (substArgs_outer a []))
  exact (substArgs_application _ _ _).trans (congrArg₂ Expr.app outer inner)

/-- **The type of the second field mentions the first projection.** -/
theorem sigma_second (p : Expr) : Sigma.fieldType [u, v] [α, β] p 1 = .app β (.proj `Sigma 0 p) :=
  sigma_fourth α β (.proj `Sigma 0 p)

/-- A pair of types is never a proposition. -/
theorem sigma_never_prop (pg : ProjGuardPolicy) : projStructNeverProp pg (Sigma.sort.inst [u, v]) := by
  cases pg with
  | strictNeverZero => exact fun ls => by simp [Sigma, VLevel.inst, VLevel.eval]
  | semEqZero => exact fun h => by simpa [Sigma, VLevel.inst, VLevel.eval] using congrFun h []

variable (wf : u.WF U) (wf' : v.WF U) (declared : Sigma.DeclaredIn E)
include wf wf' declared

/-- `p ≡ q : Sigma α β` gives `p.0 ≡ q.0 : α`. -/
theorem sigma_fst (p q : Expr) (l : VLevel) :
    Added pg E eqs U safety
      [typed (sigma u v α β) (.sort (.succ (.max u v))), p ≡ q : sigma u v α β, typed α (.sort l)]
      (.proj `Sigma 0 p ≡ .proj `Sigma 0 q : α) := by
  have := Added.field (pg := pg) (eqs := eqs) (U := U) (safety := safety) (ls := [u, v]) (params := [α, β])
    (indices := []) (e := p) (e' := q) (i := 0) (l := l) (v := .zero) declared (Sigma.stands_of_written rfl rfl)
    (by decide) (by decide) rfl rfl rfl rfl
    (List.forall_mem_cons.mpr ⟨wf, List.forall_mem_singleton.mpr wf'⟩) (sigma_never_prop pg)
  rw [sigma_first] at this
  exact this

/-- `p ≡ q : Sigma α β` gives `p.1 ≡ q.1 : β p.0`. -/
theorem sigma_snd (p q : Expr) (l : VLevel) :
    Added pg E eqs U safety
      [typed (sigma u v α β) (.sort (.succ (.max u v))), p ≡ q : sigma u v α β,
        typed (.app β (.proj `Sigma 0 p)) (.sort l)]
      (.proj `Sigma 1 p ≡ .proj `Sigma 1 q : .app β (.proj `Sigma 0 p)) := by
  have := Added.field (pg := pg) (eqs := eqs) (U := U) (safety := safety) (ls := [u, v]) (params := [α, β])
    (indices := []) (e := p) (e' := q) (i := 1) (l := l) (v := .zero) declared (Sigma.stands_of_written rfl rfl)
    (by decide) (by decide) rfl rfl rfl rfl
    (List.forall_mem_cons.mpr ⟨wf, List.forall_mem_singleton.mpr wf'⟩) (sigma_never_prop pg)
  rw [sigma_second] at this
  exact this

omit wf wf'

/-- `(Sigma.mk α β a b).1 ≡ b : β a`. -/
theorem sigma_snd_mk (a b : Expr) :
    Added pg E eqs U safety
      [typed (.proj `Sigma 1 (mk u v α β a b)) (.app β a), typed b (.app β a),
        typed α (.sort (.succ u)), typed β (.forallE α (.sort (.succ v))), typed a α, typed b (.app β a)]
      (.proj `Sigma 1 (mk u v α β a b) ≡ b : .app β a) := by
  have := Added.constructed (pg := pg) (eqs := eqs) (U := U) (safety := safety) (ls := [u, v]) (args := [α, β, a, b])
    (a := b) (A := .app β a) (i := 1) declared (by decide) rfl rfl rfl
  have second : Sigma.argType [u, v] [α] = .forallE α (.sort (.succ v)) := by
    show Expr.forallE (α.liftN 0) _ = _
    rw [Expr.liftN_zero]
    rfl
  have third : Sigma.argType [u, v] [α, β] = α := substArgs_outer α [β]
  have arguments : [α, β, a, b].mapIdx (fun n arg => typed arg (Sigma.argType [u, v] ([α, β, a, b].take n))) =
      [typed α (.sort (.succ u)), typed β (Sigma.argType [u, v] [α]), typed a (Sigma.argType [u, v] [α, β]),
        typed b (Sigma.argType [u, v] [α, β, a])] := rfl
  rw [arguments, second, third, sigma_fourth] at this
  exact this

/-- `p ≡ Sigma.mk α β p.0 p.1 : Sigma α β`. -/
theorem sigma_eta (p : Expr) :
    Added pg E eqs U safety
      [typed p (sigma u v α β), typed (mk u v α β (.proj `Sigma 0 p) (.proj `Sigma 1 p)) (sigma u v α β)]
      (p ≡ mk u v α β (.proj `Sigma 0 p) (.proj `Sigma 1 p) : sigma u v α β) :=
  .eta (ls := [u, v]) (params := [α, β]) declared rfl rfl rfl rfl

end Pair

/-! ## Derivations on the page -/

/-- A variable has the type that the context gives it. -/
theorem variable_typed {Γ : List LocalDecl} {i : ℕ} {A : Expr} (h : LocalTyLookup Γ i A) :
    Derives pg E eqs U safety Γ.length (hyps Γ) (typed (.bvar i) A) :=
  derives_core.var (derivable_assumes _ _ _ (lookup_mem h))

theorem sort_typed {n : ℕ} {H : List J} (l : VLevel) (wf : l.WF U) :
    Derives pg E eqs U safety n H (typed (.sort l) (.sort (.succ l))) :=
  derives_core.sortEq (derives_level wf wf rfl)

/-- `let x : Type := Prop; x`. -/
def letProp : Expr := .letE type prop (.bvar 0)

/-- **`let x : Type := Prop; x` has the type `Type`.** -/
theorem let_typed : derives pg E eqs U safety source ⟨(0 : ℕ), [], typed letProp type⟩ :=
  derives_source.mpr (derives_extended.letE (sort_typed (.succ .zero) trivial) (sort_typed .zero trivial)
    (variable_typed (Γ := [.ldecl type prop]) .zeroL))

/-- **`let x : Type := Prop; x` is `Prop`.** -/
theorem let_unfolds : derives pg E eqs U safety source ⟨(0 : ℕ), [], letProp ≡ prop : type⟩ :=
  derives_source.mpr (derives_extended.zeta (sort_typed .zero trivial)
    (variable_typed (Γ := [.ldecl type prop]) .zeroL))

/-- The environment `E` has the two constants that the declaration of `And` installs. -/
structure HasAnd (E : Env) : Prop where
  type : E.lookup `And = some (.inductInfo `And 0 (.forallE prop (.forallE prop prop)) 2 0 0 [`And] [`And.intro]
    false false false)
  ctor : E.lookup `And.intro = some (.ctorInfo `And.intro 0 And.ctorType `And 0 2 2 false)

theorem and_ctorType_closed : And.ctorType.ClosedN 0 :=
  ⟨trivial, trivial, (by decide : 1 < 2), (by decide : 1 < 3), ⟨trivial, (by decide : 3 < 4)⟩, (by decide : 2 < 4)⟩

theorem HasAnd.declared (h : HasAnd E) : And.DeclaredIn E :=
  ⟨⟨_, _, _, _, h.type⟩, ⟨_, h.ctor⟩, rfl, ⟨trivial, trivial, trivial⟩, and_ctorType_closed⟩

/-- The environment `andEnv` that Lean's declaration of `And` builds (`admit_and`) has them. -/
theorem and_installed : HasAnd andEnv where
  type := andEnv_lookup_And
  ctor := Env.lookup_foldl_extend_of_mem (E := Env.empty) and_nodup
    (ci := .ctorInfo `And.intro 0 And.ctorType `And 0 2 2 false) (.tail _ (.head _))

theorem and_declared : And.DeclaredIn andEnv := and_installed.declared

section Conjunction

variable {n : ℕ} {H : List J} (declared : HasAnd E)
include declared

/-- `And a b : Prop`. -/
theorem and_formed {a b : Expr} (ha : Derives pg E eqs U safety n H (typed a prop))
    (hb : Derives pg E eqs U safety n H (typed b prop)) : Derives pg E eqs U safety n H (typed (and a b) prop) :=
  derives_core.app (B := prop) (derives_core.app (B := .forallE prop prop)
    (derives_added (.constant (ls := []) (ms := []) declared.type ⟨nofun, nofun⟩ ⟨trivial, trivial, trivial⟩
      (by decide) rfl rfl) nofun) ha) hb

/-- `And.intro : (a b : Prop) → a → b → And a b`. -/
theorem intro_typed : Derives pg E eqs U safety n H (typed (.const `And.intro []) And.ctorType) :=
  derives_added (.constant (ls := []) (ms := []) declared.ctor ⟨nofun, nofun⟩ and_ctorType_closed (by decide) rfl rfl)
    nofun

/-- The context `a b : Prop, h : a, k : b`. -/
def proofs : List LocalDecl := [.cdecl (.bvar 1), .cdecl (.bvar 1), .cdecl prop, .cdecl prop]

/-- **A projection of a pair reduces**: `a b : Prop, h : a, k : b ⊢ (And.intro a b h k).0 ≡ h : a`. -/
theorem projection_reduces : derives pg E eqs U safety source ⟨proofs.length, hyps proofs,
    .proj `And 0 (intro (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)) ≡ .bvar 1 : .bvar 3⟩ := by
  have a : Derives pg E eqs U safety proofs.length (hyps proofs) (typed (.bvar 3) prop) :=
    variable_typed (.succ (.succ (.succ .zeroC)))
  have b : Derives pg E eqs U safety proofs.length (hyps proofs) (typed (.bvar 2) prop) :=
    variable_typed (.succ (.succ .zeroC))
  have h : Derives pg E eqs U safety proofs.length (hyps proofs) (typed (.bvar 1) (.bvar 3)) :=
    variable_typed (.succ .zeroC)
  have k : Derives pg E eqs U safety proofs.length (hyps proofs) (typed (.bvar 0) (.bvar 2)) :=
    variable_typed .zeroC
  have pair : Derives pg E eqs U safety proofs.length (hyps proofs)
      (typed (intro (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)) (and (.bvar 3) (.bvar 2))) :=
    derives_core.app (derives_core.app (derives_core.app (derives_core.app (intro_typed declared) a) b) h) k
  have projection := derives_added (and_left declared.declared _ _ _ _) (List.forall_mem_cons.mpr
    ⟨and_formed declared a b, List.forall_mem_cons.mpr ⟨pair, List.forall_mem_singleton.mpr a⟩⟩)
  exact derives_source.mpr (derives_added (and_left_intro declared.declared _ _ _ _)
    (List.forall_mem_cons.mpr ⟨projection, List.forall_mem_cons.mpr ⟨h, List.forall_mem_cons.mpr ⟨a,
      List.forall_mem_cons.mpr ⟨b, List.forall_mem_cons.mpr ⟨h, List.forall_mem_singleton.mpr k⟩⟩⟩⟩⟩))

/-- The context `a b : Prop, p : And a b`. -/
def pairs : List LocalDecl := [.cdecl (and (.bvar 1) (.bvar 0)), .cdecl prop, .cdecl prop]

/-- **A pair is the constructor of its projections**: `a b : Prop, p : And a b ⊢ p ≡ And.intro a b p.0 p.1`. -/
theorem pair_is_intro : derives pg E eqs U safety source ⟨pairs.length, hyps pairs,
    .bvar 0 ≡ intro (.bvar 2) (.bvar 1) (.proj `And 0 (.bvar 0)) (.proj `And 1 (.bvar 0)) :
      and (.bvar 2) (.bvar 1)⟩ := by
  have a : Derives pg E eqs U safety pairs.length (hyps pairs) (typed (.bvar 2) prop) :=
    variable_typed (.succ (.succ .zeroC))
  have b : Derives pg E eqs U safety pairs.length (hyps pairs) (typed (.bvar 1) prop) :=
    variable_typed (.succ .zeroC)
  have p : Derives pg E eqs U safety pairs.length (hyps pairs) (typed (.bvar 0) (and (.bvar 2) (.bvar 1))) :=
    variable_typed .zeroC
  have first := derives_added (and_left declared.declared _ _ _ _) (List.forall_mem_cons.mpr
    ⟨and_formed declared a b, List.forall_mem_cons.mpr ⟨p, List.forall_mem_singleton.mpr a⟩⟩)
  have second := derives_added (and_right declared.declared _ _ _ _) (List.forall_mem_cons.mpr
    ⟨and_formed declared a b, List.forall_mem_cons.mpr ⟨p, List.forall_mem_singleton.mpr b⟩⟩)
  have pair : Derives pg E eqs U safety pairs.length (hyps pairs)
      (typed (intro (.bvar 2) (.bvar 1) (.proj `And 0 (.bvar 0)) (.proj `And 1 (.bvar 0)))
        (and (.bvar 2) (.bvar 1))) :=
    derives_core.app (derives_core.app (derives_core.app (derives_core.app (intro_typed declared) a) b) first) second
  exact derives_source.mpr (derives_added (and_eta declared.declared _ _ _)
    (List.forall_mem_cons.mpr ⟨p, List.forall_mem_singleton.mpr pair⟩))

end Conjunction

/-! ## The dependent pair, declared -/

/-- The declaration `structure Sigma.{u,v} {α : Type u} (β : α → Type v) where fst : α, snd : β fst`. -/
def sigmaDecl : InductDecl where
  uvars := 2
  params := Sigma.signature
  types := [{ name := `Sigma, type := Expr.forallTel Sigma.signature (.sort Sigma.sort), indices := [],
              level := Sigma.sort,
              ctors := [⟨`Sigma.mk, Sigma.signature,
                [⟨.bvar 1, .bvar 1, .succ (.param 0), .nonrecursive⟩,
                  ⟨.app (.bvar 1) (.bvar 0), .app (.bvar 1) (.bvar 0), .succ (.param 1), .nonrecursive⟩], []⟩] }]

/-- The environment that the declaration builds. -/
def sigmaEnv : Env := (Block.blockInfos sigmaDecl false).foldl Env.extend Env.empty

/-- Its equations. -/
def sigmaEqs : Equation → Prop := fun q => (fun _ => False) q ∨ q ∈ Block.blockEqns sigmaDecl false

theorem sigma_names : (Block.blockInfos sigmaDecl false).map ConstInfo.name =
    [`Sigma, `Sigma.mk, recName `Sigma] := rfl

theorem sigma_distinct : ((Block.blockInfos sigmaDecl false).map ConstInfo.name).Nodup := by
  rw [sigma_names]
  simp [recName]

theorem sigma_not_quotient : ∀ ci ∈ Block.blockInfos sigmaDecl false, isQuotFamily ci.name = false := by
  rw [← List.forall_mem_map (f := ConstInfo.name) (P := fun n => isQuotFamily n = false), sigma_names]
  simp [recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]

/-- The declaration passes the check of Lean's admission. -/
theorem sigma_checked : Block.checkB true Env.empty ((Block.typeInfos sigmaDecl false).foldl Env.extend Env.empty)
    .safe 8 sigmaDecl = true := by
  rw [Env.foldl_extend_empty]
  decide +kernel

/-- **The declaration is admitted** from the empty environment. -/
theorem sigma_admitted (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep true pg policy (Env.empty, fun _ => False) (sigmaEnv, sigmaEqs) :=
  .ofCheckB sigma_checked (by decide +kernel) nofun sigma_not_quotient (fun _ _ => rfl) sigma_distinct

/-- **It declares `Sigma`.** -/
theorem sigma_declared : Sigma.DeclaredIn sigmaEnv :=
  StructureDecl.declaredIn_block (d := 0)
    (Block.checkB_wf (pg := .strictNeverZero) (eqs := sigmaEqs) sigma_checked fun _ => True) sigma_distinct
    ((sigma_admitted .strictNeverZero {}).envClosed envClosed_empty) rfl (by decide) rfl

/-- The context `α : Type, β : α → Type, p : Sigma α β`. -/
def dependent : List LocalDecl :=
  [.cdecl (sigma .zero .zero (.bvar 1) (.bvar 0)), .cdecl (.forallE (.bvar 0) type), .cdecl type]

/-- **The type of the second projection mentions the first**: `α : Type, β : α → Type, p : Sigma α β ⊢ p.1 : β p.0`. -/
theorem second_typed : derives pg sigmaEnv sigmaEqs U safety source ⟨dependent.length, hyps dependent,
    typed (.proj `Sigma 1 (.bvar 0)) (.app (.bvar 1) (.proj `Sigma 0 (.bvar 0)))⟩ := by
  have wf : VLevel.WF U .zero := trivial
  have α : Derives pg sigmaEnv sigmaEqs U safety dependent.length (hyps dependent) (typed (.bvar 2) type) :=
    variable_typed (.succ (.succ .zeroC))
  have β : Derives pg sigmaEnv sigmaEqs U safety dependent.length (hyps dependent)
      (typed (.bvar 1) (.forallE (.bvar 2) type)) := variable_typed (.succ .zeroC)
  have p : Derives pg sigmaEnv sigmaEqs U safety dependent.length (hyps dependent)
      (typed (.bvar 0) (sigma .zero .zero (.bvar 2) (.bvar 1))) := variable_typed .zeroC
  have former : Derives pg sigmaEnv sigmaEqs U safety dependent.length (hyps dependent)
      (typed (.const `Sigma [.zero, .zero])
        (.forallE type (.forallE (.forallE (.bvar 0) type) (.sort (.succ (.max .zero .zero)))))) :=
    derives_added (.constant (ls := [.zero, .zero]) (ms := [.zero, .zero])
        (Env.lookup_foldl_extend_of_mem (E := Env.empty) sigma_distinct (.head _)) ⟨nofun, nofun⟩
        ⟨trivial, ⟨Nat.one_pos, trivial⟩, trivial⟩ (by decide) rfl rfl)
      (List.forall_mem_cons.mpr ⟨derives_level wf wf rfl, List.forall_mem_singleton.mpr (derives_level wf wf rfl)⟩)
  have formed : Derives pg sigmaEnv sigmaEqs U safety dependent.length (hyps dependent)
      (typed (sigma .zero .zero (.bvar 2) (.bvar 1)) (.sort (.succ (.max .zero .zero)))) :=
    derives_core.app (derives_core.app former α) β
  have first := derives_added (sigma_fst _ _ wf wf sigma_declared _ _ _)
    (List.forall_mem_cons.mpr ⟨formed, List.forall_mem_cons.mpr ⟨p, List.forall_mem_singleton.mpr α⟩⟩)
  exact derives_source.mpr (derives_added (sigma_snd _ _ wf wf sigma_declared _ _ _)
    (List.forall_mem_cons.mpr ⟨formed, List.forall_mem_cons.mpr
      ⟨p, List.forall_mem_singleton.mpr (derives_core.app β first)⟩⟩))

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Examples
