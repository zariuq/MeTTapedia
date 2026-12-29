module

public import Mettapedia.OSLF.Syntax.OccurrenceSubstitution
public import Mettapedia.OSLF.Syntax.EquationalQuotient

/-!
# Balanced equation schemas

Separate the ambient variables of a metavariable assignment from the
ordinary schema variables. Test the two sides at these distinct slots
before supplying any substitution. This is necessary and sufficient for
invariance of every free multiplicity throughout the equation closure.

An equation without metavariable occurrences has an exact finite syntax
test even when it is declared in a theory with higher-order schemata.
The syntax test allows a variable any multiplicity common to both sides.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Occurrences

variable {S : Signature} {M : List (MetaArity S)} {Θ Γ Δ : Ctx S} {c s : S.Srt}

/-- Give each ambient slot and each schema slot its own variable. -/
def separated (body : ContextualAssignment S M Θ) (t : Term (withMetas S M) Γ s) :
    Term S (Θ ++ Γ) s :=
  ContextualAssignment.instantiate body (fun _ x => .var (injPrefix Θ x))
    (fun _ y => .var (weakenVar Θ y)) t

theorem bind_separated (body : ContextualAssignment S M Θ) (a : Sub S Θ Δ) (σ : Sub S Γ Δ)
    (t : Term (withMetas S M) Γ s) :
    bind (ContextualAssignment.joinSub a σ) (separated body t) =
      ContextualAssignment.instantiate body a σ t := by
  simp only [separated,ContextualAssignment.bind_instantiate,bind,
    ContextualAssignment.joinSub_prefix,ContextualAssignment.joinSub_ambient]

/-- Test the generators with ordinary variables still free. The body of
a metavariable can use an argument any number of times. -/
def BalancedAxiom (e : EqAxiom S M) : Prop :=
  ∀ {Θ : Ctx S} (body : ContextualAssignment S M Θ),
    profile (separated body e.lhs) = profile (separated body e.rhs)

def Balanced (E : List (EqAxiom S M)) : Prop := ∀ i : Fin E.length, BalancedAxiom (E.get i)

variable {E : List (EqAxiom S M)}

theorem BalancedAxiom.instances {e : EqAxiom S M} (h : BalancedAxiom e)
    (body : ContextualAssignment S M Θ) (a : Sub S Θ Δ) (σ : Sub S e.ctx Δ) :
    profile (ContextualAssignment.instantiate body a σ e.lhs) =
      profile (ContextualAssignment.instantiate body a σ e.rhs) := by
  simpa only [bind_separated] using profile_bind (h body) (ContextualAssignment.joinSub a σ)

mutual

theorem count_eq (balanced : Balanced E) :
    ∀ {Γ : Ctx S} {c s : S.Srt} (x : Var Γ c) {t u : Term S Γ s},
      EqClosure E t u → countVar x t = countVar x u
  | _, _, _, x, _, _, .ax i body a σ =>
    congrFun (congrFun (BalancedAxiom.instances (e := E.get i) (balanced i) body a σ) _) x
  | _, _, _, _, _, _, .refl _ => rfl
  | _, _, _, x, _, _, .symm h => (count_eq balanced x h).symm
  | _, _, _, x, _, _, .trans h k => (count_eq balanced x h).trans (count_eq balanced x k)
  | _, _, _, x, _, _, .cong _ h => count_args_eq balanced x h

theorem count_args_eq (balanced : Balanced E) :
    ∀ {Γ : Ctx S} {c : S.Srt} (x : Var Γ c) {ars : List (List S.Srt × S.Srt)} {u v : Args S ars Γ},
      EqArgs E u v → countVarArgs x u = countVarArgs x v
  | _, _, _, _, _, _, .nil => rfl
  | _, _, x, _, _, _, .cons (bs := bs) h k =>
    congrArg₂ Nat.add (count_eq balanced (weakenVar bs x) h) (count_args_eq balanced x k)

end

theorem Balanced.holes (h : Balanced E) {K L : Term S (c :: Γ) s} (eq : EqClosure E K L) :
    holeCount K = holeCount L := count_eq h .zero eq

theorem balanced_iff : Balanced E ↔
    ∀ {Γ : Ctx S} {s : S.Srt} {t u : Term S Γ s}, EqClosure E t u → profile t = profile u := by
  constructor
  · intro h Γ s t u eq
    exact funext fun _ => funext fun x => count_eq h x eq
  · intro inv i Θ body
    exact inv (.ax i body (fun _ x => .var (injPrefix Θ x)) (fun _ y => .var (weakenVar Θ y)))

/-- Testing hole counts in every scope already detects every imbalance. -/
theorem balanced_iff_holes : Balanced E ↔
    ∀ {Γ : Ctx S} {c s : S.Srt} {K L : Term S (c :: Γ) s}, EqClosure E K L → holeCount K = holeCount L := by
  constructor
  · exact fun h => h.holes
  · intro inv
    apply balanced_iff.mpr
    intro Γ s t u eq
    funext c x
    exact (count_as_hole x t).symm.trans
      ((inv (eqClosure_rename (expose x) eq)).trans (count_as_hole x u))

section Ordinary

theorem weaken_extended (x : Var Γ c) (bs : Ctx S) :
    weakenVar (S := withMetas S M) bs x = weakenVar (S := S) bs x := by
  induction bs with
  | nil => rfl
  | cons _ bs ih => exact congrArg Var.succ ih

mutual

theorem count_ordinary (body : ContextualAssignment S M Θ) :
    ∀ {Γ Δ : Ctx S} {c s : S.Srt} (a : Sub S Θ Δ) (σ : Sub S Γ Δ)
      (x : Var Δ c) (t : Term (withMetas S M) Γ s), usesMeta t = false →
      countVar x (ContextualAssignment.instantiate body a σ t) = dot (profile t) (column σ x)
  | _, _, _, _, _, σ, x, .var y, _ =>
    (dot_unit (S := withMetas S M) (column (S := S) σ x) y).symm
  | _, _, _, _, a, σ, x, .op (.inl _) args, h => count_ordinary_args body a σ x args h
  | _, _, _, _, _, _, _, .op (.inr _) _, h => by contradiction

theorem count_ordinary_args (body : ContextualAssignment S M Θ) :
    ∀ {Γ Δ : Ctx S} {c : S.Srt} {ars : List (List S.Srt × S.Srt)}
      (a : Sub S Θ Δ) (σ : Sub S Γ Δ) (x : Var Δ c) (args : Args (withMetas S M) ars Γ),
      usesMetaArgs args = false →
      countVarArgs x (ContextualAssignment.instantiateArgs body a σ args) =
        dot (fun _ y => countVarArgs y args) (column σ x)
  | _, _, _, _, _, σ, x, .nil, _ => (dot_zero (column σ x)).symm
  | _, _, _, _, a, σ, x, .cons (bs := bs) h t, clear => by
    simp only [usesMetaArgs,Bool.or_eq_false_iff] at clear
    rw [ContextualAssignment.instantiateArgs,countVarArgs,
      count_ordinary body _ _ _ _ clear.1,count_ordinary_args body a σ x t clear.2]
    erw [dot_lift σ x bs (profile (S := withMetas S M) h)]
    refine (dot_add (fun _ y => countVar (S := withMetas S M) (weakenVar (S := S) bs y) h)
      (fun _ y => countVarArgs (S := withMetas S M) y t) (column (S := S) σ x)).symm.trans ?_
    apply congrArg (fun u => dot u (column σ x))
    funext r y
    exact congrArg (fun z => countVar z h + countVarArgs y t) (weaken_extended (M := M) y bs).symm

end

theorem ordinary_slot (body : ContextualAssignment S M Θ) (x : Var Γ c)
    (t : Term (withMetas S M) Γ s) (clear : usesMeta t = false) :
    countVar (weakenVar Θ x) (separated body t) = countVar (S := withMetas S M) x t := by
  have same (r : S.Srt) (y : Var Γ r) :
      sameVar (S := S) (weakenVar Θ x) (weakenVar Θ y) = sameVar (S := S) x y := by
    clear body
    induction Θ with
    | nil => rfl
    | cons _ Θ ih => exact ih
  rw [separated,count_ordinary body _ _ _ _ clear]
  refine Eq.trans ?_ (dot_unit_right (S := S) (profile (S := withMetas S M) t) x)
  apply congrArg (dot (profile t))
  funext r y
  simp only [column,countVar,same]

/-- An open assignment exists even for a sort with no closed terms. -/
def resultSlot : (schema : List (MetaArity S)) → (i : Fin schema.length) →
    Var (schema.map Prod.snd) (schema.get i).2
  | [], i => nomatch i
  | _ :: _, ⟨0,_⟩ => .zero
  | _ :: ms, ⟨i+1,h⟩ => .succ (resultSlot ms ⟨i,Nat.lt_of_succ_lt_succ h⟩)

def freshBodies (schema : List (MetaArity S)) : ContextualAssignment S schema (schema.map Prod.snd) :=
  fun i => .var (weakenVar (schema.get i).1 (resultSlot schema i))

theorem ordinary_iff (e : EqAxiom S M) (left : usesMeta e.lhs = false) (right : usesMeta e.rhs = false) :
    BalancedAxiom e ↔ profile e.lhs = profile e.rhs := by
  constructor
  · intro h
    funext c x
    exact (ordinary_slot (freshBodies M) x e.lhs left).symm.trans
      ((congrFun (congrFun (h (freshBodies M)) c) (weakenVar _ x)).trans
        (ordinary_slot (freshBodies M) x e.rhs right))
  · intro same Θ body
    funext c x
    simp only [profile,separated,count_ordinary body _ _ _ _ left,count_ordinary body _ _ _ _ right,same]

/-- Raw syntax counts ignore the multiplicities chosen by a metavariable body. -/
def rawBalanced (E : List (EqAxiom S M)) : Bool :=
  E.all fun e => equalWeights (profile e.lhs) (profile (S := withMetas S M) e.rhs)

theorem check_iff (ordinary : ∀ i : Fin E.length,
    usesMeta (E.get i).lhs = false ∧ usesMeta (E.get i).rhs = false) :
    rawBalanced E = true ↔ Balanced E := by
  rw [rawBalanced,List.all_eq_true]
  constructor
  · intro h i
    exact (ordinary_iff _ (ordinary i).1 (ordinary i).2).mpr
      ((equalWeights_iff ..).mp (h _ (List.get_mem E i)))
  · intro h e member
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
    exact (equalWeights_iff ..).mpr ((ordinary_iff _ (ordinary i).1 (ordinary i).2).mp (h i))

theorem check_plain (E : List (EqAxiom S [])) : rawBalanced E = true ↔ Balanced E :=
  check_iff fun _ => ⟨usesMeta_nil _,usesMeta_nil _⟩

/-- Decide ordinary equations and defer genuine metavariable calls. -/
def check? (E : List (EqAxiom S M)) : Option Bool :=
  if E.all (fun e => !(usesMeta e.lhs || usesMeta e.rhs)) then some (rawBalanced E) else none

theorem check_exact {b : Bool} (answered : check? E = some b) : Balanced E ↔ b = true := by
  unfold check? at answered
  split at answered
  · rename_i plain
    cases answered
    refine (check_iff fun i => ?_).symm
    simpa using List.all_eq_true.mp plain _ (List.get_mem E i)
  · contradiction

end Ordinary

end Mettapedia.OSLF.Binding.Occurrences
