module

public import Mettapedia.OSLF.Syntax.LinearContexts

/-!
# The derivative under binding arguments

Enumerate in the argument's own scope. A candidate can be returned
outside a binder prefix exactly when its redex strengthens past that
prefix. Exchange moves the distinguished hole past the binders while
the untouched siblings are weakened. This retains redexes from the
outer scope at arbitrary depth without treating an occurrence of a
bound variable as an outer term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DeepPositions

variable {S : Signature} {Γ : Ctx S} {c s : S.Srt} {bs : List S.Srt}
    {as : List (List S.Srt × S.Srt)} {head : Term S (bs ++ Γ) s}

/-- Plugging after crossing a binding slot weakens only the redex. -/
theorem plug_exch (K : Term S (c :: (bs ++ Γ)) s) (r : Term S Γ c) :
    bind (liftSub (extend r) bs) (rename (LinCtx.exch c bs) K) =
      inst K (rename (LinCtx.under S bs) r) := by
  rw [bind_rename,inst]
  congr 1
  funext a v
  cases v with
  | zero => exact liftSub_weakenVar (extend r) .zero bs
  | succ x => exact liftSub_extend_liftRen_succ r bs a x

/-- An argument position with a witness that its redex came from the
ambient context. -/
def here (p : LinearRedexPosition S (bs ++ Γ) s head) (tail : Args S as Γ)
    (r : Term S Γ p.carrier) (origin : rename (LinCtx.under S bs) r = p.redex) :
    ArgsPosition S ((bs,s) :: as) Γ (.cons head tail) where
  carrier := p.carrier
  ctxt := .cons (rename (LinCtx.exch p.carrier bs) p.ctxt) (renameArgs (LinCtx.shift S p.carrier) tail)
  redex := r
  plugs := by
    rw [bindArgs,plug_exch,origin,p.plugs,bindArgs_renameArgs_succ]
  linear := by
    rw [countVarArgs,countVarArgs_renameArgs_succ,Nat.add_zero]
    exact (countVar_rename_of_reflect (LinCtx.exch p.carrier bs) .zero
      (LinCtx.sameVar_exch p.carrier bs) p.ctxt).trans p.linear

def here? (tail : Args S as Γ) (p : LinearRedexPosition S (bs ++ Γ) s head) :
    Option (ArgsPosition S ((bs,s) :: as) Γ (.cons head tail)) :=
  match found : strengthenT (unweakenPrefix S (Γ := Γ) bs) p.redex with
  | none => none
  | some r => some (here p tail r (rename_strengthenT _ _ _ found))

theorem here?_of_origin (tail : Args S as Γ) (p : LinearRedexPosition S (bs ++ Γ) s head)
    (r : Term S Γ p.carrier) (origin : rename (LinCtx.under S bs) r = p.redex) :
    here? tail p = some (here p tail r origin) := by
  have found : strengthenT (unweakenPrefix S (Γ := Γ) bs) p.redex = some r :=
    origin ▸ strengthenT_rename (unweakenPrefix S bs) r
  unfold here?
  split <;> rename_i result <;> rw [found] at result <;> cases result
  rfl

theorem here?_iff (tail : Args S as Γ) (p : LinearRedexPosition S (bs ++ Γ) s head) :
    (here? tail p).isSome = true ↔ ∃ r : Term S Γ p.carrier, rename (LinCtx.under S bs) r = p.redex := by
  constructor
  · intro ok
    unfold here? at ok
    split at ok
    · contradiction
    · rename_i r h
      exact ⟨r,rename_strengthenT _ _ _ h⟩
  · rintro ⟨r,h⟩
    rw [here?_of_origin tail p r h]
    rfl

mutual

/-- All one-hole decompositions whose redex inhabits the input scope. -/
def positions : {Γ : Ctx S} → {s : S.Srt} → (t : Term S Γ s) → List (LinearRedexPosition S Γ s t)
  | _, _, .var x => [rootPosition (.var x)]
  | _, _, .op o args => rootPosition (.op o args) :: (arguments args).map (opPosition o)

def arguments : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → (args : Args S as Γ) →
    List (ArgsPosition S as Γ args)
  | _, _, .nil => []
  | _, _, .cons (bs := bs) h t =>
    (positions h).filterMap (here? (bs := bs) t) ++ (arguments t).map (argsThere h)

end

theorem root_mem (t : Term S Γ s) : rootPosition t ∈ positions t := by
  cases t <;> simp [positions]

/-- A structural context determines a position as soon as its plug is known. -/
def position (K : LinCtx S c Γ s) (r : Term S Γ c) (t : Term S Γ s) (eq : inst K.toTerm r = t) :
    LinearRedexPosition S Γ s t :=
  { carrier := c,ctxt := K.toTerm,redex := r,plugs := eq,linear := K.holeCount_toTerm }

def argument (K : LinArgs S c Γ as) (r : Term S Γ c) (t : Args S as Γ)
    (eq : bindArgs (extend r) (LinCtx.toArgs K) = t) : ArgsPosition S as Γ t :=
  ⟨c,LinCtx.toArgs K,r,eq,LinCtx.countVarArgs_toArgs K⟩

mutual

theorem structural : ∀ {Γ : Ctx S} {c s : S.Srt} (K : LinCtx S c Γ s)
    (r : Term S Γ c) (t : Term S Γ s) (eq : inst K.toTerm r = t),
    position K r t eq ∈ positions t
  | _, _, _, .hole, r, _, rfl => root_mem r
  | _, _, _, .op o ks, r, _, rfl => by
    change position (.op o ks) r (.op o (bindArgs (extend r) (LinCtx.toArgs ks))) _ ∈
      positions (.op o (bindArgs (extend r) (LinCtx.toArgs ks)))
    rw [positions]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,structural_args ks r _ rfl,rfl⟩)

theorem structural_args : ∀ {Γ : Ctx S} {c : S.Srt} {as : List (List S.Srt × S.Srt)}
    (K : LinArgs S c Γ as) (r : Term S Γ c) (t : Args S as Γ)
    (eq : bindArgs (extend r) (LinCtx.toArgs K) = t),
    argument K r t eq ∈ arguments t
  | _, _, _, .here (bs := bs) K tail, r, .cons a rest, eq => by
    have parts := eq
    rw [LinCtx.toArgs,bindArgs,plug_exch,bindArgs_renameArgs_succ] at parts
    injection parts with _ _ _ _ hd tl
    subst rest
    rw [arguments,List.mem_append]
    refine Or.inl (List.mem_filterMap.mpr ⟨_,structural K (rename (LinCtx.under S bs) r) a hd,?_⟩)
    exact here?_of_origin (bs := bs) tail (position K (rename (LinCtx.under S bs) r) a hd) r rfl
  | _, _, _, .there (bs := bs) head tail, r, .cons a rest, eq => by
    have parts := eq
    rw [LinCtx.toArgs,bindArgs,bind_rename_liftRen_succ] at parts
    injection parts with _ _ _ _ hd tl
    subst a
    rw [arguments,List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨_,structural_args tail r rest tl,rfl⟩)

end

/-- Completeness for the existing linear position type at every scope
and sort, with no restriction on the location of the hole. -/
theorem complete (t : Term S Γ s) (p : LinearRedexPosition S Γ s t) : p ∈ positions t := by
  obtain ⟨⟨c,K,r,plugs⟩,one⟩ := p
  obtain ⟨L,rfl⟩ := LinCtx.exists_linCtx_of_holeCount K one
  exact structural L r t plugs

/-- The earlier derivative is included and is exactly the shallow part,
as a predicate on positions. -/
theorem shallow_iff (t : Term S Γ s) (p : LinearRedexPosition S Γ s t) :
    p ∈ deriv t ↔ p ∈ positions t ∧ Shallow p.ctxt :=
  ⟨fun h => ⟨complete t p,deriv_shallow t p h⟩,fun h => deriv_complete t p h.2⟩

end Mettapedia.OSLF.Binding.DeepPositions
