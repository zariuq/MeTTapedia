module

public import Mettapedia.OSLF.Syntax.DerivedSignatureMorphismStrict

/-!
# Generic tests of binding templates

To compare templates, use each slot once at a fresh contextual
generator applied to all its local variables in their declared order.
A left inverse recovers the original template from the test, including
the order of the binding dependencies. The argument works with
arbitrary signatures, including signatures without closed inhabitants.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DerivedSigMor

open ContextualFamily (signature)

variable {S T : Signature} {M : List (MetaArity T)}

/-- A fresh variable for each slot, with exactly that slot's arity. -/
def genericValues (T : Signature) (M : List (MetaArity T)) :
    ContextualAssignment (signature T M.get) M [] :=
  fun i => .op (.inr (.mk i)) (prefixArgs (T := signature T M.get) (M.get i).1)

theorem bind_prefix {Γ Δ : Ctx T} (outer : Sub T Γ Δ) :
    ∀ (bs : Ctx T) (xs : Args T (bs.map (fun b => ([],b))) Δ),
      bindArgs (ContextualAssignment.joinSub (argsToSub xs) outer)
        (prefixArgs (T := T) (Γ := Γ) bs) = xs
  | [],xs => by cases xs; rfl
  | b :: bs, .cons x rest => by
    simp only [prefixArgs,bindArgs,liftSub,bind,ContextualAssignment.joinSub,argsToSub,
      bindArgs_rename]
    exact congrArg (Args.cons x) (bind_prefix outer bs rest)

theorem apply_generic {Γ : Ctx T} (outer : Sub (signature T M.get) [] Γ)
    (i : Fin M.length) (xs : Args (signature T M.get)
      ((M.get i).1.map (fun b => ([],b))) Γ) :
    ContextualAssignment.apply (genericValues T M) i (argsToSub xs) outer =
      .op (.inr (.mk i)) xs := by
  simp only [ContextualAssignment.apply,genericValues,bind]
  rw [bind_prefix]

mutual
/-- Each contextual generator has a unique position. -/
def recover : {Γ : Ctx T} → {s : T.Srt} →
    Term (signature T M.get) Γ s → Term (withMetas T M) Γ s
  | _,_,.var i => .var i
  | _,_,.op (.inl op) xs => .op (.inl op) (recoverArgs xs)
  | _,_,.op (.inr (.mk i)) xs => .op (.inr (.mk i)) (recoverArgs xs)

def recoverArgs : {as : List (MetaArity T)} → {Γ : Ctx T} →
    Args (signature T M.get) as Γ → Args (withMetas T M) as Γ
  | _,_,.nil => .nil
  | _,_,.cons x xs => .cons (recover x) (recoverArgs xs)
end

mutual
theorem recover_instantiate : ∀ {Γ : Ctx T} {s : T.Srt}
    (outer : Sub (signature T M.get) [] Γ) (t : Term (withMetas T M) Γ s),
    recover (ContextualAssignment.instantiate (genericValues T M) outer
      (fun _ i => .var i) (relabel M.get t)) = t
  | _,_,_,.var _ => rfl
  | _,_,outer,.op (.inl op) xs => by
    simp only [relabel,ContextualAssignment.instantiate,recover,recoverArgs_instantiate outer xs]
  | _,_,outer,.op (.inr (.mk i)) xs => by
    simp only [relabel,ContextualAssignment.instantiate,apply_generic,recover,
      recoverArgs_instantiate outer xs]

theorem recoverArgs_instantiate : ∀ {as : List (MetaArity T)} {Γ : Ctx T}
    (outer : Sub (signature T M.get) [] Γ) (xs : Args (withMetas T M) as Γ),
    recoverArgs (ContextualAssignment.instantiateArgs (genericValues T M) outer
      (fun _ i => .var i) (relabelArgs M.get xs)) = xs
  | _,_,_,.nil => rfl
  | _,_,outer,.cons (bs := bs) x xs => by
    simp only [relabelArgs,ContextualAssignment.instantiateArgs,liftSub_var,recoverArgs]
    exact congrArg₂ Args.cons (recover_instantiate
      (ContextualAssignment.weakenSub (S := signature T M.get) bs outer) x)
      (recoverArgs_instantiate outer xs)
end

variable {s : T.Srt} {as : List (MetaArity T)}

def probe (t : Term (withMetas T M) [] s) : Term (signature T M.get) [] s :=
  fill (genericValues T M) (relabel M.get t)

def probeArgs (xs : Args (withMetas T M) as []) : Args (signature T M.get) as [] :=
  fillArgs (genericValues T M) (relabelArgs M.get xs)

theorem recover_probe (t : Term (withMetas T M) [] s) : recover (probe t) = t := by
  unfold probe fill
  rw [← emptySub_unique (U := signature T M.get) (Δ := []) (fun _ i => .var i)]
  exact recover_instantiate _ t

theorem recover_probeArgs (xs : Args (withMetas T M) as []) :
    recoverArgs (probeArgs xs) = xs := by
  unfold probeArgs fillArgs
  rw [← emptySub_unique (U := signature T M.get) (Δ := []) (fun _ i => .var i)]
  exact recoverArgs_instantiate _ xs

theorem probe_injective : Function.Injective (probe (T := T) (M := M) (s := s)) :=
  Function.LeftInverse.injective recover_probe

theorem probeArgs_injective : Function.Injective (probeArgs (T := T) (M := M) (as := as)) :=
  Function.LeftInverse.injective recover_probeArgs

/-- Checking a single generic argument tuple is equivalent to checking
all fillings, including those with arbitrary ambient and binding
contexts. The two sides can belong to a signature with no constants. -/
theorem probe_iff (x y : Term (withMetas T M) [] s) :
    probe x = probe y ↔
      ∀ (V : Type) (d : V → MetaArity T) (Γ : Ctx T)
          (values : ContextualAssignment (signature T d) M Γ),
        fill values (relabel d x) = fill values (relabel d y) := by
  constructor
  · intro test
    obtain rfl := probe_injective test
    intros
    rfl
  · intro all
    exact all _ M.get [] (genericValues T M)

theorem probeArgs_iff (xs ys : Args (withMetas T M) as []) :
    probeArgs xs = probeArgs ys ↔
      ∀ (V : Type) (d : V → MetaArity T) (Γ : Ctx T)
          (values : ContextualAssignment (signature T d) M Γ),
        fillArgs values (relabelArgs d xs) = fillArgs values (relabelArgs d ys) := by
  constructor
  · intro test
    obtain rfl := probeArgs_injective test
    intros
    rfl
  · intro all
    exact all _ M.get [] (genericValues T M)

/-- The sort action and one test per operator determine the morphism.
The heterogeneous equality only aligns the dependent target sorts. -/
theorem ext_probes {F G : DerivedSigMor S T}
    (sorts : F.sortMap = G.sortMap)
    (test : ∀ a (o : S.Op a), HEq (probe (F.template o)) (probe (G.template o))) :
    F = G := by
  obtain ⟨f,x⟩ := F
  obtain ⟨g,y⟩ := G
  change f = g at sorts
  subst g
  have templates : @x = @y := by
    funext a o
    exact probe_injective (eq_of_heq (test a o))
  cases templates
  rfl

/-- The same test under a prescribed caller context. -/
def probeAt {Γ : Ctx T} (t : Term (withMetas T M) Γ s) : Term (signature T M.get) Γ s :=
  ContextualAssignment.instantiate (genericValues T M) emptySub (fun _ i => .var i) (relabel M.get t)

theorem probeAt_injective {Γ : Ctx T} :
    Function.Injective (probeAt (T := T) (M := M) (s := s) (Γ := Γ)) := by
  have inverse : Function.LeftInverse recover (probeAt (T := T) (M := M) (s := s) (Γ := Γ)) :=
    fun t => recover_instantiate emptySub t
  exact inverse.injective

section Order
variable (T : Signature) (s : T.Srt)

def inOrder : Term (withMetas T [([s,s],s)]) [s,s] s :=
  .op (.inr (MetaOp.mk (S := T) (M := [([s,s],s)]) ⟨0,Nat.zero_lt_succ 0⟩))
    (.cons (bs := []) (.var .zero) (.cons (bs := []) (.var (.succ .zero)) .nil))

def reversed : Term (withMetas T [([s,s],s)]) [s,s] s :=
  .op (.inr (MetaOp.mk (S := T) (M := [([s,s],s)]) ⟨0,Nat.zero_lt_succ 0⟩))
    (.cons (bs := []) (.var (.succ .zero)) (.cons (bs := []) (.var .zero) .nil))

/-- The formal variable has arity two and both parameters have the
same sort. Swapping them still changes its observation. -/
theorem detects_permutation : probeAt (inOrder T s) ≠ probeAt (reversed T s) := by
  intro same
  have ne := probeAt_injective same
  unfold inOrder reversed at ne
  simp at ne
  cases ne

end Order

end Mettapedia.OSLF.Binding.DerivedSigMor
