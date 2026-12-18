module

public import Mettapedia.Languages.Lean.Spec.NestedCopies

/-!
# Recognizing nested applications, parameters and residual indices
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

/-- A nested application consists of the key shared across constructors
and its remaining, site-specific indices. -/
structure Occurrence where
  container : Container
  indices : List Expr

def Occurrence.original (k : Nat) (o : Occurrence) : Expr :=
  appN (.const o.container.name o.container.levels)
    (o.container.args.map (·.liftN k) ++ o.indices)

def Occurrence.image (src : InductDecl) (k : Nat) (n : Name) (o : Occurrence) : Expr :=
  appN (.const n (VLevel.params src.uvars)) (bvarsFrom k src.nparams ++ o.indices)

/-- Split at the installed parameter count, not the arity of the source.
Indices may use the local telescope. Parameters may not. -/
def occurrence (E : Env) (src : InductDecl) (k : Nat) (e : Expr) :
    Except Error (Option Occurrence) :=
  let (f, xs) := e.unApp
  match f with
  | .const I us =>
    match E.lookup I with
    | some (.inductInfo _ _ _ np ..) =>
      if np ≤ xs.length ∧ (xs.take np).any (·.mentions src.typeNames) = true then
        match lowerArgs k (xs.take np) with
        | some args => .ok (some ⟨⟨I,us,args⟩, xs.drop np⟩)
        | none => .error .localParameter
      else .ok none
    | _ => .ok none
  | _ => .ok none

private theorem appN_unApp (e : Expr) : appN e.unApp.1 e.unApp.2 = e := by
  induction e with
  | app f a ih => simp only [unApp, appN_append, appN_cons, appN_nil, ih]
  | _ => rfl

variable {E : Env} {src : InductDecl} {k : Nat} {e : Expr} {o : Occurrence}

/-- At any depth, a match determines the original term exactly.
In particular no argument or index has been dropped or exchanged. -/
theorem occurrence_sound (h : occurrence E src k e = .ok (some o)) :
    e = o.original k ∧
    (o.container.args.map (·.liftN k)).any (·.mentions src.typeNames) = true ∧
    ∃ n U T ni nn all cs recFlag reflFlag unsafeFlag,
      E.lookup o.container.name = some (.inductInfo n U T o.container.args.length
        ni nn all cs recFlag reflFlag unsafeFlag) := by
  have reassemble := appN_unApp e
  unfold occurrence at h
  generalize e.unApp = p at h reassemble
  obtain ⟨f, xs⟩ := p
  cases f <;> try cases h
  case const I us =>
    simp only at h reassemble
    split at h
    · next n U T np ni nn all cs recFlag reflFlag unsafeFlag lookup =>
      split at h
      · next active =>
        split at h
        · next args hargs =>
          cases h
          have eq := lowerArgs_iff.mp hargs
          have len : args.length = np := by
            have := congrArg List.length eq
            simpa [List.length_take, Nat.min_eq_left active.1] using this.symm
          change e = appN (.const I us) (args.map (·.liftN k) ++ xs.drop np) ∧
            (args.map (·.liftN k)).any (·.mentions src.typeNames) = true ∧ _
          rw [← eq, List.take_append_drop]
          exact ⟨reassemble.symm, active.2, n, U, T, ni, nn, all, cs,
            recFlag, reflFlag, unsafeFlag, by simpa [len] using lookup⟩
        · cases h
      · cases h
    · cases h

/-- The parameter boundary is the only one at which a key is formed. -/
theorem occurrence_at {n I : Name} {U ni nn : Nat} {T : Expr} {all cs : List Name}
    {recFlag reflFlag unsafeFlag : Bool} (k : Nat) (us : List VLevel)
    (args indices : List Expr)
    (lookup : E.lookup I = some (.inductInfo n U T args.length ni nn all cs
      recFlag reflFlag unsafeFlag))
    (active : args.any (·.mentions src.typeNames) = true) :
    occurrence E src k (appN (.const I us) (args ++ indices)) =
      match lowerArgs k args with
      | some ys => .ok (some ⟨⟨I,us,ys⟩, indices⟩)
      | none => .error .localParameter := by
  simp [occurrence, unApp_appN, unApp, lookup, active]

theorem occurrence_iff :
    occurrence E src k e = .ok (some o) ↔
    e = o.original k ∧
    (o.container.args.map (·.liftN k)).any (·.mentions src.typeNames) = true ∧
    ∃ n U T ni nn all cs recFlag reflFlag unsafeFlag,
      E.lookup o.container.name = some (.inductInfo n U T o.container.args.length
        ni nn all cs recFlag reflFlag unsafeFlag) := by
  refine ⟨occurrence_sound, ?_⟩
  rintro ⟨rfl, active, n, U, T, ni, nn, all, cs, recFlag, reflFlag, unsafeFlag, lookup⟩
  rw [Occurrence.original, occurrence_at k _ _ _ (by rw [List.length_map]; exact lookup) active,
    (lowerArgs_iff (ys := o.container.args) (k := k)).mpr rfl]

/-- Even a well-scoped local variable is illegal in an active parameter. -/
theorem occurrence_local {n I : Name} {U ni nn : Nat} {T : Expr} {all cs : List Name}
    {recFlag reflFlag unsafeFlag : Bool} {args : List Expr} {i : Nat} {a : Expr}
    (us : List VLevel) (indices : List Expr)
    (lookup : E.lookup I = some (.inductInfo n U T args.length ni nn all cs
      recFlag reflFlag unsafeFlag))
    (active : args.any (·.mentions src.typeNames) = true) (hi : i < k)
    (mem : a ∈ args) (uses : a.hasLooseBVar i = true) :
    occurrence E src k (appN (.const I us) (args ++ indices)) = .error .localParameter := by
  rw [occurrence_at k us args indices lookup active, lowerArgs_refuses_local hi mem uses]

/-- Sharing is structural equality of the installed name, levels and the
whole lowered parameter vector. -/
def sameKey (C D : Container) : Bool :=
  nameEqB C.name D.name && decide (C.levels = D.levels) && decide (C.args = D.args)

theorem sameKey_iff {C D : Container} : sameKey C D = true ↔ C = D := by
  cases C
  cases D
  simp [sameKey, nameEqB_iff, and_assoc]

def resolve (rs : List Request) (C : Container) : Except Error Name :=
  match rs.find? (sameKey C ·.container) with
  | some r => .ok r.temporary
  | none => .error .missingCopy

theorem resolve_sound {rs : List Request} {C : Container} {n : Name}
    (h : resolve rs C = .ok n) : Request.mk C n ∈ rs := by
  unfold resolve at h
  split at h
  · next r hr =>
    have eq : sameKey C r.container = true := List.find?_some (p := fun x : Request => sameKey C x.container) hr
    obtain rfl := sameKey_iff.mp eq
    cases h
    exact List.mem_of_find?_eq_some hr
  · cases h

end Mettapedia.Languages.Lean.Spec.Nested
