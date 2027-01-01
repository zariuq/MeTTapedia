module

public import Mettapedia.Languages.Lean.Spec.ModuleSurfacePublication

/-!
# Sharing a block after checking its provider

For each visible member the caller resolves the name in one checked
provider and compares the *whole* record or the allowed header. Equal
ordered lists of names and observation bits now suffice, even when
the two clients reached the provider by different paths. The result
commutes with renaming and insertion into a further environment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

variable {r : Revision} {provider e f : Env} {x y : ConstInfo} {xs ys : List ConstInfo}

def Granted (provider : Env) (x : ConstInfo) : Prop :=
  ∃ c, provider.lookup x.name = some c ∧ Presents c x

def code (r : Revision) (x : ConstInfo) := (x.name, offers r x)

theorem exposed_name (r : Revision) (x : ConstInfo) : (exposed r x).name = x.name := by
  cases x <;> cases r <;> rfl

theorem read_code (r : Revision) (x : ConstInfo) :
    code r x = ((exposed r x).name, (exposed r x).deltaValue?.isSome) := by
  rw [exposed_name, offers_exposed]
  rfl

theorem code_iff (a : Granted provider x) (b : Granted provider y) :
    code r x = code r y ↔ exposed r x = exposed r y := by
  constructor
  · intro eq
    obtain ⟨name, same⟩ : x.name = y.name ∧ offers r x = offers r y :=
      Prod.mk.inj eq
    obtain ⟨c, hit, present⟩ := a
    obtain ⟨d, there, showD⟩ := b
    rw [name, there] at hit
    cases hit
    exact present.sufficient showD same
  · intro eq
    rw [read_code, read_code, eq]

theorem block_iff (a : ∀ x ∈ xs, Granted provider x) (b : ∀ y ∈ ys, Granted provider y) :
    xs.map (code r) = ys.map (code r) ↔ xs.map (exposed r) = ys.map (exposed r) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.mem_cons, forall_eq_or_imp] at a b
      simp only [List.map_cons, List.cons.injEq, code_iff a.1 b.1, ih a.2 b.2]

theorem surface_extend (r : Revision) (e : Env) (x : ConstInfo) :
    surface r (e.extend x) = (surface r e).extend (exposed r x) := by
  simp only [surface, Env.extend, exposed_name]
  congr 1
  funext n
  by_cases same : n = x.name <;> simp [same]

theorem surface_install (r : Revision) (e : Env) (xs : List ConstInfo) :
    surface r (xs.foldl Env.extend e) =
      (xs.map (exposed r)).foldl Env.extend (surface r e) := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih, surface_extend]

/-- A common resolution of the aliases is essential. The map can be
arbitrary for this equality, as long as it is the same on both sides. -/
theorem installation (a : ∀ x ∈ xs, Granted provider x) (b : ∀ y ∈ ys, Granted provider y)
    (earlier : surface r e = surface r f) (key : xs.map (code r) = ys.map (code r))
    (redirect : Name → Name) :
    surface r ((xs.map (ConstInfo.rename redirect)).foldl Env.extend e) =
      surface r ((ys.map (ConstInfo.rename redirect)).foldl Env.extend f) := by
  have eq := (block_iff a b).mp key
  have commute (zs : List ConstInfo) :
      (zs.map (ConstInfo.rename redirect)).map (exposed r) =
        (zs.map (exposed r)).map (ConstInfo.rename redirect) := by
    simp only [List.map_map, Function.comp_def, exposed_rename]
  rw [surface_install, surface_install, commute, commute, earlier, eq]

theorem reads (h : surface r e = surface r f) (n : Name) (U : Nat) (s : DefinitionSafety)
    (ls ls' : List VLevel) :
    Check.constJ e U s n ls ls' = Check.constJ f U s n ls ls' ∧
    r.unfoldAt e U s n ls = r.unfoldAt f U s n ls := by
  rw [← typing r e, ← typing r f, ← unfold, ← unfold, h]
  exact ⟨rfl, rfl⟩

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication
