module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyPaths
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedSubstitution

/-!
# Opening a constructor does not change the path to a recursive child

Recognize paths on declarations. Traverse the opened field at those
paths. In particular, substituting a family for a type variable in a
data field does not convert it into another recursive field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths

variable {H : Type} {n m : ℕ} (name : DeclName) (arity : ℕ)

/-- Admissible projections of an instantiated field. Unlike a fresh
positivity test this judgment never examines the contents of data. -/
inductive Fits : Shape → {n : ℕ} → Tm H n → Prop where
  | data {n : ℕ} (x : Tm H n) : Fits .data x
  | child {n : ℕ} (args : List (Tm H n)) (count : args.length = arity) :
      Fits .child (applyArgs (.const name) args)
  | each {n : ℕ} {a : Tm H n} {b : Tm H (n+1)} {q : Shape} :
      Fits q b → Fits (.each q) (.pi a b)
  | split {n : ℕ} {a : Tm H n} {b : Tm H (n+1)} {q r : Shape} :
      Fits q a → Fits r b → Fits (.split q r) (.sigma a b)

theorem Fits.substitute {x : Tm H n} {q : Shape} (h : Fits name arity q x)
    (θ : Sub H n m) : Fits name arity q (subst θ x) := by
  induction h generalizing m with
  | data => exact .data _
  | child args count =>
    rw [subst_applyArgs]
    exact .child _ (by simpa using count)
  | each _ ih => exact .each (ih (liftSub θ))
  | split _ _ ih ik => exact .split (ih θ) (ik (liftSub θ))

theorem Plan.fits {x : Tm H n} {q : Shape} {params : ℕ} (plan : Plan name arity params x q) :
    Fits name arity q x := by
  induction plan with
  | data => exact .data _
  | child call =>
    obtain ⟨args,count,_,_⟩ := call
    exact .child args count
  | @each _ _ _ a _ _ ih =>
    cases a with
    | data => exact .data _
    | _ => exact .each ih
  | @split _ _ _ a b _ _ ih ik =>
    cases a <;> cases b <;> first | exact .data _ | exact .split ih ik

theorem after_open {x : Tm H n} {q : Shape} {params : ℕ}
    (read : scan name arity params x = some q) (θ : Sub H n m) :
    Fits name arity q (subst θ x) :=
  Fits.substitute name arity (Plan.fits name arity ((scan_iff ..).mp read)) θ

inductive Route (H : Type) (n : ℕ) where
  | here
  | first (rest : Route H n)
  | second (rest : Route H n)
  | atInput (value : Tm H n) (rest : Route H n)

def Route.map (θ : Sub H n m) : Route H n → Route H m
  | .here => .here
  | .first r => .first (map θ r)
  | .second r => .second (map θ r)
  | .atInput v r => .atInput (subst θ v) (map θ r)

def valid : Shape → Route H n → Bool
  | .child,.here => true
  | .split q _, .first r => valid q r
  | .split _ q, .second r => valid q r
  | .each q, .atInput _ r => valid q r
  | _,_ => false

/-- Return both the opened family application and the projection
which the eliminator uses. Arguments to a function path are data,
not computed by the traversal. Their typing is a separate premise. -/
def follow : Shape → Tm H n → Tm H n → Route H n → Option (Tm H n × Tm H n)
  | .child, t, v, .here => some (t,v)
  | .split q _, .sigma a _, v, .first r => follow q a (.fst v) r
  | .split _ q, .sigma _ b, v, .second r =>
    follow q (inst0 (.fst v) b) (.snd v) r
  | .each q, .pi _ b, v, .atInput x r =>
    follow q (inst0 x b) (.app v x) r
  | _,_,_,_ => none
termination_by _ _ _ r => r

theorem reach {x : Tm H n} {q : Shape} (h : Fits name arity q x)
    (value : Tm H n) (r : Route H n) :
    (follow q x value r).isSome = valid q r := by
  induction r generalizing q x value with
  | here => cases h <;> simp [follow,valid]
  | first r ih =>
    cases h <;> simp [follow,valid]
    exact ih (by assumption) _
  | second r ih =>
    cases h <;> simp [follow,valid]
    exact ih (Fits.substitute name arity (by assumption) (subst0 (.fst value))) _
  | atInput v r ih =>
    cases h <;> simp [follow,valid]
    exact ih (Fits.substitute name arity (by assumption) (subst0 v)) _

theorem natural {x : Tm H n} {q : Shape} (h : Fits name arity q x)
    (value : Tm H n) (r : Route H n) (θ : Sub H n m) :
    follow q (subst θ x) (subst θ value) (r.map θ) =
      (follow q x value r).map (fun p => (subst θ p.1,subst θ p.2)) := by
  induction r generalizing q x value with
  | here => cases h <;> simp [follow,Route.map]
  | first r ih =>
    cases h <;> simp [subst,follow,Route.map]
    exact ih (by assumption) (.fst value)
  | second r ih =>
    cases h <;> simp [subst,follow,Route.map]
    rename_i a b l q h1 h2
    have sub : Fits name arity b (inst0 (.fst value) q) :=
      Fits.substitute name arity h2 (subst0 (.fst value))
    simpa only [subst_inst0,subst] using ih sub (.snd value)
  | atInput v r ih =>
    cases h <;> simp [subst,follow,Route.map]
    rename_i a b q h
    have sub : Fits name arity a (inst0 v q) := Fits.substitute name arity h (subst0 v)
    simpa only [subst_inst0,subst] using ih sub (.app value v)

theorem no_invention {x : Tm H n} {q : Shape} (h : Fits name arity q x)
    {value target child : Tm H n} {r : Route H n}
    (visited : follow q x value r = some (target,child)) :
    ∃ args : List (Tm H n), args.length = arity ∧ applyArgs (.const name) args = target := by
  induction r generalizing q x value with
  | here =>
    cases h <;> simp [follow] at visited
    rename_i args count
    exact ⟨args,count,visited.1⟩
  | first _ ih =>
    cases h <;> simp [follow] at visited
    exact ih (by assumption) visited
  | second _ ih =>
    cases h <;> simp [follow] at visited
    exact ih (Fits.substitute name arity (by assumption) (subst0 (.fst value))) visited
  | atInput v _ ih =>
    cases h <;> simp [follow] at visited
    exact ih (Fits.substitute name arity (by assumption) (subst0 v)) visited

/-- Recomputing positions from an instantiated field is not a valid
substitute for retaining them. A parameter supplied with a recursive
type is still an ordinary field. -/
theorem rescan_changes (n : ℕ) :
    let a : Tm ℕ 1 := .var 0
    let θ : Sub ℕ 1 0 := fun _ => .const name
    scan name 0 0 a = some .data ∧
    Fits name 0 .data (subst θ a) ∧
    scan name 0 0 (subst θ a) = some .child ∧
    follow .data (subst θ a) (.head n) .here = none := by
  intro a θ
  refine ⟨scan_plain _ _ _ (.var _), .data _, ?_, by simp [follow]⟩
  apply scan_child
  exact Application.call [] rfl (by simp) (by simp [HoldsParams])

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths
