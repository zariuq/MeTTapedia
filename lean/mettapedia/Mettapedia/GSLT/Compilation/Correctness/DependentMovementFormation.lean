module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementEquations

/-!
# Typing the actual child requests

Every call produced by an authored rule contributes its full typing
requirements to the parent. This matters for an identity path, whose
empty edge list alone places no constraint on the middle object.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open ParametricDecode (Hypothesis)

def Includes (f : Tasks ds) := ∀ q ∈ f.children, q.requirements ⊆ f.checks

def Secures (p : Branch ds m) : Prop :=
  ∀ {n} (σ : Assignment m n) (Γ : Context n) hs, Includes (p σ Γ hs)

theorem one_secures (g : Goal ds m) : Secures (one g) := by
  intro n σ Γ hs q h
  obtain rfl := List.mem_singleton.mp h
  exact List.Subset.refl _

theorem guard_secures (g : Goal ds m) : Secures (Guard.ask g) := by
  intro n σ Γ hs q h
  obtain rfl := List.mem_singleton.mp h
  exact List.subset_append_left ..

theorem together_secures (ps : List (Branch ds m)) (h : ∀ p ∈ ps, Secures p) :
    Secures (together ps) := by
  intro n σ Γ hs q member
  simp only [together,Tasks.all,List.flatMap_map,List.mem_flatMap] at member ⊢
  obtain ⟨p,hp,child⟩ := member
  exact fun _ typed => List.mem_flatMap.mpr ⟨p,hp,h p hp σ Γ hs q child typed⟩

theorem fresh_secures (a : Term m) (p : Branch ds (m+1)) (h : Secures p) : Secures (fresh a p) := by
  intro n σ Γ hs q mem t typed
  exact List.mem_cons_of_mem _ (h (liftSub σ) (Γ.snoc (subst σ a)) (hs.map Call.weaken) q mem typed)

theorem assuming_secures (x : Call ds m) (p : Branch ds m) (h : Secures p) :
    Secures (assuming x p) := by
  intro n σ Γ hs q mem t typed
  exact List.mem_append_right _ (h σ Γ (x.atSub σ :: hs) q mem typed)

theorem entry_secures (a ys : Term m) (j : Nat) (p : Branch ds (m+1)) (h : Secures p) :
    Secures (entry a ys j p) := by
  intro n σ Γ hs q mem t typed
  unfold entry at mem ⊢
  dsimp only at mem ⊢
  split at mem
  · rename_i v _
    simp only
    exact List.mem_cons_of_mem _ (h (Fin.cases v σ) Γ hs q mem typed)
  · contradiction

theorem visit_secures (k) (a xs : Term m) (p : Nat → Branch ds (m+1)) (h : ∀ j, Secures (p j)) :
    ∀ {n} (σ : Assignment m n) (Γ : Context n) hs spine, Includes (visit k a xs p σ Γ hs spine) := by
  intro n σ Γ hs spine q mem t typed
  unfold visit at mem ⊢
  dsimp only at mem ⊢
  apply List.mem_append_right
  split at mem
  · split at mem
    · rename_i same
      rw [ite_eq_left same]
      simp only [members,Tasks.all,List.flatMap_map,List.mem_flatMap] at mem
      obtain ⟨v,hv,child⟩ := mem
      apply List.mem_append_right
      simp only [Tasks.all,List.flatMap_map,List.mem_flatMap]
      exact ⟨v,hv,h v.2 (Fin.cases v.1 σ) Γ hs q child typed⟩
    · contradiction
  · contradiction

theorem each_secures (k) (a xs : Term m) (p : Nat → Branch ds (m+1)) (h : ∀ j, Secures (p j)) :
    Secures (each k a xs p) :=
  fun σ Γ hs => visit_secures k a xs p h σ Γ hs _

theorem eachApplied_secures (k) (a xs : Term m) (p : Nat → Branch ds (m+1))
    (h : ∀ j, Secures (p j)) : Secures (eachApplied k a xs p) :=
  fun σ Γ hs => visit_secures k a xs p h σ Γ hs _

variable (e : Entry) (guess : Suggestions)

theorem below_secures (k ends x y) (bs : List TypeExpr) (s : Scope m) (p : Branch ds m)
    (read : below e ds guess k ends x y bs s = @some (Branch ds m) p) : Secures p := by
  induction bs generalizing m with
  | nil =>
    simp only [below,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨_,_,_,_,g,_,eq⟩ := read
    rw [← eq]
    exact guard_secures g
  | cons a rest ih =>
    simp only [below,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨t,_,q,h,eq⟩ := read
    rw [← eq]
    exact fresh_secures t q (ih _ _ h)

def Checked (ds : Signature) (p : Hypothesis TypeExpr) : Prop :=
  ∀ {n} (s : Scope n) (b : Branch ds n), premise e ds guess s p = @some (Branch ds n) b → Secures b

theorem perMember_secures {ys : List String} {n : Nat} {s : Scope n}
    {read : {k : Nat} → Scope k → Option (Branch ds k)} {b : Nat → Branch ds n}
    (ok : perMember ds ys s read = some b)
    (body : ∀ {k} (s : Scope k) (b : Branch ds k), read s = @some (Branch ds k) b → Secures b)
    (j : Nat) : Secures (b j) := by
  induction ys generalizing n with
  | nil =>
    simp only [perMember,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨c,seen,rfl⟩ := ok
    exact body s c seen
  | cons y ys ih =>
    unfold perMember at ok
    split at ok <;> try contradiction
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨k,a⟩,_,ok⟩ := ok
    cases k <;> try contradiction
    simp only [pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨c,seen,rfl⟩ := ok
    exact entry_secures _ _ _ _ (ih seen)

theorem all_checked {ps : List (Hypothesis TypeExpr)}
    (children : ∀ p ∈ ps, Checked e guess ds p)
    (s : Scope m) (b : Branch ds m) (ok : premises e ds guess s ps = @some (Branch ds m) b) :
    Secures b := by
  induction ps generalizing b with
  | nil =>
    simp only [premises,Option.some.injEq] at ok
    rw [← ok]
    exact together_secures [] (fun _ h => by contradiction)
  | cons x xs ih =>
    simp only [premises,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨a,yes,tail,seen,eq⟩ := ok
    rw [← eq]
    apply together_secures
    intro w h
    rcases List.mem_cons.mp h with rfl | other
    · exact children _ List.mem_cons_self s _ yes
    · obtain rfl := List.mem_singleton.mp other
      exact ih (fun p h => children p (List.mem_cons_of_mem _ h)) _ seen

theorem checked (p : Hypothesis TypeExpr) : Checked e guess ds p := by
  induction p using Movements.move.induct with
  | case1 =>
    intro n s b ok
    simp only [premise,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨q,_,eq⟩ := ok
    rw [← eq]
    exact one_secures (.judgment q)
  | case2 x a body ih =>
    intro n s b ok
    simp only [premise,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨domain,_,q,h,eq⟩ := ok
    rw [← eq]
    exact fresh_secures domain q (all_checked e guess ih _ _ h)
  | case3 fact body ih =>
    intro n s b ok
    simp only [premise,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨h,_,q,yes,eq⟩ := ok
    rw [← eq]
    exact assuming_secures h q (all_checked e guess ih _ _ yes)
  | case4 =>
    intro n s b ok
    rw [premise] at ok
    exact below_secures e guess _ _ _ _ _ s _ ok
  | case5 =>
    intro n s b ok
    simp only [premise,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨v,_,x,_,a,_,t,_,eq⟩ := ok
    rw [← eq]
    exact guard_secures (.absent ⟨a,v⟩ ⟨t,x⟩)
  | case6 c x p ih =>
    intro n s b ok
    cases value : s.collection c with
    | none => simp [premise,value] at ok
    | some row =>
      obtain ⟨xs,k,a⟩ := row
      simp only [premise,value,bind,pure,Option.bind_some,Option.bind_eq_some_iff,
        Option.some.injEq] at ok
      obtain ⟨q,h,eq⟩ := ok
      rw [← eq]
      exact eachApplied_secures _ _ _ q (perMember_secures h fun s b => ih s b)

open Hosting.Premises CallReturn
open _root_.Relation (EqvGen ReflTransGen)

variable (T : Theory)

theorem secures (i : T.Index) : Secures (T.atIndex i).premises := by
  obtain ⟨current,_,c,p,_,_,ps,g,seen,_,eq⟩ := written _ _ _ (T.occurred i)
  rw [← eq]
  exact all_checked current _ (fun h _ => checked _ _ h) _ _ seen

theorem opened_children (D : Query T → Prop) {q : Query T} (src : InstanceAt T D q) :
    Valid T.entry q.requirements ∧
    InstanceAt T (fun r => Valid T.entry r.requirements ∧ D r) q := by
  obtain ⟨i,n,Γ,hs,σ,rfl,ready,formation,children⟩ := src
  refine ⟨fun t mem => formation t (List.mem_append_left _ (List.mem_append_right _ mem)),
    i,n,Γ,hs,σ,rfl,ready,formation,?_⟩
  intro child mem
  exact ⟨fun t h => formation t (List.mem_append_right _ (secures T i σ Γ hs child mem h)),
    children child mem⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
