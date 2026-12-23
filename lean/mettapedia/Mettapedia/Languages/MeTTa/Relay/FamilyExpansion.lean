module

public import Mettapedia.Languages.MeTTa.Relay.IndexExpansion

/-!
# Opening definitions in a formed family

A row can be interpreted in the new context containing its own
family name. Registering all the rows in order also requires that
the weakened type of every constructor be placed at the right slot
and that no name collide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.IndexExpansion

open SignatureFormation InductionArticle TransparentComparison
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion TypedEquality TypedEquality.Normalization

variable {Q : Rules Tower.Head} {s v w x y : Frame}
    {θ : Bodies Nat} {u : Tower.Head} {params : Nat} {rows : List Entry}

theorem translate_rows {σ : Sub Tower.Head s.size v.size}
    (env : SubstMor Q s.context v.context σ) (names : Aligned s.names v.names θ σ)
    (source : Rows Q u params s x rows y)
    (after : Extension v w)
    (free : ∀ a, resolve x.names a = none → resolve w.names a = none) :
    ∃ z, Rows Q u params v w (rows.map (entry θ)) z := by
  induction source generalizing w with
  | empty => exact ⟨_,.empty⟩
  | @next l t r rest T ρ fresh found sized _ _ _ ih =>
    obtain ⟨lift,ren,seen⟩ := after
    have target := free _ fresh
    let B := rename lift (subst σ T)
    have next : Extension v (w.add r.label B) :=
      (show Extension v w from ⟨lift,ren,seen⟩).trans (.add w target _)
    have remains : ∀ a, resolve (l.add r.label (rename ρ T)).names a = none →
          resolve (w.add r.label B).names a = none := by
      intro a
      by_cases same : a = r.label
      · subst a
        rw [Frame.add,newest l.names _ (free_builtin fresh)]
        simp
      simp only [Frame.add,older _ same,Option.map_eq_none_iff]
      exact free a
    obtain ⟨z,h⟩ := ih next remains
    exact ⟨z,.next target (names.linked.instantiate found) (sized.substitute env) ren seen h⟩

theorem ceiling_expand {n : ℕ} {a : Tm Nat n} {k : Nat}
    (θ : Bodies Nat) (found : ceiling a = some k) :
    ceiling (expand θ a) = some k := by
  induction a with
  | pi _ _ _ ih => exact ih found
  | head => exact found
  | _ => contradiction

theorem translate_family {a : Article} {σ : Sub Tower.Head s.size v.size}
    (env : SubstMor Q s.context v.context σ) (names : Aligned s.names v.names θ σ)
    (source : Family Q s a x) (legal : Valid (present θ a)) :
    ∃ z, Family Q v (present θ a) z := by
  cases source with
  | @intro K level t _ fresh top kind valid hu members =>
    have here := names.pushBoth fresh
    let dest := v.add a.name (subst σ K)
    obtain ⟨z,rs⟩ := translate_rows (v := dest) (env.lift K) here members
        (Extension.start dest) (fun key h => (here.fresh key h).1)
    exact ⟨z,.intro legal (names.fresh _ fresh).1 (ceiling_expand θ top)
      (names.linked.instantiate kind) (valid.substitute env) hu rs⟩

/-- The basis and prefix jointly supply the context for the
expanded family. A checked body of an opaque constant remains abstract. -/
theorem formation {ds : List Binding} {a : Article} {out : Reading v}
    (start : CtxFormed Q s.context) (run : Expand Q s (Reading.initial s) ds v out)
    (source : Family Q v a x) (legal : Valid (openArticle a ds)) :
    ∃ (names : Names out.size) (z : Frame),
      CtxFormed Q out.target ∧
        Family Q ⟨out.size,out.target,names⟩ (openArticle a ds) z := by
  obtain ⟨ids,h⟩ := assigned run
  have ok := run.valid (Reading.initial_valid start)
  obtain ⟨z,typed⟩ := translate_family (v := ⟨out.size,out.target,ids⟩) ok.2 h source legal
  exact ⟨ids,z,ok.1,typed⟩

end Mettapedia.Languages.MeTTa.Relay.IndexExpansion
