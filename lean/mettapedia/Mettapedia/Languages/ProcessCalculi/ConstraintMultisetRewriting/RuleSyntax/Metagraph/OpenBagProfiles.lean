module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagVariants

/-! # Name-invariant observations of open bag states
A protected variable keeps its public name. A selected private variable
is observed by its position in the shared list of anchors. Other private
variables are blank. This is a rejection filter, not an equality test. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagProfiles
open Mettapedia.Logic.LP UnificationRenaming NameAlignment OpenBagVariants
variable {σ : LPSignature}

def tag {V : Type} [DecidableEq V] (F : Finset V) (anchors : List V) (v : V) : V ⊕ Nat :=
  if v ∈ F then .inl v else .inr (anchors.idxOf v)

private theorem index_map {V : Type} [DecidableEq V] (e : Equiv.Perm V) (v : V) (as_ : List V) :
    (as_.map e).idxOf (e v) = as_.idxOf v := by
  induction as_ with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = v
    · subst a; simp
    · have diff : e a ≠ e v := fun eq => h (e.injective eq)
      simp [h,diff,ih]

theorem tag_transport [DecidableEq σ.vars] (F : Finset σ.vars) (e : Equiv.Perm σ.vars)
    (fixed : Fixes e F) (as_ : List σ.vars) (v : σ.vars) :
    tag F (as_.map e) (e v) = tag F as_ v := by
  simp only [tag,fixed_iff F fixed,index_map]; split
  · rw [fixed v ‹_›]
  · rfl

def view [DecidableEq σ.vars] (F : Finset σ.vars) (as_ : List σ.vars) (xs : List (Term σ)) :=
  xs.map (Term.renameVars (tag F as_))

private theorem paint (f : σ.vars → σ.vars) {W : Type} (col : σ.vars → W) (t : Term σ) :
    (rename f t).renameVars col = t.renameVars (col ∘ f) := by
  induction t with
  | var | const => rfl
  | app f args ih => simp only [rename_app,Term.renameVars_app,ih]

theorem view_transport [DecidableEq σ.vars] {F : Finset σ.vars} {xs ys : List (Term σ)} {e : Equiv.Perm σ.vars}
    (h : Transports F xs ys e) {as_ bs : List σ.vars} (agrees : as_.map e = bs) :
    (view F as_ xs).Perm (view F bs ys) := by
  subst bs
  have p := h.2.map (Term.renameVars (tag F (as_.map e)))
  have eq : tag F (as_.map e) ∘ e = tag F as_ := funext (tag_transport F e h.1 as_)
  have fm : Term.renameVars (tag F (as_.map e)) ∘ rename (σ := σ) e = Term.renameVars (tag F as_) := by
    funext t; change (rename e t).renameVars _ = _
    rw [paint,eq]
  simpa only [view,List.map_map,fm] using p

/-- Only atoms actually containing the selected name contribute to its
incidence profile. Preserve their constructors, ports and multiplicity. -/
def incidence [DecidableEq σ.vars] (F : Finset σ.vars) (xs : List (Term σ)) (v : σ.vars) :=
  view F [v] (xs.filter fun t => decide (v ∈ t.freeVars))

theorem incidence_transport [DecidableEq σ.vars] {F : Finset σ.vars} {xs ys : List (Term σ)}
    {e : Equiv.Perm σ.vars} (h : Transports F xs ys e) (v : σ.vars) :
    (incidence F xs v).Perm (incidence F ys (e v)) := by
  unfold incidence
  apply view_transport (e := e) _ (by rfl)
  refine ⟨h.1,?_⟩
  have test (t : Term σ) : e v ∈ (rename e t).freeVars ↔ v ∈ t.freeVars := by
    rw [StructuralTestRenaming.mem_freeVars_rename]; simp
  simpa only [List.filter_map,Function.comp_def,test] using
    h.2.filter (fun t => decide (e v ∈ t.freeVars))

def closed (t : Term σ) := (occurrences t).isEmpty

theorem word_rename (f : σ.vars → σ.vars) (t : Term σ) :
    occurrences (rename f t) = (occurrences t).map f := by
  induction t with
  | var | const => rfl
  | app c args ih => simp [occurrences,ih,List.map_flatMap]

theorem closed_rename (f : σ.vars → σ.vars) (t : Term σ) : closed (rename f t) = closed t := by
  simp [closed,word_rename]

theorem closed_unchanged [DecidableEq σ.vars] (e : Equiv.Perm σ.vars) (t : Term σ)
    (h : closed t = true) : rename e t = t := by
  apply ProtectedTermVariants.fixes_terms
  intro v m
  have nil_ := List.isEmpty_iff.mp h
  have inside := (used t v).mpr m
  simp [nil_] at inside

/-- Closed atoms cannot correlate with a private name in another root.
They may be compared once by the ordinary counted store. -/
theorem split_closed [DecidableEq σ.vars] (F : Finset σ.vars) (xs ys : List (Term σ)) (e : Equiv.Perm σ.vars) :
    Transports F xs ys e ↔
      (xs.filter closed).Perm (ys.filter closed) ∧
      Transports F (xs.filter (fun t => !closed t)) (ys.filter (fun t => !closed t)) e := by
  have same : (xs.filter closed).map (rename e) = xs.filter closed := by
    conv_rhs => rw [← List.map_id (l := xs.filter closed)]
    exact List.map_congr_left (fun t m => closed_unchanged e t (List.mem_filter.mp m).2)
  have on_ : (xs.map (rename e)).filter closed = xs.filter closed := by
    simpa [List.filter_map,Function.comp_def,closed_rename] using same
  have off_ : (xs.map (rename e)).filter (fun t => !closed t) =
      (xs.filter (fun t => !closed t)).map (rename e) := by
    simp [List.filter_map,Function.comp_def,closed_rename]
  constructor
  · intro h
    exact ⟨on_ ▸ h.2.filter closed,h.1,off_ ▸ h.2.filter (fun t => !closed t)⟩
  · rintro ⟨rigid,fixed,loose⟩
    refine ⟨fixed,?_⟩
    have parts := (on_ ▸ rigid : ((xs.map (rename e)).filter closed).Perm (ys.filter closed))
    have others := (off_ ▸ loose : ((xs.map (rename e)).filter (fun t => !closed t)).Perm _)
    exact (List.filter_append_perm (p := closed) _).symm.trans ((parts.append others).trans (List.filter_append_perm ..))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagProfiles
