module

public import Mettapedia.Languages.MeTTa.Relay.TransparentComparison

/-!
# A proof can mention a declaration without using its body

A reading interprets transparent names by their bodies and leaves
other names as variables. If we decide to unfold fewer definitions,
the old reading factors through the new one by a typed substitution.
The substitution depends on the earlier choices in the telescope.
It is not a renaming, even for a closed module.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.PartialTransparency

open SignatureFormation TransparentComparison
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization

variable {s v t : Frame} {Q : Rules Tower.Head} {p r : Reading s}
    {bs cs : List Binding} {out : Reading v}

/-- All assignments are compared before any observation of a term. -/
def Factors (Q : Rules Tower.Head) (p r : Reading s) :=
  ∃ σ, SubstMor Q p.target r.target σ ∧ subComp σ p.assign = r.assign

theorem Factors.refl (Q : Rules Tower.Head) (r : Reading s) : Factors Q r r :=
  ⟨ids, SubstMor.identity _, funext fun _ => subst_ids _⟩

theorem Factors.trans {w : Reading s} (h : Factors Q p r) (g : Factors Q r w) :
    Factors Q p w := by
  obtain ⟨σ, f, e⟩ := h
  obtain ⟨τ, k, d⟩ := g
  refine ⟨subComp τ σ, k.compose f, ?_⟩
  rw [← d, ← e]
  funext j
  exact (subst_subComp τ σ (p.assign j)).symm

theorem Factors.seal (h : Factors Q p r) (d : Binding) (A x y : Tm Tower.Head s.size)
    (value : Typed Q r.target (subst r.assign y) (subst r.assign A)) :
    Factors Q (p.add {d with opaqueBody := true} A x) (r.add d A y) := by
  obtain ⟨σ, typed, agree⟩ := h
  cases hd : d.opaqueBody
  · have supplied : Typed Q r.target (subst r.assign y) (subst σ (subst p.assign A)) := by
      rwa [subst_subComp, agree]
    simp only [Reading.add, hd, Bool.false_eq_true, ite_false, ite_true]
    refine ⟨consSub (subst r.assign y) σ, typed.cons _ supplied, ?_⟩
    funext j
    refine Fin.cases ?_ ?_ j
    · rfl
    intro i
    simpa [subComp] using congrFun agree i
  · simp only [Reading.add, hd, ite_true]
    refine ⟨liftSub σ, ?_, ?_⟩
    · have lifted := typed.lift (subst p.assign A)
      rwa [subst_subComp, agree] at lifted
    · exact (liftSub_subComp σ p.assign).trans (congrArg liftSub agree)

/-- Local policy can hide an implementation but cannot reveal a sealed one. -/
def restrict (use : DeclName → Bool) (d : Binding) : Binding :=
  {d with opaqueBody := d.opaqueBody || !(use d.name)}

variable (use : DeclName → Bool)

theorem Factors.add (h : Factors Q p r) (d : Binding) (A x : Tm Tower.Head s.size)
    (value : Typed Q r.target (subst r.assign x) (subst r.assign A)) :
    Factors Q (p.add (restrict use d) A x) (r.add d A x) := by
  cases hd : d.opaqueBody || !(use d.name) with
  | true =>
    let assign : Bool → Reading (s.add d.name A) := fun flag =>
      p.add {d with opaqueBody := flag} A x
    change Factors Q (assign (d.opaqueBody || !(use d.name))) _
    rw [hd]
    exact h.seal d A x x value
  | false =>
    have hidden : d.opaqueBody = false := (Bool.or_eq_false_iff.mp hd).1
    have hu : use d.name = true := by simpa [hidden] using hd
    obtain ⟨σ, typed, agree⟩ := h
    simp only [restrict, Reading.add, hu, hidden, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
    refine ⟨σ, typed, ?_⟩
    change subComp σ (consSub (subst p.assign x) p.assign) =
      consSub (subst r.assign x) r.assign
    rw [subComp_consSub, subst_subComp, agree]

/-- Interpret the same checked block with fewer transparent positions.
The result includes the well-formed residual context and the typed map
that recovers every original assignment at once. -/
theorem project (expanded : Expand Q s r bs v out) (start : r.Valid Q)
    (localOk : p.Valid Q) (initial : Factors Q p r) :
    ∃ partialView, Expand Q s p (bs.map (restrict use)) v partialView ∧
      partialView.Valid Q ∧ Factors Q partialView out := by
  induction expanded with
  | nil => exact ⟨p, .nil, localOk, initial⟩
  | @cons s r d ds B z u v out fresh ty body Bty lvl zty _ ih =>
    have formed : IsType Q s.context B.erase := ⟨_,lvl,Bty.erase⟩
    have link := initial.add use d B.erase z.erase (zty.erase.substitute start.2)
    obtain ⟨endView, rest, valid, done⟩ := ih
      (Reading.add_valid start d formed zty.erase)
      (Reading.add_valid localOk (restrict use d) formed zty.erase) link
    refine ⟨endView, ?_, valid, done⟩
    rw [List.map_cons]
    exact .cons fresh ty body Bty lvl zty rest

/-- Exact equality of the written computations that were exposed.
The actual value stored behind any other type can change. -/
def Compatible (a b : Binding) :=
  SameInterface (restrict use a) (restrict use b)

/-- Reusing a selected context at another admitted implementation. -/
theorem after_edit {dest : Reading t} (start : r.Valid Q)
    (article : Expand Q s r (bs.map (restrict use)) v out)
    (target : Expand Q s r cs t dest)
    (same : List.Forall₂ (Compatible use) bs cs) :
    ∃ client : Reading t, (⟨v,out⟩ : Sigma Reading) = ⟨t,client⟩ ∧ Factors Q client dest := by
  obtain ⟨client, other, _, factor⟩ := project use target start start (.refl Q r)
  have both : List.Forall₂ SameInterface (bs.map (restrict use)) (cs.map (restrict use)) := by
    clear target article other
    induction same with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih
  exact ⟨client, article.independent other both, factor⟩

/-- Judgments in a partial reading commute with selecting an
implementation, not just with renaming its variables. -/
theorem Factors.typed {x A : Tm Tower.Head s.size} (h : Factors Q p r)
    (source : Typed Q p.target (subst p.assign x) (subst p.assign A)) :
    Typed Q r.target (subst r.assign x) (subst r.assign A) := by
  obtain ⟨σ, ok, assigns⟩ := h
  simpa only [subst_subComp, assigns] using source.substitute ok

theorem Factors.equal {x y A : Tm Tower.Head s.size} (h : Factors Q p r)
    (source : Equal Q p.target (subst p.assign x) (subst p.assign y) (subst p.assign A)) :
    Equal Q r.target (subst r.assign x) (subst r.assign y) (subst r.assign A) := by
  obtain ⟨σ, ok, assigns⟩ := h
  simpa only [subst_subComp, assigns] using source.substitute ok

theorem Factors.agrees {c : Comparison} (h : Factors Q p r) (src : Agrees Q s p c) :
    Agrees Q s r c := by
  obtain ⟨hl,hr,x,y,A,l,k,u,proved⟩ := src
  exact ⟨hl,hr,x,y,A,l,k,u,h.equal proved⟩

theorem reuse {dest : Reading t} (start : r.Valid Q)
    (article : Expand Q s r (bs.map (restrict use)) v out)
    (target : Expand Q s r cs t dest)
    (same : List.Forall₂ (Compatible use) bs cs) {c : Comparison}
    (checked : Agrees Q v out c) : Agrees Q t dest c := by
  obtain ⟨client, sameFrame, factor⟩ := after_edit use start article target same
  apply factor.agrees
  let property : Sigma Reading → Prop := fun pair => Agrees Q pair.1 pair.2 c
  exact (congrArg property sameFrame).mp checked

end Mettapedia.Languages.MeTTa.Relay.PartialTransparency
