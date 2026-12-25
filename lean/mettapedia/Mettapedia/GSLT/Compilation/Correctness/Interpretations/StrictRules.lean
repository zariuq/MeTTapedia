module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PermissionImages
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StructuralInputs
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.QuantifiedImages

/-!
# Open interpretations preserving individual rule applications

A strict interpretation specifies a receiving declaration and a typed
list of formal arguments for each source declaration. Every premise
must be available after the same substitution, including local uses of
an assumed judgment. The action on positions and providers is checked
separately. Together these data imply the open rule obligations of the
filtered compilation theorem.

The underlying object map can use closed operator bodies. The extra
condition for inequalities and absences is essential here, since an open
inference may prove one of them between terms that no rule mentions. The
image need not pass the same test. It must have a proof.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments IndCompiler.Contextual
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.FamilyInterpretation (RuleObligations)
open Motion (observe Query Branch)
open ConstantExpansion (expandCtx)

variable {A B : Program} {a : ActionOf A B}

/-- A uniform action on open derivations. The hypotheses keep their
order and their multiplicity. -/
def OpenInterpretation (a : ActionOf A B) : Prop :=
  ∀ (ps : List A.Claim) (x : A.Claim), A.system.Derives (· ∈ ps) x →
    B.system.Derives (· ∈ ps.map a.claim) (a.claim x)

theorem OpenInterpretation.obligations {s t : Submission} {u : ActionOf s.program t.program}
    (act : OpenInterpretation u) : RuleObligations s t u.claim := by
  apply RuleObligations.ofImages
  intro q l ps read
  apply (RuleExecution.accepts_iff _ _ t.program.presents _ _).mpr
  exact act ps q (.infer ((s.program.presents _ _).mpr ⟨l,read⟩) (fun _ h => .hyp h))

theorem OpenInterpretation.closed (act : OpenInterpretation a)
    {p : A.Claim} (proved : A.closed p) : B.closed (a.claim p) :=
  (B.derives_iff (· ∈ ([] : List B.Claim)) _).mp
    (act [] p ((A.derives_iff (· ∈ ([] : List A.Claim)) p).mpr proved))

theorem OpenInterpretation.images (act : OpenInterpretation a) (r : Program.Reading B) :
    PositiveImages a r where
  site i _ Γ hs σ ready ok := by
    refine .proved (act.closed (p := ⟨_,ok⟩) (Program.closed_by_instance ?_))
    exact Motion.instance_mono A.root (D := Known a r)
      (fun _ ⟨formed,done,_⟩ => ⟨formed,done⟩)
      ⟨i,_,Γ,hs,σ,rfl,ready⟩
  extra _ _ granted available _ :=
    .proved (act.closed (Program.closed_by_use granted fun p h => (available p h).1))

def ActionOf.incidence (a : ActionOf A B) : Motion.ShapeAction A.root B.root where
  sequent := a.val.sequent
  point := a.val.point
  observe_sequent := a.val.observe
  localFact Γ hs c h := ⟨_,expandCtx a.val.symbols Γ,hs.map a.val.call,a.val.call c,
    List.mem_map_of_mem h,rfl⟩

/-- All the local information required of a strict map of services.
Each selected source position has a receiving position. -/
structure StrictServices (a : ActionOf A B) : Prop extends Services a where
  child : ∀ k (x y : A.Claim), A.child k x.val = some y.val →
    ∃ j, B.child j (a.claim x).val = some (a.claim y).val

theorem StrictServices.granted (h : StrictServices a) (x : A.Claim) (use : A.Use)
    (granted : A.grants x use) :
    ∃ t, B.grants (a.claim x) t ∧ ∀ z ∈ B.premises t, ∃ y ∈ A.premises use, z = a.claim y := by
  rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
  · obtain ⟨j,child⟩ := h.child k center inner (A.central granted)
    refine ⟨.inl (j,a.claim center,before.map a.claim,a.claim inner,after.map a.claim),?_,?_⟩
    · change B.permits _ (j,a.claim center,before.map a.claim,a.claim inner,after.map a.claim) = true
      obtain ⟨_,shape⟩ := Bool.and_eq_true_iff.mp granted
      simp only [Program.permits,List.isEmpty_map]
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true child,?_⟩
      dsimp only at shape
      split at shape
      · rename_i empty
        rw [ite_eq_left empty]
        obtain rfl := of_decide_eq_true shape
        exact decide_eq_true rfl
      · rename_i full
        rw [ite_eq_right full]
        have mapped := a.incidence.aligned_image shape
        simpa [List.map_map,Function.comp_def,ActionOf.incidence,ActionOf.claim] using mapped
    · intro z member
      have inside : z ∈ (before ++ inner :: after).map a.claim := by
        simpa [Program.premises] using member
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp inside
      exact ⟨y,mem,rfl⟩
  · obtain ⟨_,s,t,first,last⟩ := (A.conversion_iff .modulo x law).mp granted
    refine ⟨.inr (.inl (.inl (a.claim law))),?_,?_⟩
    · apply (B.conversion_iff ..).mpr
      exact ⟨rfl,a.val.point s,a.val.point t,by rw [ActionOf.shape,first]; rfl,
        by rw [ActionOf.shape,last]; rfl⟩
    · intro z mem
      exact ⟨law,List.mem_cons_self,List.mem_singleton.mp mem⟩
  · obtain ⟨l,m,qs,ok,origin⟩ := h.row x i j ps granted
    exact ⟨.inr (.inl (.inr (l,m,qs))),ok,origin⟩
  · obtain ⟨n,ok⟩ := h.display x r ⟨fuel,Program.display_iff.mp granted⟩
    exact ⟨.inr (.inr (.inl n,a.claim r)),Program.display_iff.mpr ok,fun z mem =>
      ⟨r,List.mem_cons_self,List.mem_singleton.mp mem⟩⟩
  · obtain ⟨j,ok⟩ := h.field x r i granted
    exact ⟨.inr (.inr (.inr j,a.claim r)),ok,fun z mem =>
      ⟨r,List.mem_cons_self,List.mem_singleton.mp mem⟩⟩

/-- Each permission, including an action surrounded by equations,
has an image from the translated premises. The premises may be
unproved assumptions in the receiving theory. -/
def GrantLifts (a : ActionOf A B) : Prop :=
  ∀ ⦃D : Query B.root → Prop⦄, B.Saturated D → ∀ x use, A.grants x use →
    (∀ y ∈ A.premises use, D (a.val.sequent y.val)) → D (a.val.sequent x.val)

theorem StrictServices.lift (h : StrictServices a) : GrantLifts a := by
  intro D closed x use allowed each
  obtain ⟨next,ok,kept⟩ := h.granted x use allowed
  exact closed.2 (a.claim x) next ok fun z mem => by
    obtain ⟨p,hp,rfl⟩ := kept z mem
    exact each p hp

/-- The receiving declaration and its formal substitution are fixed
before choosing which premises are assumed. -/
structure StrictRules (a : ActionOf A B) where
  atSite : ∀ i, RootTarget a i
  premises : ∀ i (D : Query B.root → Prop),
    Lifts a (fun q => D (a.val.sequent q)) D (A.root.atIndex i).premises
      (instantiate (atSite i).args (B.root.atIndex (atSite i).target).premises)
  negative : ∀ (q : Query A.root) (typed : Motion.Typed A.root q),
    Motion.separated q → B.closed (a.claim ⟨q,typed⟩)
  services : GrantLifts a

namespace StrictRules

variable (f : StrictRules a)

include f

theorem mapped {D : Query B.root → Prop} {q : Query A.root}
    (used : Motion.InstanceAt A.root (fun r => D (a.val.sequent r)) q) :
    Motion.Advance B.root D (a.val.sequent q) := by
  obtain ⟨i,n,Γ,hs,σ,rfl,ready⟩ := used
  let image : DirectRule a i (fun r => D (a.val.sequent r)) D := ⟨f.atSite i,f.premises i D⟩
  have inst := image.at_instance Γ hs σ ready
  have step := Program.instance_image (f := Templates.identity B.root.judgments)
    (by rwa [Templates.identity_sequent]) (Motion.concludes_no_path B.root inst)
  rwa [Templates.identity_sequent] at step

theorem saturated {D : Query B.root → Prop} (closed : B.Saturated D) :
    A.Saturated (fun q => D (a.val.sequent q)) := by
  refine ⟨fun q typed step => ?_,f.services closed⟩
  by_cases apart : Motion.separated q
  · exact f.negative q typed apart D nofun closed.1 closed.2
  · exact closed.1 _ (a.property.sequent typed) (a.incidence.advance_image D
      (fun h => a.property.sequent h) (fun now => absurd now apart) (fun _ _ h => f.mapped h)
      typed step)

theorem consequence {ps : List A.Claim} {x : A.Claim}
    (proof : A.system.Derives (· ∈ ps) x) :
    B.system.Derives (· ∈ ps.map a.claim) (a.claim x) := by
  apply (B.derives_iff _ _).mpr
  intro D facts advance permission
  have stable := f.saturated (D := D) ⟨advance,permission⟩
  exact (A.derives_iff _ _).mp proof _ (fun y mem =>
    facts (a.claim y) (List.mem_map_of_mem mem)) stable.1 stable.2

theorem onOpen : OpenInterpretation a :=
  fun _ _ proof => f.consequence proof

omit f in
theorem obligations {s t : Submission} {u : ActionOf s.program t.program}
    (checked : StrictRules u) : RuleObligations s t u.claim :=
  checked.onOpen.obligations

end StrictRules

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
