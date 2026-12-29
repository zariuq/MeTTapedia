module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RelativeInputs
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PremiseForms
public import Mettapedia.GSLT.Compilation.Correctness.Observations.NamedSorts

/-!
# Rules that act on answers

A question about a path can be answered by a chain of proofs. Where paths
do not compose, no single proof has to exist for it, and a rule that asks
for this path cannot be used although its premise is answered.

A map acts on answers if this does not happen: when the images of the
premises of a derivation are answered, so is the image of its conclusion.
Only the paths that the rules ask for matter. Each has to start, at the
receiver, at a state from which paths compose. Nothing is asked of a path
that is concluded, or of other statements.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments IndCompiler.Contextual
open Motion (observe Query)
open PathPremises (Shape)

/-! ### Answers and proofs at one stage -/

namespace IndCompiler.Contextual.Program

variable {P : Program} {q : P.Claim} {R S : Reading P}

/-- If paths compose from the state where the question starts, an answer
to it is a proof. A question about a step can be answered by a path. -/
theorem Composable.proof (h : P.Composable q) (answer : Reads R q)
    (still : ∀ x y, observe q.val ≠ .step x y) : P.closed q := by
  cases answer with
  | step seen _ => exact absurd seen (still _ _)
  | path seen go => exact ((h _ _ seen).path_answer seen).mp go
  | proved proof => exact proof

/-- Only the answers to questions about steps depend on what a step may be. -/
theorem Reads.rescale (answer : Reads R q) (still : ∀ x y, observe q.val ≠ .step x y) :
    Reads S q := by
  cases answer with
  | step seen _ => exact absurd seen (still _ _)
  | path seen go => exact .path seen go
  | proved proof => exact .proved proof

/-- A named observation can request a whole path. Keep the actual
instantiated call, including the binding context of its two endpoints. -/
def NamedPath (P : Program) (y : Query P.root) : Prop :=
  ∃ (n : Nat) (Γ : Context n) (hs : List (Call P.root.judgments n))
    (c : Call P.root.judgments n) (l r : Motion.Endpoint n),
    Service.observation c = some (.path l r) ∧ y = ⟨n,Γ,hs,.path l r⟩

/-- Only a declared path service can introduce a path at this position. -/
theorem child_kind {k : Program.Key} {x y : Query P.root} (inside : P.child k x = some y)
    (unnamed : ¬ P.NamedPath y) : ∀ s t, observe y ≠ .path s t := by
  rcases k with i | j
  · obtain ⟨_,p,_,_,_,_,inside⟩ := P.at_position inside
    obtain ⟨n,Γ,hs,g⟩ := x
    cases g with
    | step a b =>
      obtain ⟨_,_,_,_,_,_,_,_,under⟩ := Port.child_step.mp inside
      obtain ⟨u,v,shape⟩ := under_step _ under
      obtain ⟨m,Δ,ks,h⟩ := y
      cases h <;> first | (cases shape; done) | nofun
    | equation t u v =>
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := Port.child_equation.mp inside
      nofun
    | _ => simp [Port.child] at inside
  · obtain ⟨s,_,used⟩ := Option.bind_eq_some_iff.mp inside
    obtain ⟨n,Γ,hs,g⟩ := x
    cases g with
    | judgment c =>
      cases types : s.types with
      | projected ts u v =>
        simp only [Service.child,types,bind,pure,Option.bind_eq_some_iff] at used
        obtain ⟨_,_,_,_,_,_,_,_,g,chosen,last⟩ := used
        cases chosen
        cases last
        nofun
      | declared =>
        simp only [Service.child,types,bind,pure,Option.bind_eq_some_iff] at used
        obtain ⟨_,_,_,_,g,chosen,last⟩ := used
        cases last
        obtain ⟨l,r,_,_,⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,rfl⟩⟩ := (Service.observation_iff _ _).mp chosen
        · nofun
        · exact False.elim (unnamed ⟨n,Γ,hs,c,l,r,chosen,rfl⟩)
        · nofun
      | _ => simp [Service.child,types] at used
    | _ => simp [Service.child] at used

private theorem linked_kind {Q X : Type} [DecidableEq X] {read : Q → Shape X} {x z : X}
    {qs : List (Q × Bool)} (h : PathPremises.follows (PathConversion.directed read) x z qs) :
    ∀ q ∈ qs, ∀ a b, read q.1 ≠ .path a b := by
  induction qs generalizing x with
  | nil => nofun
  | cons q qs ih =>
    rw [PathPremises.follows] at h
    split at h
    · contradiction
    · rename_i edge
      refine List.forall_mem_cons.mpr ⟨fun a b seen => ?_,ih (Bool.and_eq_true_iff.mp h).2⟩
      simp [PathPremises.step,PathConversion.directed,seen] at edge

/-- When the outer question is not a path, any path premise of a
granted use must be the result of a named path observation. -/
theorem premise_kind {use : P.Use} (granted : P.grants q use)
    (other : ∀ x y, observe q.val ≠ .path x y) :
    ∀ r ∈ P.premises use, ¬ P.NamedPath r.val → ∀ x y, observe r.val ≠ .path x y := by
  rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
  · obtain ⟨_,ends⟩ := Bool.and_eq_true_iff.mp granted
    have part := child_kind (P.central granted)
    have laws : ∀ r ∈ before ++ after, ∀ x y, observe r.val ≠ .path x y := by
      dsimp only at ends
      split at ends
      · rename_i empty
        obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp empty
        rw [List.isEmpty_iff.mp one,List.isEmpty_iff.mp two]
        nofun
      · unfold PathConversion.aligned at ends
        split at ends
        · obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ends
          intro r mem
          rcases List.mem_append.mp mem with here | here
          · exact linked_kind first (r.val,false) (List.mem_map_of_mem here)
          · exact linked_kind last (r.val,false) (List.mem_map_of_mem here)
        · contradiction
    intro r mem unnamed
    rcases List.mem_append.mp (show r ∈ before ++ inner :: after from mem) with here | here
    · exact laws r (List.mem_append_left _ here)
    · rcases List.mem_cons.mp here with rfl | here
      · exact part unnamed
      · exact laws r (List.mem_append_right _ here)
  · obtain ⟨_,x,y,path,_⟩ := (P.conversion_iff .modulo q law).mp granted
    exact absurd path (other _ _)
  · obtain ⟨s,_,served⟩ := (P.provider_iff .modulo q i j ps).mp granted
    intro r mem _ x y seen
    obtain ⟨_,_,law⟩ := Service.premise_equation served (List.mem_map_of_mem mem)
    cases seen.symm.trans law
  · intro p mem _ x y seen
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨⟨n,Γ,hs,g⟩,_⟩ := p
    obtain ⟨v,_⟩ := q
    obtain ⟨h,ks,_,rfl,_,fields,_⟩ := Motion.Display.agrees_sound P.root (display_iff.mp granted)
    cases g with
    | path a b =>
      cases h with
      | path => exact other _ _ rfl
      | _ => simp [Motion.fields] at fields
    | _ => cases seen
  · obtain ⟨_,_,child⟩ := (P.congruence_iff .modulo q r i).mp granted
    intro p mem _ x y seen
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨_,_,law⟩ := equationContext_equation child
    cases seen.symm.trans law

end IndCompiler.Contextual.Program

/-! ### The condition on a map -/

namespace FamilyReading.Receiving

open Program (Reads Reading Shows)
open Observations.CollectionRetypes (RetypesOn)

variable {A B : Program} {a : ActionOf A B} {n : Nat}

/-- The rules of the source act on the answers of the receiver: if the
images of the premises of a derivation are answered, then the image of its
conclusion is. A path among the premises may be answered in parts. -/
def Acts (a : ActionOf A B) : Prop :=
  ∀ (ps : List A.Claim) (x : A.Claim),
    (∀ p ∈ ps, Plain A p) → Plain A x → A.system.Derives (· ∈ ps) x →
    (∀ p ∈ ps, Reads (.any B) (a.claim p)) → Reads (.any B) (a.claim x)

/-- Where all paths of the receiver compose, it is the same to act on
answers and to act on proofs. -/
theorem acts_iff (sorts : B.Retypes) : Acts a ↔ Supports a := by
  have all (q : B.Claim) := Program.Retypes.composable sorts q
  constructor
  · intro act ps x facts kind proof ready
    exact (all _).proof (act ps x facts kind proof fun p mem => .proved (ready p mem))
      ((plain_image a x).mpr kind).2
  · intro act ps x facts kind proof ready
    exact .proved (act ps x facts kind proof fun p mem =>
      (all _).proof (ready p mem) ((plain_image a p).mpr (facts p mem)).2)

/-- Both written premises and calls to a path service can require the
receiver to compose path answers into a proof. -/
structure PathInputs (a : ActionOf A B) : Prop where
  rule : ∀ (i : A.root.Index) {n : Nat} (Γ : Context n) (hs : List (Call A.root.judgments n))
    (σ : Assignment (A.root.atIndex i).size n) (q : A.Claim),
    q.val ∈ (Motion.applyAt (A.root.atIndex i) Γ hs σ).obligations.children →
      B.Composable (a.claim q)
  named : ∀ q : A.Claim, A.NamedPath q.val → B.Composable (a.claim q)

theorem PathInputs.of_retypes (sorts : B.Retypes) : PathInputs a where
  rule _ _ _ _ _ q _ := Program.Retypes.composable sorts (a.claim q)
  named _ _ := Program.Retypes.composable sorts _

/-- It suffices to follow each rule and each granted use once. The scale at
which steps are carried is free, because no step is assumed or concluded. -/
theorem Relative.acts {R : Reading B}
    (step : ∀ x : A.Claim, Motion.Advance A.root (Available a (Reads R)) x.val →
      positive A x → Reads R (a.claim x))
    (use : ∀ (x : A.Claim) u, A.grants x u →
      (∀ y ∈ A.premises u, Relative a (Reads R) y) → positive A x → Reads R (a.claim x)) :
    Acts a := by
  intro ps x facts kind proof ready
  refine ((derive ps proof (fun p mem => ⟨fun test => ?_,fun _ => ?_⟩) step use).2 kind.1).rescale
    ((plain_image a x).mpr kind).2
  · have pos := (facts p mem).1
    exact False.elim (by simp [positive,test] at pos)
  · exact (ready p mem).rescale ((plain_image a p).mpr (facts p mem)).2

/-! ### Maps that act on open derivations -/

/-- An open interpretation carries a derivation from any assumptions whose
images are provable. -/
theorem OpenInterpretation.carries (act : OpenInterpretation a) {Δ : A.Claim → Prop} {x : A.Claim}
    (proof : A.system.Derives Δ x) (known : ∀ q, Δ q → B.closed (a.claim q)) :
    B.closed (a.claim x) := by
  refine InferenceTheory.Derives.rec (S := A.system) (Γ := Δ)
    (motive := fun y _ => B.closed (a.claim y)) (fun {y} given => known y given) ?_ proof
  intro y ps used _ ready D none rules permit
  refine (B.derives_iff _ _).mp (act ps y (.infer used fun p mem => .hyp mem)) D
    (fun q hq => ?_) rules permit
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact ready p hp D none rules permit

/-- What is carried along an open interpretation: a path as a chain of
proofs, every other statement as one proof. -/
def Chained (B : Program) (q : B.Claim) : Prop :=
  (∃ x y : B.State, observe q.val = .path x.val y.val ∧ B.Reaches x y) ∨ B.closed q

namespace Chained

variable {q : B.Claim}

theorem reads {R : Reading B} (h : Chained B q) : Reads R q := by
  rcases h with ⟨_,_,seen,go⟩ | proof
  · exact .path seen go
  · exact .proved proof

theorem of_reads {R : Reading B} (answer : Reads R q)
    (still : ∀ x y, observe q.val ≠ .step x y) : Chained B q := by
  cases answer with
  | step seen _ => exact absurd seen (still _ _)
  | path seen go => exact .inl ⟨_,_,seen,go⟩
  | proved proof => exact .inr proof

theorem closed (h : Chained B q) (sorts : B.Composable q) : B.closed q := by
  rcases h with ⟨_,_,seen,go⟩ | proof
  · exact ((sorts _ _ seen).path_answer seen).mp go
  · exact proof

theorem other (h : Chained B q) (short : ∀ x y, observe q.val ≠ .path x y) : B.closed q :=
  h.closed fun x y seen => absurd seen (short x.val y.val)

end Chained

/-- The image of a question is about a path only if the question is. -/
theorem image_kind {q : A.Claim} (short : ∀ x y, observe q.val ≠ .path x y) :
    ∀ x y, observe (a.claim q).val ≠ .path x y := by
  intro x y seen
  rw [ActionOf.shape] at seen
  cases own : observe q.val with
  | path s t => exact short s t own
  | _ => rw [own] at seen; cases seen

/-- The image of the statement is provable. -/
private abbrev Kept (a : ActionOf A B) (q : Query A.root) : Prop := ∃ ok, B.closed (a.claim ⟨q,ok⟩)

private theorem kept_of {q : Query A.root} (act : OpenInterpretation a)
    (given : Available a (Chained B) q)
    (sorts : ∀ ok, B.Composable (a.claim ⟨q,ok⟩)) : Kept a q := by
  obtain ⟨ok,test,send⟩ := given
  refine ⟨ok,?_⟩
  by_cases h : Motion.structural q.goal
  · exact act.closed (test h)
  · exact (send (by simpa [positive] using h)).closed (sorts ok)

private theorem equations_kept (act : OpenInterpretation a) {x y : Motion.Point A.root.judgments}
    (chain : Relation.EqvGen (PathConversion.equation observe (Available a (Chained B))) x y) :
    Relation.EqvGen (PathConversion.equation observe (Kept a)) x y := by
  refine Relation.EqvGen.mono ?_ _ _ chain
  rintro s t ⟨q,seen,given⟩
  refine ⟨q,seen,kept_of act given fun ok u v wrong => ?_⟩
  exact absurd wrong (image_kind (q := ⟨q,ok⟩) (by intro _ _ h; cases seen.symm.trans h) _ _)

private theorem instance_kept (act : OpenInterpretation a) (paths : PathInputs a) {q : Query A.root}
    (inst : Motion.InstanceAt A.root (Available a (Chained B)) q) :
    Motion.InstanceAt A.root (Kept a) q := by
  obtain ⟨i,n,Γ,hs,σ,here,waiting,valid,children⟩ := inst
  exact ⟨i,n,Γ,hs,σ,here,waiting,valid,fun p mem =>
    kept_of act (children p mem) fun ok => paths.rule i Γ hs σ ⟨p,ok⟩ mem⟩

/-- An open interpretation that keeps displays acts on answers, if each path
that a rule of the source asks for starts where paths compose. -/
theorem OpenInterpretation.acts (act : OpenInterpretation a)
    (display : ∀ x y, Shows y x → Shows (a.claim y) (a.claim x)) (paths : PathInputs a) :
    Acts a := by
  have rules {x : A.Claim} (go : Motion.Advance A.root (Kept a) x.val) : B.closed (a.claim x) :=
    act.carries (Δ := fun q => B.closed (a.claim q)) ((A.derives_iff _ _).mpr
      fun D facts rules _ => rules x.val x.property (Motion.advance_mono A.root
        (fun r ⟨ok,h⟩ => facts ⟨r,ok⟩ h) go)) fun _ h => h
  have uses {x : A.Claim} {u : A.Use} (granted : A.grants x u)
      (ready : ∀ y ∈ A.premises u, B.closed (a.claim y)) : B.closed (a.claim x) :=
    act.carries (Δ := fun q => B.closed (a.claim q)) ((A.derives_iff _ _).mpr
      fun D facts _ permit => permit x u granted fun y mem => facts y (ready y mem)) fun _ h => h
  have single {x : A.Claim} (inst : Motion.InstanceAt A.root (Available a (Chained B)) x.val) :
      B.closed (a.claim x) := by
    have kept := instance_kept act paths inst
    have go := Program.instance_image (f := Templates.identity A.root.judgments) (D := Kept a)
      (by rw [Templates.identity_sequent]; exact kept) (Motion.concludes_no_path A.root kept)
    rw [Templates.identity_sequent] at go
    exact rules go
  have step (x : A.Claim) (go : Motion.Advance A.root (Available a (Chained B)) x.val)
      (pos : positive A x) : Chained B (a.claim x) := by
    obtain ⟨v,ok⟩ := x
    dsimp only at go
    cases seen : observe v with
    | path s t =>
      have give : PositiveImages.Receives a (.any B) (Available a (Chained B)) :=
        fun _ ⟨ok,_,send⟩ => ⟨ok,fun pos => (send pos).reads⟩
      refine .of_reads (PositiveImages.advance give (fun inst => .proved (single inst)) ⟨v,ok⟩ go pos) ?_
      intro u v wrong
      rw [ActionOf.shape,seen] at wrong
      cases wrong
    | step s t =>
      refine .inr (rules ?_)
      unfold Motion.Advance at go ⊢
      rw [seen] at go ⊢
      obtain ⟨u,v,before,⟨q,arrow,inst⟩,after⟩ := go
      exact ⟨u,v,equations_kept act before,⟨q,arrow,instance_kept act paths inst⟩,
        equations_kept act after⟩
    | _ =>
      refine .inr (rules ?_)
      unfold Motion.Advance at go ⊢
      rw [seen] at go ⊢
      cases go with
      | source inst => exact .source (instance_kept act paths inst)
      | assumption Γ hs c mem valid => exact .assumption Γ hs c mem valid
      | structural _ different valid => exact .structural _ different valid
      | conversion Γ hs t u v valid equal =>
        exact .conversion Γ hs t u v valid (equations_kept act equal)
  have use (x : A.Claim) (u : A.Use) (granted : A.grants x u)
      (ready : ∀ y ∈ A.premises u, Relative a (Chained B) y) (_ : positive A x) :
      Chained B (a.claim x) := by
    by_cases about : ∃ s t, observe x.val = .path s t
    · obtain ⟨s,t,seen⟩ := about
      rcases Program.path_use seen granted with ⟨law,rfl⟩ | ⟨fuel,r,rfl⟩
      · refine .inr (uses granted fun y mem => ?_)
        obtain rfl := List.mem_singleton.mp mem
        obtain ⟨_,_,_,_,equal⟩ := (A.conversion_iff .modulo x y).mp granted
        refine ((ready y mem).2 (positive_observed (by rw [equal]; nofun))).other (image_kind ?_)
        intro _ _ wrong
        cases equal.symm.trans wrong
      · have old : Shows r x := ⟨fuel,Program.display_iff.mp granted⟩
        obtain ⟨u,v,shape⟩ := Motion.Display.shows_path (Program.display_iff.mp granted) seen
        have carried := (ready r List.mem_cons_self).2 (positive_observed (by rw [shape]; nofun))
        refine .of_reads ((carried.reads (R := .any B)).displayed_any (display x r old)) ?_
        intro _ _ wrong
        rw [ActionOf.shape,seen] at wrong
        cases wrong
    · have short : ∀ s t, observe x.val ≠ .path s t := fun s t h => about ⟨s,t,h⟩
      refine .inr (uses granted fun y mem => ?_)
      have comp : B.Composable (a.claim y) := by
        by_cases named : A.NamedPath y.val
        · exact paths.named y named
        · intro u v seen
          exact absurd seen (image_kind (a := a) (Program.premise_kind granted short y mem named) _ _)
      obtain ⟨ok,h⟩ := kept_of (q := y.val) act ⟨y.property,ready y mem⟩ fun _ => comp
      exact h
  intro ps x facts kind proof ready
  refine ((Relative.derive ps proof (fun p mem => ⟨fun test => ?_,fun _ => ?_⟩) step use).2
    kind.1).reads
  · have pos := (facts p mem).1
    exact False.elim (by simp [positive,test] at pos)
  · exact .of_reads (ready p mem) ((plain_image a p).mpr (facts p mem)).2

#print axioms Program.premise_kind
#print axioms acts_iff
#print axioms OpenInterpretation.acts

end FamilyReading.Receiving

end Mettapedia.GSLT.Compilation.Correctness
