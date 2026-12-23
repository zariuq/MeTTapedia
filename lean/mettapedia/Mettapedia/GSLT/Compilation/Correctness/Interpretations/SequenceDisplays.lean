module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathComposition

/-!
# Changing the display of a sequence or a stationary path

The first endpoint supplies the displayed sort of each intermediate
state. Retyping changes no term. The assumptions at each internal
point have the same order as the receiving question's assumptions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open Motion (observe Endpoint)
open FamilyReading.Receiving (scalarFields scalar_heads)
open Relation (ReflTransGen)

variable {P : Program} {s t x y : P.State} {q r : P.Claim}

theorem Sequence.redisplay (plain : Motion.Display.plainTerms P.root) (empty : scalarFields P.root)
    (travel : Sequence P.LocalEdge x y)
    {k n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
    {a b c d : Endpoint n}
    (start : x.val = ⟨n,Γ,hs,a⟩) (finish : y.val = ⟨n,Γ,hs,b⟩)
    (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (left : P.Displayed k a c) (right : P.Displayed k b d)
    (hc : Motion.AtPoint P.root ⟨n,Γ,ks,c⟩) (hd : Motion.AtPoint P.root ⟨n,Γ,ks,d⟩) :
    Sequence P.LocalEdge ⟨_,hc⟩ ⟨_,hd⟩ := by
  induction travel generalizing n with
  | @one x y go =>
    obtain ⟨x,ox⟩ := x
    obtain ⟨y,oy⟩ := y
    obtain rfl : x = _ := start
    obtain rfl : y = _ := finish
    exact .one (edge_display facts left right go)
  | @more x z y go level _ same ih =>
    have types := (sameFibre_iff start finish).mp same
    have begin : Motion.AtPoint P.root ⟨n,Γ,hs,a⟩ := start ▸ x.property
    have done : Motion.AtPoint P.root ⟨n,Γ,hs,b⟩ := finish ▸ y.property
    have one := converted_sorts (P := P) plain (scalar_heads empty) begin hc left.1
    have two := converted_sorts (P := P) plain (scalar_heads empty) done hd right.1
    obtain ⟨origin,ok⟩ := x
    obtain rfl : origin = _ := start
    obtain ⟨w,placed⟩ := level
    let mid : Endpoint n := ⟨c.type,w⟩
    have old : Motion.AtPoint P.root ⟨n,Γ,hs,⟨a.type,w⟩⟩ := placed ▸ z.property
    have visible : Motion.AtPoint P.root ⟨n,Γ,ks,mid⟩ :=
      retypes_of_plain (P := P) plain (scalar_heads empty) old hc left.1
    have both : P.Displayed k ⟨a.type,w⟩ mid := ⟨left.1,(left.self mid).2⟩
    refine .more (y := ⟨_,visible⟩) ?_ ⟨w,rfl⟩ (ih placed finish facts both right visible hd)
      ⟨n,Γ,ks,c,d,rfl,rfl,.trans _ _ _ (.symm _ _ one) (.trans _ _ _ types two)⟩
    apply edge_display (ha := begin) (hb := old) facts left both
    have next : z = ⟨_,old⟩ := Subtype.ext placed
    rw [← next]
    exact go

/-- One segment replaces one source action. A stationary segment
requires an equation in a common fibre. -/
def Segment (x y : P.State) := Sequence P.LocalEdge x y ∨ Stationary x y

namespace Segment

theorem single (plain : Motion.Display.plainTerms P.root) (empty : scalarFields P.root)
    (diff : ¬ SameFibre x y) (go : Segment x y) : P.LocalEdge x y := by
  rcases go with run | silent
  · exact run.single diff
  · exact (diff (silent.compatible plain empty)).elim

theorem travel (go : Segment x y) : Travel x y := by
  rcases go with run | silent
  · exact .of_steps run.steps
  · exact .inl silent

theorem surround (sorts : P.Retypes) (go : Segment x y)
    (left : P.sourceGraph.Equiv s x) (right : P.sourceGraph.Equiv y t) : Segment s t := by
  rcases go with run | silent
  · left
    induction run generalizing s with
    | one e => exact .one (e.framed sorts left right)
    | more first sort _ compatible ih =>
      have before := Level.of_conversion left
      exact .more (first.framed sorts left (.refl _)) (before.trans sort)
        (ih (.refl _) right) (before.compatible.trans
          (compatible.trans (Level.of_conversion right).compatible))
  · exact .inr ((Stationary.of_equation left).trans sorts
      (silent.trans sorts (.of_equation right)))

theorem redisplay (plain : Motion.Display.plainTerms P.root) (empty : scalarFields P.root)
    (go : Segment x y) {k n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
    {a b c d : Endpoint n}
    (start : x.val = ⟨n,Γ,hs,a⟩) (finish : y.val = ⟨n,Γ,hs,b⟩)
    (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (left : P.Displayed k a c) (right : P.Displayed k b d)
    (hc : Motion.AtPoint P.root ⟨n,Γ,ks,c⟩) (hd : Motion.AtPoint P.root ⟨n,Γ,ks,d⟩) :
    Segment (P := P) ⟨_,hc⟩ ⟨_,hd⟩ := by
  rcases go with run | quiet
  · exact .inl (run.redisplay plain empty start finish facts left right hc hd)
  · obtain ⟨u,h⟩ := x
    obtain ⟨v,i⟩ := y
    obtain rfl : u = _ := start
    obtain rfl : v = _ := finish
    have shows {p q : Endpoint n} (h : P.Displayed k p q) : Alternatives P p q :=
      ⟨Motion.Display.related_iff.mpr ⟨k,h.1⟩,Motion.Display.related_iff.mpr ⟨k,h.2⟩⟩
    exact .inr (quiet.display (retypes_of_plain plain (scalar_heads empty))
      facts (shows left) (shows right))

end Segment

/-- Only steps can change their number of actions. A path that is a
premise of an inference still supplies a single local answer. -/
inductive Produced (P : Program) (q : P.Claim) : Prop where
  | direct (proof : P.closed q)
  | sequence {x y : P.State} (seen : observe q.val = .step x.val y.val)
      (run : Segment x y)

namespace Produced

theorem steps (seen : observe q.val = .step x.val y.val) (proof : Produced P q) :
    Segment x y := by
  cases proof with
  | direct closed => exact .inl (.one ⟨q,(P.view_step ..).mpr seen,closed⟩)
  | sequence eq run =>
    obtain ⟨l,r⟩ := PathPremises.Shape.step.inj (seen.symm.trans eq)
    rwa [Subtype.ext l,Subtype.ext r]

theorem answer (proof : Produced P q) (other : ∀ x y, observe q.val ≠ .step x y) :
    P.closed q := by
  cases proof with
  | direct done => exact done
  | sequence seen => exact (other _ _ seen).elim

theorem read (proof : Produced P q) : Reads (.any P) q := by
  cases proof with
  | direct done => exact .proved done
  | @sequence x y seen run =>
    refine .step seen ?_
    change P.Reaches _ _
    obtain ⟨depth,ctx,facts⟩ := Motion.connection seen
    obtain ⟨request,written⟩ := path_question (P := P) (x := x) (y := y) depth ctx facts
    exact .single ⟨_,written,run.travel.answer written⟩

theorem display (plain : Motion.Display.plainTerms P.root) (empty : scalarFields P.root)
    (proof : Produced P r) (shown : Shows r q) : Produced P q := by
  cases proof with
  | direct done => exact .direct (closed_of_shows shown done)
  | @sequence x y seen go =>
    obtain ⟨fuel,shown⟩ := shown
    obtain ⟨⟨n,Γ,hs,g⟩,one⟩ := r
    obtain ⟨v,two⟩ := q
    obtain ⟨h,ks,ps,rfl,facts,fields,_⟩ := Motion.Display.agrees_sound P.root shown
    cases g with
    | step a b =>
      cases h with
      | step c d =>
        cases fields
        obtain ⟨l,r⟩ := PathPremises.Shape.step.inj seen
        obtain ⟨hc,hd⟩ := (Motion.step_points P.root (x := ⟨n,Γ,ks,c⟩)
          (y := ⟨n,Γ,ks,d⟩) rfl).mp two
        have shown := Motion.Display.agrees_iff.mp
          (show Motion.Display.agrees P.root fuel ⟨n,Γ,hs,.step a b⟩ ⟨n,Γ,ks,.step c d⟩ from shown)
        obtain ⟨_,_,ps,eq,compared⟩ := shown
        cases eq
        simp only [List.forall_mem_cons] at compared
        exact .sequence (x := ⟨_,hc⟩) (y := ⟨_,hd⟩) rfl
          (go.redisplay (k := fuel) plain empty l.symm r.symm facts
            ⟨compared.1,compared.2.1⟩ ⟨compared.2.2.1,compared.2.2.2.1⟩ hc hd)
      | _ => contradiction
    | _ => contradiction

end Produced
#print axioms Produced.display

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
