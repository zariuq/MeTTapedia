module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ConcatenatingPaths

/-!
# When a chain supplies a single path premise

Composing positive path answers need not preserve the spelling of
the intermediate sorts. In a presentation admitting retyping across
displays, a chain can still be presented as one path answer. The proof
distinguishes a path made entirely of conversions from one containing
a proper action. No operational step is inferred from a conversion.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open Motion (observe Endpoint AtPoint)
open Motion.Display (Related)
open FamilyReading.Receiving (scalarFields scalar_heads)

variable {P : Program} {s t x y X Y : P.State} {q r : P.Claim}
variable {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
    {a b c d : Endpoint n}

open Relation (TransGen ReflTransGen)

namespace Travel

theorem redisplay (sorts : P.Retypes) (go : Travel x y)
    (start : x.val = ⟨n,Γ,hs,a⟩) (finish : y.val = ⟨n,Γ,hs,b⟩)
    (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (left : Alternatives P a c) (right : Alternatives P b d)
    (hc : AtPoint P.root ⟨n,Γ,ks,c⟩) (hd : AtPoint P.root ⟨n,Γ,ks,d⟩) :
    Travel (P := P) ⟨_,hc⟩ ⟨_,hd⟩ := by
  rcases go with quiet | steps
  · obtain ⟨u,h⟩ := x
    obtain ⟨v,i⟩ := y
    obtain rfl : u = _ := start
    obtain rfl : v = _ := finish
    exact .inl (quiet.display sorts facts left right)
  right
  induction steps generalizing n with
  | @single endAt edge =>
    obtain ⟨u,h⟩ := x
    obtain ⟨v,i⟩ := endAt
    obtain rfl : u = _ := start
    obtain rfl : v = _ := finish
    exact .single (Alternatives.action facts left right edge)
  | @tail mid last go edge ih =>
    obtain ⟨_,_,_,e,f,seen,atEnd⟩ := step_written edge
    cases finish.symm.trans atEnd
    have old : AtPoint P.root ⟨n,Γ,hs,e⟩ := seen ▸ mid.property
    have new := relist old hd
    refine .tail (ih start seen facts left (.refl e) hc new) ?_
    have same : mid = ⟨_,old⟩ := Subtype.ext seen
    have endAt : last = ⟨_,finish ▸ last.property⟩ :=
      Subtype.ext (show last.val = ⟨n,Γ,hs,b⟩ from finish)
    rw [same,endAt] at edge
    exact Alternatives.action facts (.refl e) right edge

theorem displayed (sorts : P.Retypes) (chain : ReflTransGen Shows r q)
    (first : observe r.val = .path s.val t.val) (last : observe q.val = .path x.val y.val)
    (go : Travel s t) : Travel x y := by
  induction chain generalizing x y with
  | refl =>
    obtain ⟨l,r⟩ := PathPremises.Shape.path.inj (first.symm.trans last)
    rwa [Subtype.ext l,Subtype.ext r] at go
  | @tail mid endPoint _ h ih =>
    obtain ⟨fuel,shown⟩ := h
    obtain ⟨u,v,before⟩ := Motion.Display.shows_path shown last
    obtain ⟨l,r⟩ := (Motion.path_points before).mp mid.property
    have earlier := ih (x := ⟨u,l⟩) (y := ⟨v,r⟩) before
    obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := mid
    obtain ⟨w,formed⟩ := endPoint
    obtain ⟨j,ks,ps,rfl,facts,fields,all⟩ := Motion.Display.agrees_sound P.root shown
    cases g with
    | path a b =>
      cases j with
      | path c d =>
        cases fields
        obtain ⟨lu,rv⟩ := PathPremises.Shape.path.inj before
        obtain ⟨lx,ry⟩ := PathPremises.Shape.path.inj last
        obtain ⟨hc,hd⟩ := (Motion.path_points (T := P.root) (q := ⟨_,Γ,ks,.path c d⟩) rfl).mp formed
        have ex : x = ⟨_,hc⟩ := Subtype.ext lx.symm
        have ey : y = ⟨_,hd⟩ := Subtype.ext ry.symm
        rw [ex,ey]
        simp only [List.forall_mem_cons] at all
        exact earlier.redisplay sorts lu.symm rv.symm facts
          ⟨all.1,all.2.1⟩ ⟨all.2.2.1,all.2.2.2.1⟩ hc hd
      | _ => contradiction
    | _ => contradiction

theorem of_path (sorts : P.Retypes) (asked : observe q.val = .path x.val y.val)
    (proved : P.closed q) : Travel x y := by
  obtain ⟨_,_,_,displays,seen,steps | eq⟩ := (closed_path_iff asked).mp proved
  · exact displayed sorts displays seen asked (of_steps steps)
  · exact displayed sorts displays seen asked (.inl (.of_equation eq))

theorem of_reaches (sorts : P.Retypes) (go : P.Reaches x y) : Travel x y := by
  induction go with
  | refl => exact .inl (.refl _)
  | tail _ edge ih =>
    obtain ⟨q,seen,proof⟩ := edge
    exact ih.trans sorts (of_path sorts seen proof)

end Travel

theorem path_answer (sorts : P.Retypes) (asked : observe q.val = .path x.val y.val) :
    P.Reaches x y ↔ P.closed q :=
  ⟨fun go => (Travel.of_reaches sorts go).answer asked,Reaches.of_path asked⟩

#print axioms path_answer

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
