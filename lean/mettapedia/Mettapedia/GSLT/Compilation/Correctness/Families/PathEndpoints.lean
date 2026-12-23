module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.PathsAtOrigins

/-!
# Paths between closed terms in different modules

The original points may be written at unrelated stages. Interpret each
point along the route selected for its occurrence. Joining the two
empty contexts cannot change either point, so the positive question and
the operational path in the limit have the same meaning.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Receiving (Plan Hop positive)
open IndCompiler.Contextual DependentJudgments
open LbnfDecode (Decode)
open SortReadback (bind_ok)

open _root_.CategoryTheory
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (inject theory Test)
open Motion (Endpoint observe)
open Receiving (ActionOf)

namespace QuestionContexts

variable {P : Program}

/-- A closed endpoint is recorded as the reflexive path question at that
point. This describes the two operands, independently of any proof. -/
def NamesPoint (q : P.Claim) (x : P.State) :=
  ∃ e : Endpoint 0, q.val = ⟨0,.nil,[],.path e e⟩ ∧ x.val = ⟨0,.nil,[],e⟩

theorem NamesPoint.image {Q : Program} {q : P.Claim} {x : P.State}
    (given : NamesPoint q x) (f : ActionOf P Q) :
    NamesPoint (f.claim q) (f.state x) := by
  obtain ⟨e,query,point⟩ := given
  refine ⟨f.val.endpoint e,?_,?_⟩
  · change f.val.sequent q.val = _
    rw [query]
    rfl
  · change f.val.point x.val = _
    rw [point]
    rfl

theorem NamesPoint.of_reading {q : P.Claim} {a : P.State} {t x : Atom}
    (read : Questions.between P t x t x = .ok q)
    (seen : observe q.val = .path a.val a.val) (closed : a.val.depth = 0) :
    NamesPoint q a := by
  obtain ⟨m,Γ,l,last,eq⟩ := Questions.path_context read
  rw [eq] at seen
  obtain ⟨first,second⟩ := PathPremises.Shape.path.inj seen
  rw [← first] at closed
  change m = 0 at closed
  subst m
  cases Γ
  have equal : l = last := by cases first.trans second.symm; rfl
  subst last
  exact ⟨l,eq,first.symm⟩

theorem combine_closed {x y : Statement P} {a b : P.State}
    (left : NamesPoint x.claim a) (right : NamesPoint y.claim b) :
    ∃ q : P.Claim, Combined [x,y] q.val ∧ observe q.val = .path a.val b.val := by
  obtain ⟨l,first,h⟩ := left
  obtain ⟨r,last,k⟩ := right
  let v : Motion.Query P.root := ⟨0,.nil,[],.path l r⟩
  have seen : observe v = .path a.val b.val := by rw [h,k]; rfl
  refine ⟨⟨v,(Motion.path_points seen).mpr ⟨a.property,b.property⟩⟩,?_,seen⟩
  rcases x with ⟨⟨x,_⟩,_,_⟩
  rcases y with ⟨⟨y,_⟩,_,_⟩
  change x = _ at first
  change y = _ at last
  subst x y
  refine Combined.path (s := .empty) (u := l) (w := r) ?_
  have nil : renSub (Fin.elim0 : Ren 0 0) = (ids : Assignment 0 0) := funext fun i => i.elim0
  have stay : renSub (id : Ren 0 0) = (ids : Assignment 0 0) := rfl
  change (Except.ok (α := Σ s : Frame, List (Motion.Goal P.root.judgments s.size)) ⟨Frame.empty,[(Motion.Goal.path l l).atSub (renSub (Fin.elim0 : Ren 0 0)),
    ((Motion.Goal.path r r).atSub (renSub (Fin.elim0 : Ren 0 0))).atSub
      (renSub (id : Ren 0 0))]⟩) = _
  erw [nil,stay]
  erw [Motion.requirements_at_ids,Motion.requirements_at_ids,Motion.requirements_at_ids]
  rfl

end QuestionContexts

open QuestionContexts (NamesPoint combine_closed)

namespace Positive.Family.Entrance

open PresentedRoutes QuestionContexts

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : Presentation J}
    {F : Family P} (E : F.Entrance) {i j : Fin E.size}
    {s : Statement (E.stage i).program} {t : Statement (E.stage j).program}
    {x : (E.stage i).program.State} {y : (E.stage j).program.State}

/-- The two sites can lie in distinct languages and have different
landing sites in the receiving family. Any common receiver can type
their path question. Its endpoints are the images of the two states. -/
theorem ends_at {k : J} (u : ∀ i, E.landing i ⟶ k)
    (left : NamesPoint s.claim x) (right : NamesPoint t.claim y) :
    ∃ q : (F.input k).Claim, Combined (E.received u [⟨i,s⟩,⟨j,t⟩]) q.val ∧
      observe q.val = .path ((F.action (u i)).state ((E.leg i).state x)).val
        ((F.action (u j)).state ((E.leg j).state y)).val :=
  combine_closed (x := (s.image (E.leg i)).image (F.action (u i)))
    (y := (t.image (E.leg j)).image (F.action (u j)))
    ((left.image _).image _) ((right.image _).image _)

/-- No preferred common stage is required. The written question holds
exactly when the operational path exists in the filtered limit. -/
theorem closed_path (free : P.Free) (cert : P.Supported)
    (left : NamesPoint s.claim x) (right : NamesPoint t.claim y) :
    let L := F.system free F.carries_paths cert
    E.Satisfies (F.Holds free cert) (.parts [⟨i,s⟩,⟨j,t⟩]) ↔
      Test.contraction.holds (theory L)
        (inject L (P.project.obj (E.landing i)) ((E.leg i).state x))
        (inject L (P.project.obj (E.landing j)) ((E.leg j).state y)) := by
  intro L
  constructor
  · rintro ⟨k,u,all⟩
    obtain ⟨claim,formed,proof⟩ := all k (𝟙 k)
    obtain ⟨other,same,seen⟩ := E.ends_at (fun i => u i ≫ 𝟙 k) left right
    rw [← formed.unique same] at seen
    exact (F.path_at_origins free cert _ _ _ _ (q := claim) seen).mp proof
  · intro path
    obtain ⟨k,_,reach,_⟩ := cert (Finset.univ.image E.landing) [] (by simp [Presentation.Inside])
    have each (i) := reach (E.landing i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    choose u _ using each
    refine ⟨k,u,fun l v => ?_⟩
    obtain ⟨claim,formed,seen⟩ := E.ends_at (fun i => u i ≫ v) left right
    exact ⟨claim,formed,(F.path_at_origins free cert _ _ _ _ (q := claim) seen).mpr path⟩

variable {site site' a b c d : Atom}

theorem point_read {q : (E.stage i).Claim} {v}
    (found : E.find site = .ok i)
    (read : Questions.between (E.stage i).program a b a b = .ok q)
    (part : E.part (.endpoint site a b) = .ok v) :
    ∃ r : Statement (E.stage i).program, v = ⟨i,r⟩ ∧ r.claim = q := by
  obtain ⟨k,seen,part⟩ := bind_ok part
  cases Except.ok.inj (found.symm.trans seen)
  obtain ⟨p,checked,part⟩ := bind_ok part
  cases Except.ok.inj (read.symm.trans checked)
  obtain ⟨tags,_,part⟩ := bind_ok part
  split at part <;> try contradiction
  cases Except.ok.inj part
  exact ⟨_,rfl,rfl⟩

/-- Distinct site expressions take their own routes, even when both
land at the same vertex. Only the two input points need be closed. -/
theorem between (free : P.Free) (cert : P.Supported) (diff : site ≠ site')
    (atLeft : E.find site = .ok i) (atRight : E.find site' = .ok j)
    {l : (E.stage i).Claim} {m : (E.stage j).Claim}
    (one : Questions.between (E.stage i).program a b a b = .ok l)
    (first : observe l.val = .path x.val x.val) (closed : x.val.depth = 0)
    (two : Questions.between (E.stage j).program c d c d = .ok m)
    (last : observe m.val = .path y.val y.val) (closed' : y.val.depth = 0)
    {w : E.Written}
    (read : E.read (.expression [.symbol "between",.expression [.symbol "at",site,a,b],
      .expression [.symbol "at",site',c,d]]) = .ok w) :
    let L := F.system free F.carries_paths cert
    E.Satisfies (F.Holds free cert) w ↔
      Test.contraction.holds (theory L)
        (inject L (P.project.obj (E.landing i)) ((E.leg i).state x))
        (inject L (P.project.obj (E.landing j)) ((E.leg j).state y)) := by
  let input := TypedDiagram.InquiryForm.between (.endpoint site a b) (.endpoint site' c d)
  have parsed : TypedDiagram.InquiryForm.parse (.expression [.symbol "between",
      .expression [.symbol "at",site,a,b],.expression [.symbol "at",site',c,d]]) =
      .ok input := rfl
  have split : E.whole input = .ok none := by simp [Origins.whole,input,diff]
  simp only [Origins.read,parsed,split,bind,Except.bind] at read
  obtain ⟨ps,arrived,read⟩ := bind_ok read
  cases Except.ok.inj read
  have list := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ arrived
  change List.Forall₂ _ [TypedDiagram.Part.endpoint site a b,.endpoint site' c d] _ at list
  rcases list with _ | ⟨p,rest⟩
  rcases rest with _ | ⟨q,remaining⟩
  cases remaining
  obtain ⟨left,rfl,hl⟩ := E.point_read atLeft one p
  obtain ⟨right,rfl,hr⟩ := E.point_read atRight two q
  exact E.closed_path free cert (s := left) (t := right)
    (hl.symm ▸ NamesPoint.of_reading one first closed)
    (hr.symm ▸ NamesPoint.of_reading two last closed')

#print axioms closed_path
#print axioms between

end Positive.Family.Entrance

namespace Problem

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {q : Inquiry}
    (p : Problem r lookup q)

/-- Membership of the original path in the operational colimit agrees
with the search, including after a change of indexing diagram. No
receiver, comparison path or proof is part of the input. -/
theorem path_query {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat}
    (yes : p.verified k) {s t a b c d : Atom} (diff : s ≠ t)
    (question : q.question = .expression [.symbol "between",.expression [.symbol "at",s,a,b],
      .expression [.symbol "at",t,c,d]]) :
    let F := p.diagram.positiveFamily (p.accepted ok).1 (p.images yes)
    let E := p.entrance (p.accepted ok).1 (p.images yes)
    let S := p.plan.square
    let free := S.shape.graph.free
    let cert := S.supported p.diagram.source.cone
    let L := F.system free F.carries_paths cert
    ∀ {i j : Fin E.size}, E.find s = .ok i → E.find t = .ok j →
      ∀ {l : (E.stage i).Claim} {m : (E.stage j).Claim}
        {x : (E.stage i).program.State} {y : (E.stage j).program.State},
      Questions.between (E.stage i).program a b a b = .ok l →
      observe l.val = .path x.val x.val → x.val.depth = 0 →
      Questions.between (E.stage j).program c d c d = .ok m →
      observe m.val = .path y.val y.val → y.val.depth = 0 →
      ((∃ n, F.search free S.shape.objects S.shape.nonempty S.shape.edges
          (fun _ : Fin qs.length => p.site) (fun u => (qs.get u).val) n) ↔
        Test.contraction.holds (theory L)
          (inject L (S.shape.index.project.obj (E.landing i)) ((E.leg i).state x))
          (inject L (S.shape.index.project.obj (E.landing j)) ((E.leg j).state y))) := by
  intro F E S free cert L i j atLeft atRight l m x y one first closed two last closed'
  obtain ⟨ws,read,same⟩ := p.as_written ok (p.images yes)
  have single := (congrArg E.batch question).symm.trans read
  let raw := Atom.expression [.symbol "between",.expression [.symbol "at",s,a,b],
    .expression [.symbol "at",t,c,d]]
  change (TypedDiagram.questions raw).mapM E.read = .ok ws at single
  have just : TypedDiagram.questions raw = [raw] := by simp [raw,TypedDiagram.questions]
  rw [just,List.mapM_cons] at single
  obtain ⟨w,seen,exactList⟩ := bind_ok single
  obtain rfl : ws = [w] := (Except.ok.inj exactList).symm
  have here := same (F.Holds free cert) (Positive.Family.facts_invariant free cert)
  have path := E.between free cert diff atLeft atRight one first closed two last closed' seen
  refine (F.compile_iff free S.shape.objects S.shape.nonempty S.shape.edges
    (fun _ : Fin qs.length => p.site) (fun u => (qs.get u).val)
    cert S.shape.inside).trans (here.trans ?_)
  exact Iff.trans ⟨fun all => all w List.mem_cons_self,fun holds z h =>
    (List.mem_singleton.mp h).symm ▸ holds⟩ path

#print axioms path_query

end Problem
end Mettapedia.GSLT.FamilyInterpretation
