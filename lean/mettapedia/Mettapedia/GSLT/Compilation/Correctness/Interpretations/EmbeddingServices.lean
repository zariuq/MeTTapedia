module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EmbeddingPositions

/-!
# Projections and changes of display under fresh openings

Reopening a context changes the variables of a service call. Its
declaration still selects the same slots. The conversion of one
display to another survives even when the proof of that conversion
passes through terms with other binders.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Reopening

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open Motion (Endpoint AtPoint Query observe Goal Point Sequent)
open FormationSensitive (ContextFormation)
open FamilyReading.Receiving
open PathPremises (Shape)

open Service (matchesCall actualTypes)
open Motion.Display (Related plainTerms)
variable {n m : Nat} {P : Program} {Γ : Context n} {q r : Query P.root}
  {ds : DependentJudgments.Signature}

private theorem mapped_head {e : Entry} {label : String} {xs : List (Term n)} {x : Term n}
    (ρ : Ren n m) (seen : readHead e label xs = some x) :
    readHead e label (xs.map (rename ρ)) = some (rename ρ x) := by
  cases h : constructor e label with
  | some i =>
    obtain ⟨σ,rfl,rfl⟩ := (readHead_iff h ..).mp seen
    refine (readHead_iff h ..).mpr ⟨fun i => rename ρ (σ i),?_,?_⟩
    · simp [forward,List.map_ofFn,Function.comp_def]
    · simpa only [subst_renSub] using (substitute_constructor i (renSub ρ) σ).symm
  | none =>
    have walk (ys : List (Term n)) (v : Term n) :
        (ys.map (rename ρ)).foldl Tm.app (rename ρ v) = rename ρ (ys.foldl Tm.app v) := by
      induction ys generalizing v with
      | nil => rfl
      | cons a xs ih => exact ih (.app v a)
    simp only [readHead,h,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at seen ⊢
    obtain ⟨head,here,rfl⟩ := seen
    exact ⟨head,here,by simpa only [rename_liftClosed] using walk xs (liftClosed head)⟩

private theorem projected_endpoint {p : PortProjection} {e : Entry} {xs : List (Term n)}
    {x : Endpoint n} (ρ : Ren n m) (seen : p.apply e xs = some x) :
    p.apply e (xs.map (rename ρ)) = some (x.atSub (renSub ρ)) := by
  obtain ⟨values,read,rest⟩ := Option.bind_eq_some_iff.mp seen
  cases head : p.head with
  | none =>
    rw [head] at rest
    cases values with
    | nil => contradiction
    | cons v xs =>
      cases xs with
      | nil =>
        cases rest
        simp only [PortProjection.apply,DirectPorts.projected_slots,read,head,Option.map_some,bind,
          Option.bind_some,List.map_cons,List.map_nil,Endpoint.atSub,subst_renSub,rename_liftClosed]
        rfl
      | cons => contradiction
  | some a =>
    simp only [head,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at rest
    obtain ⟨u,chosen,rfl⟩ := rest
    simp only [PortProjection.apply,DirectPorts.projected_slots,read,head,Option.map_some,bind,
      Option.bind_some,Endpoint.atSub,subst_renSub,rename_liftClosed,mapped_head ρ chosen]
    rfl

theorem call_typed {c : Call ds n} {ts : List (Term 0)} (ρ : Ren n m)
    (yes : matchesCall c ts) : matchesCall (c.atSub (renSub ρ)) ts := by
  obtain ⟨name,check⟩ := Bool.and_eq_true_iff.mp yes
  refine Bool.and_eq_true_iff.mpr ⟨name,decide_eq_true ?_⟩
  obtain ⟨i,xs⟩ := c
  have move := congrArg (List.map (rename ρ)) (of_decide_eq_true check)
  simpa only [actualTypes,forward,Call.atSub,List.map_ofFn,List.map_map,Function.comp_def,
    subst_renSub,rename_subst,rename_liftClosed] using! move

def projections (P : Program) := P.services.all fun s => match s.types with
  | .projected .. => true
  | _ => false

theorem projection {s : Service} (all : projections P) (mem : s ∈ P.services) :
    ∃ types x y, s.types = .projected types x y := by
  have yes := List.all_eq_true.mp all s mem
  cases spec : s.types <;> simp [spec] at yes ⊢

variable (f : Reopening P)

theorem service (all : projections P) {i : Nat} (used : P.child (.inr i) q = some r) :
    P.child (.inr i) (f.sequent q) = some (f.sequent r) := by
  obtain ⟨s,here,inside⟩ := Option.bind_eq_some_iff.mp used
  obtain ⟨ts,l,r',spec⟩ := projection all (List.mem_of_getElem? here)
  refine Option.bind_eq_some_iff.mpr ⟨s,here,?_⟩
  obtain ⟨n,Γ,hs,g⟩ := q
  cases g with
  | judgment c =>
    let ρ := (f.atContext Γ).names
    cases left : l.apply P.root.entry (forward c.values) with
    | none => simp [Service.child,spec,left,guard] at inside
    | some a =>
      cases right : r'.apply P.root.entry (forward c.values) with
      | none => simp [Service.child,spec,left,right,guard] at inside
      | some b =>
        simp [Service.child,spec,left,right,guard,-List.get_eq_getElem] at inside
        split at inside <;> try contradiction
        rename_i label
        split at inside <;> try contradiction
        rename_i typed
        cases inside
        have columns : forward (c.atSub (renSub ρ)).values =
            (forward c.values).map (rename ρ) := by
          simp [forward,Call.atSub,List.map_ofFn,Function.comp_def]
        have eq : (c.atSub (renSub ρ)).index = c.index := rfl
        simp [-List.get_eq_getElem,Service.child,spec,sequent,Goal.atSub,Embedding.sub,
          ← show ρ = (f.atContext Γ).names from rfl,eq,label,call_typed ρ typed,columns,
          projected_endpoint ρ left,projected_endpoint ρ right,guard]
  | _ => simp [Service.child] at inside

theorem display (plain : plainTerms P.root) (x y : P.Claim) (seen : Program.Shows y x) :
    Program.Shows (f.claim y) (f.claim x) := by
  obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := y
  obtain ⟨v,formed⟩ := x
  obtain ⟨fuel,shown⟩ := seen
  obtain ⟨h,ks,ps,rfl,facts,fields,all⟩ := Motion.Display.agrees_sound P.root shown
  let e := f.atContext Γ
  have mapped : ∀ q, q ∈ e.assumptions hs ↔ q ∈ e.assumptions ks := by
    intro q
    simp only [Embedding.assumptions,List.mem_map,facts]
  suffices next : ∃ zs, Motion.fields (g.atSub e.sub) (h.atSub e.sub) = some zs ∧
      ∀ p ∈ zs, Related P.root p.1 p.2 by
    obtain ⟨zs,compared,each⟩ := next
    exact Motion.Display.agrees_complete _ mapped compared each
  cases g <;> cases h <;> try contradiction
  case judgment.judgment x y =>
    simp only [Motion.fields] at fields
    split at fields
    · rename_i eq
      cases fields
      obtain ⟨i,xs⟩ := x
      obtain ⟨j,ys⟩ := y
      change i = j at eq
      subst j
      simp only [Goal.atSub,Call.atSub,Motion.fields,↓reduceIte]
      refine ⟨_,rfl,?_⟩
      intro p mem
      obtain ⟨l,rfl⟩ := Renames.pairs.mp mem
      simpa only [Embedding.sub,subst_renSub] using
        Related.scoped plain e.names (all _ (Renames.pairs.mpr ⟨l,rfl⟩))
    · contradiction
  all_goals
    simp only [Motion.fields,Option.some.injEq] at fields
    subst ps
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at all
    simp only [Goal.atSub,Endpoint.atSub,Embedding.sub,subst_renSub,Motion.fields,Option.some.injEq,
      exists_eq_left',List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    repeat' apply And.intro
    all_goals (apply Related.scoped plain; tauto)

#print axioms service
#print axioms display

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Reopening
