module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EmbeddingContexts

/-!
# Transporting rule instances through a change of openings

Compose the actual substitution at a use of the rule with the
embedding at that context. This includes every premise of a finite
list of requests, with freshness preserved by injectivity. A new
assumption is never introduced in place of a missing premise.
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

open Motion (Caller Established InstanceAt Direct Advance)
open Relation (EqvGen ReflTransGen)

variable {P : Program} {n m : Nat} {q : Query P.root}
  {x y : Point P.root.judgments} (f : Reopening P)

def exposed (P : Program) :=
  (List.finRange P.root.source.sites.length).all fun i => (Motion.rootRequests P.root i).isSome

theorem requests (ok : exposed P) (i : P.root.Index) :
    ∃ qs, Motion.HasRequests (P.root.atIndex i) qs := by
  obtain ⟨qs,seen⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok i (List.mem_finRange _))
  exact ⟨_,Motion.rootRequests_sound seen⟩

def Stable (x : P.Claim) := ∀ f : Reopening P, P.closed (f.claim x)
def Available (P : Program) (q : Query P.root) := ∃ ok, P.closed ⟨q,ok⟩ ∧ Stable (P := P) ⟨q,ok⟩

theorem reply (yes : Available P q) : Established P (f.sequent q) := by
  obtain ⟨ok,_,ready⟩ := yes
  exact ⟨f.typed ok, ready f⟩

theorem atSite (formed : P.root.Formed) (ok : exposed P)
    (action : InstanceAt P.root (Available P) q) :
    InstanceAt P.root (Established P) (f.sequent q) := by
  obtain ⟨i,n,Γ,hs,σ,rfl,use⟩ := action
  let e := f.atContext Γ
  obtain ⟨qs,source⟩ := requests ok i
  have original := Caller.supplied use
  have next : Caller P.root.entry P.root.judgments Γ e.target (e.assumptions hs) e.sub :=
    ⟨e.valid original.context,e.typed,e.facts original.context original.hypotheses⟩
  refine ⟨i,e.size,e.target,e.assumptions hs,_,?_,
    source.instantiate (formed.sites i) (next.compose original.args) ?_⟩
  · simp only [sequent,Motion.applyAt,Motion.Goal.specialize_twice,e]
  · intro p mem
    have result := f.reply (source.children use p mem)
    simpa only [sequent,Motion.Goal.specialize_twice,e] using result

theorem equations (h : EqvGen (PathConversion.equation observe (Available P)) x y) :
    EqvGen (PathConversion.equation observe (Established P)) (f.point x) (f.point y) := by
  induction h with
  | rel l r e =>
    obtain ⟨q,seen,proof⟩ := e
    exact .rel _ _ ⟨_,by rw [shape,seen]; rfl,f.reply proof⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem edge {D E : Query P.root → Prop}
    (lift : ∀ {q}, D q → E (f.sequent q)) (go : PathPremises.Edge observe D x y) :
    PathPremises.Edge observe E (f.point x) (f.point y) := by
  obtain ⟨q,seen,proof⟩ := go
  have one := Motion.observed_step.mp seen
  exact ⟨_,Motion.observed_step.mpr (by rw [shape,one]; rfl),lift proof⟩

theorem direct (formed : P.root.Formed) (ok : exposed P)
    (use : Direct P.root (Available P) q) : Direct P.root (Established P) (f.sequent q) := by
  cases use with
  | source inst => exact .source (f.atSite formed ok inst)
  | assumption Γ hs g mem typed =>
    exact .assumption _ _ _ (List.mem_map_of_mem mem) (f.typed typed)
  | structural q apart typed => exact .structural _ (f.separated apart) (f.typed typed)
  | conversion Γ hs a x y typed eq => exact .conversion _ _ _ _ _ (f.typed typed) (f.equations eq)

theorem advance (formed : P.root.Formed) (ok : exposed P)
    (go : Advance P.root (Available P) q) : Advance P.root (Established P) (f.sequent q) := by
  unfold Advance at go ⊢
  rw [shape]
  cases seen : observe q with
  | ordinary | equation =>
    rw [seen] at go
    exact f.direct formed ok go
  | path x y =>
    rw [seen] at go
    exact ReflTransGen.lift (r := PathPremises.Edge observe (Available P))
      (p := PathPremises.Edge observe (Established P))
      f.point (fun _ _ h => f.edge (fun h => f.reply h) h) _ _ go
  | step x y =>
    rw [seen] at go
    obtain ⟨u,v,before,one,after⟩ := go
    exact ⟨_,_,f.equations before,f.edge (fun h => f.atSite formed ok h) one,f.equations after⟩

#print axioms advance

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Reopening
