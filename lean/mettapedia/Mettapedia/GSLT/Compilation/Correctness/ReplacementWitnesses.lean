module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementReadback
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementExecution

/-!
# Uniqueness and existence of a transported proof

The order theorem applies on the receiving side. Any valid proof
carried by the replacement is exactly the one produced by readback.
Existence follows independently from the interpretation of the calls.
Together these facts give executable translation without a proof search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Readback

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open MatchOrder (Names keys pattern localNames returning)
open Control.OperatorTemplates (Action term)

variable {f : Action} {index : Nat → Nat} {k : Syntax.LanguageDef.Source}
    {env : Engine.RelationEnv} {T : Setoid Pattern}

private theorem kept {scope : Option Frame} {bs cs : Bindings} {a : FreshnessCondition}
    (fresh : cs ∈ Guard.fresh scope bs a) : cs = bs := by
  unfold Guard.fresh at fresh
  split at fresh
  · split at fresh
    · exact List.mem_singleton.mp fresh
    · contradiction
  · contradiction

private theorem table {site : Frame} {bs out : Bindings} {ps : List Pattern} {rel : String}
    (query : PresentedQuery T env k bs rel ps out (some site)) :
    keys out = returning (keys bs) (.relationQuery rel ps) := by
  obtain ⟨_,_,_,_,more,fields,done⟩ := query
  rw [MatchOrder.merged (test := (· == ·)) done,
    MatchOrder.answered (site := site) (ps := ps) (bs := bs) (i := 0) fields]
  rfl

mutual
theorem aligned {x y : Pattern} {d : Witness} (e : Witness)
    (pair : Carries f index d e)
    (ok : Inputs.StepValid .schematic env k x e y (.equational T)) :
    step f index k d = some e := by
  cases ok with
  | equationalRule present hit yes _ =>
    cases pair with
    | rule i initial related =>
      have order := MatchOrder.head hit
      have heads := stored initial order
      have rest := ports_aligned _ related yes
      rw [order] at rest
      simp only [step,present,heads,rest,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
termination_by sizeOf e

theorem premise_aligned {site : Frame} {bs out : Bindings} {p : Premise}
    {d : Witness} (e : Witness) (pair : Carries f index d e)
    (ok : Inputs.PremiseValid .schematic env k site bs p e out (.equational T)) :
    premise f index k (keys bs) p d = some e ∧ keys out = returning (keys bs) p := by
  cases ok with
  | equationalFreshness fresh =>
    cases pair with
    | base seen =>
      obtain rfl := kept fresh
      exact ⟨by rw [premise,returning,stored seen rfl];rfl,rfl⟩
  | equationalQuery query =>
    cases pair with
    | base seen =>
      have order := table (site := site) query
      exact ⟨by rw [premise,stored seen order];rfl,order⟩
  | equationalStep edge _ _ yes _ hit merged =>
    cases pair with
    | step y inner answer result =>
      obtain ⟨_,_,read⟩ := hit
      have replyOrder := MatchOrder.output read
      have order := MatchOrder.resolved edge merged replyOrder
      have child := aligned _ inner yes
      refine ⟨?_,order⟩
      simp only [premise,edge,child,stored answer replyOrder,stored result order,
        Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  | equationalForAll _ every =>
    cases pair with
    | all bodies =>
      have sent := members_aligned _ bodies every
      exact ⟨by rw [premise,sent];rfl,rfl⟩
termination_by sizeOf e

theorem ports_aligned {site : Frame} {bs out : Bindings} {ps : List Premise}
    {ds : List Witness} (es : List Witness) (pair : List.Forall₂ (Carries f index) ds es)
    (ok : Inputs.PremisesValid .schematic env k site bs ps es out (.equational T)) :
    ports f index k (keys bs) ps ds = some es := by
  cases ok with
  | equationalNil => cases pair;rfl
  | equationalCons h t =>
    cases pair with
    | cons left right =>
      obtain ⟨first,order⟩ := premise_aligned _ left h
      have last := ports_aligned _ right t
      rw [order] at last
      simp only [ports,first,last,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
termination_by sizeOf es

theorem members_aligned {site : Frame} {bs : Bindings} {p : Premise}
    {x : String} {xs : List Pattern} {ds : List Witness} (es : List Witness)
    (pair : List.Forall₂ (Carries f index) ds es)
    (ok : Inputs.ForAllValid .schematic env k site bs x p xs es (.equational T)) :
    members f index k (localNames (keys bs) x) p ds = some es := by
  cases ok with
  | equationalNil => cases pair;rfl
  | equationalCons h t =>
    cases pair with
    | cons left right =>
      obtain ⟨first,_⟩ := premise_aligned _ left h
      have last := members_aligned _ right t
      rw [MatchOrder.local_keys] at first
      rw [members,first,last]
      rfl
termination_by sizeOf es
end

theorem direct {x y : Pattern} {d e : Witness} (pair : Carries f index d e)
    (ok : StepValid env k x e y) : step f index k d = some e :=
  aligned _ pair (stepValid_equational_of_presentation ⊥ e ok)

theorem unique {x x' y y' : Pattern} {d e e' : Witness} {T' : Setoid Pattern}
    (left : Carries f index d e) (right : Carries f index d e')
    (first : StepValid env k x e y (.equational T)) (last : StepValid env k x' e' y' (.equational T')) :
    e = e' :=
  Option.some.inj ((aligned _ left first).symm.trans (aligned _ right last))

#print axioms aligned
#print axioms direct
#print axioms unique

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Readback
