module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedOpenGroups

/-!
# One open rule image for all assignments

Read the local body without discharging the recursive calls. These
reads across a family of assignments determine a single open proof
with an indexed list of hypotheses. Its specialization uses only
the exact child claims at those indices. Every instantiated call
retains its native scope, endpoints and complete witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

open EngineCoded.Schematic.Uniform
open Conversion (Claim Label rules dataOf)

open Change (assign)
open Structural (Event)

variable {D : Type} {v : View} {E : RelationEnv} {L : LanguageDef.Source}
    {s : Frame} {bs z : D → Bindings} {marks : D → List Mark}
    {ps : List Premise} {d : Nat} {raw : List Witness}

theorem split_sequence {b t : Bindings} {p : Premise} {w : Witness}
    {ws : List Witness} {ms : List Mark}
    (seen : sequence v E L s b (p :: ps) (w :: ws) = some (ms,t)) :
    ∃ head mid tail, Native.one v E L s b p w = some (head,mid) ∧
      sequence v E L (schematic.next s) mid ps ws = some (tail,t) ∧ ms = head ++ tail := by
  simp only [sequence,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at seen
  obtain ⟨⟨head,m⟩,first,⟨tail,r⟩,last,rfl,rfl⟩ := seen
  exact ⟨_,_,_,first,last,rfl⟩

theorem buildList (σ : D → Assignment) {ws : List Proof}
    (ok : recordList L d s ps raw = some ws)
    (hit : ∀ δ, sequence v E L s (bs δ) ps (ws.map (Proof.applyTo (σ δ))) =
      some (marks δ,z δ)) :
    Built E L marks (fun δ => .premises s (bs δ) ps (ws.map (Proof.applyTo (σ δ))) (z δ)) := by
  induction raw generalizing s ps ws bs marks with
  | nil =>
    cases ps <;> cases ok
    have facts (δ : D) : [] = marks δ ∧ bs δ = z δ := Prod.mk.inj (Option.some.inj (hit δ))
    have same : bs = z := funext fun δ => (facts δ).2
    subst z
    exact ⟨[],fun δ => by rw [← (facts δ).1];rfl,fun _ _ => Open.nil _ _⟩
  | cons r rs ih =>
    cases ps <;> try cases ok
    simp only [recordList,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨w,here,ws,later,rfl⟩ := ok
    simp only [List.map_cons] at hit ⊢
    choose head mid tail first last both using fun δ => split_sequence (hit δ)
    obtain ⟨xs,initial,left⟩ := buildOne σ w here first
    obtain ⟨ys,final,right⟩ := ih later last
    refine ⟨xs++ys,fun δ => ?_,fun Γ provided => ?_⟩
    · rw [both,calls_append,initial,final,List.map_append]
    · exact Open.cons _ _ mid _ _ _ _ _ (left Γ (take_left provided)) (right Γ (take_right provided))

theorem split_rule {x y : Pattern} {i : Nat} {r : RewriteRule} {b : Bindings}
    {ws : List Witness} {ms : List Mark}
    (site : L.rewrites[i]? = some r)
    (seen : read v E L ⟨d,x,.rule i b ws,y⟩ = some ms) :
    ∃ final, sequence v E L (schematic.start r) b r.premises ws = some (ms,final) ∧
      rules E (dataOf L) (.step x (.rule i b ws) y) (.rule final) =
        some [.premises (schematic.start r) b r.premises ws final] := by
  simp only [read,site,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at seen
  obtain ⟨_,initial,⟨a,z⟩,body,_,out,rfl⟩ := seen
  refine ⟨_,body,?_⟩
  simp only [rules,Conversion.stepRule,Conversion.witnessRule,dataOf,site,
    Conversion.listed_iff.mpr (passed initial),decide_eq_true (passed out),
    Bool.and_self,ite_true]

variable {a : Call} {t : Application} (σ : D → Assignment)

theorem build (ok : annotate L a = some t)
    (localReads : ∀ δ, read v E L (t.specialize (σ δ)) = some (marks δ)) :
    Built E L marks (fun δ => (t.specialize (σ δ)).claim) := by
  obtain ⟨d,x,w,y⟩ := a
  cases w <;> try cases ok
  case rule i bs ws =>
    simp only [annotate,record,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,⟨r,site,ts,items,rfl⟩,rfl⟩ := ok
    simp only [Application.specialize,Application.erase,Change.act,Change.proof,
      Proof.erase,show ∀ δ, (assign (σ δ)).site = id from fun _ => rfl,id_eq,
      show ∀ δ, (assign (σ δ)).keep i = (fun _ => true) from fun _ => rfl,assignedList] at localReads ⊢
    choose final body line using fun δ => split_rule site (localReads δ)
    obtain ⟨slots,hit,arg⟩ := buildList σ items body
    refine ⟨slots,hit,fun Γ supplied => ?_⟩
    exact Open.rule _ _ _ final _ line (arg Γ supplied)

theorem open_application (ok : annotate L a = some t)
    (localReads : ∀ δ, ∃ ms, read v E L (t.specialize (σ δ)) = some ms) :
    ∃ slots, (∀ δ, localCalls v E L (t.specialize (σ δ)) = some (slots.map (· δ))) ∧
      Open E L (requests slots) (fun δ => (t.specialize (σ δ)).claim) := by
  choose ms seen using localReads
  obtain ⟨slots,hit,proof⟩ := (build σ ok seen).opened
  exact ⟨slots,fun δ => by rw [localCalls,seen,Option.map_some,hit],proof⟩

theorem discharge {A : Stage} {q : D → Call} {slots : List (D → Call)}
    (mode : A.reading = .equational)
    (proof : Open A.provider A.definition (requests slots) (fun δ => (q δ).claim))
    (δ : D) (supplied : ∀ i : Fin slots.length, (slots.get i δ).valid A.provider A.definition) :
    Event.program A (q δ).event := by
  apply Open.program mode (x := fun e => (q e).start) (y := fun e => (q e).finish)
    (w := fun e => (q e).proof) proof δ
  intro i
  let j : Fin slots.length := ⟨i.val,by simpa [requests] using i.isLt⟩
  have eq : (requests slots).get i δ = (slots.get j δ).claim := by
    erw [List.get_eq_getElem,List.getElem_map]
    rfl
  rw [eq]
  exact stepValid_equational_of_presentation _ _ (supplied j)

#print axioms build
#print axioms open_application
#print axioms discharge

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
