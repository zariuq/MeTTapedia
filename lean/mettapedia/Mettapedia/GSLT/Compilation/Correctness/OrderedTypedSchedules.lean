module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedTypedChains

/-!
# Typed transport along independent paths

One source derivation determines all receiving proof trees. Formation
recovery may still return several readings for a given tree. Each
successful reading carries a connected chain of judgments and all
selected occurrences. A common finite support retains the entire
chain. Composition concatenates the actual receiving readings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Schedule

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeExpr mapTypeExpr_comp mapTypeExpr_id)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open ContextualReduction (Judgment)
open TypedOccurrences (Support)
open Native.Typed (rootOf)

abbrev Related (v : View) (r : Schedule) (A B : Stage) :=
  Sends v A.provider A.definition B.provider B.definition r

def Carried (v : View) (r : Schedule) (f : LanguageDefSymbolMap)
    {A B : Stage} (p : A.Visit) (qs : List B.Visit) : Prop :=
  p.observed ∧ Related v r A B (rootOf p) ∧
  Chain B (p.question.free.map f) (FormationImages.types f p.question.ambient)
    (mapTypeExpr f p.question.input) (mapTypeExpr f p.question.output) (r.steps (rootOf p)) qs

def choices (v : View) (r : Schedule) (f : LanguageDefSymbolMap)
    {A : Stage} (B : Stage) (p : A.Visit) (ports : List TypeExpr) (n : Nat) :=
  if p.verify n && accepts v r A.provider A.definition B.provider B.definition (rootOf p)
  then Chain.recover B (p.question.free.map f) (FormationImages.types f p.question.ambient) n
    (mapTypeExpr f p.question.input) (mapTypeExpr f p.question.output) (r.steps (rootOf p)) ports
  else []

variable {v : View} {r t : Schedule} {f g : LanguageDefSymbolMap} {A B C : Stage}
    {p : A.Visit} {qs : List B.Visit} {zs : List (List C.Visit)}

theorem sound {ports : List TypeExpr} {n : Nat} (hit : qs ∈ choices v r f B p ports n) :
    Carried v r f p qs := by
  unfold choices at hit
  split at hit
  · rename_i yes
    simp only [Bool.and_eq_true] at yes
    exact ⟨ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ yes.1,
      accepts_iff.mp yes.2,Chain.recovered hit⟩
  · contradiction

theorem eventual (h : Carried v r f p qs) :
    ∃ ports k, ∀ n ≥ k, qs ∈ choices v r f B p ports n := by
  obtain ⟨m,first⟩ := p.eventually h.1
  obtain ⟨ports,k,rest⟩ := h.2.2.eventual
  refine ⟨ports,max m k,fun n le => ?_⟩
  rw [choices,first n (le_trans (le_max_left ..) le),accepts_iff.mpr h.2.1]
  exact rest n (le_trans (le_max_right ..) le)

theorem complete :
    (∃ ports n, qs ∈ choices v r f B p ports n) ↔ Carried v r f p qs := by
  constructor
  · rintro ⟨_,_,hit⟩
    exact sound hit
  · intro h
    obtain ⟨ports,k,ok⟩ := eventual h
    exact ⟨ports,k,ok k le_rfl⟩

namespace Carried

theorem support (h : Carried v r f p qs) :
    ∃ keys, ∀ G, Support.Retains p.question.free G keys →
      Carried v r f (p.under G) (qs.map (fun q => q.under (G.map f))) := by
  obtain ⟨xs,left⟩ := p.supported h.1
  obtain ⟨ys,right⟩ := h.2.2.support
  refine ⟨xs ++ ys,fun G holds => ⟨left G holds.left,h.2.1,right _ ?_⟩⟩
  intro x seen u lookup
  change (p.question.free x).map _ = some u at lookup
  obtain ⟨a,atX,rfl⟩ := Option.map_eq_some_iff.mp lookup
  change (G x).map _ = _
  rw [holds.right x seen a atX]
  rfl

theorem identity (v : View) (ok : p.observed) :
    Carried v (Route.via .identity).schedule .id p [p] := by
  refine ⟨ok,Route.schedule_iff.mpr (Route.via_iff.mpr (Linked.identity ?_)),?_⟩
  · obtain ⟨tr,_⟩ := ok
    exact tr.valid (fun _ => rfl)
  · rw [FreeTypeContext.map_id,FormationImages.types_id,mapTypeExpr_id,mapTypeExpr_id,
      Route.scheduled_steps]
    change Chain _ _ _ _ _ [Plan.identity.send (rootOf p)] _
    rw [Plan.send_id]
    exact .cons rfl ok (.nil _)

theorem expand {F : FreeTypeContext} {Γ : List TypeExpr} {i j : TypeExpr} {cs : List Call}
    (chain : Chain B F Γ i j cs qs) (next : List.Forall₂ (Carried v t g) qs zs) :
    (∀ a ∈ cs, Related v t B C a) ∧
    Chain C (F.map g) (FormationImages.types g Γ) (mapTypeExpr g i) (mapTypeExpr g j)
      (cs.flatMap t.steps) zs.flatten := by
  induction chain generalizing zs with
  | nil =>
    cases next
    exact ⟨(fun _ h => nomatch h),.nil _⟩
  | @cons q i j k cs qs seen ok rest ih =>
    cases next with
    | cons h more =>
      obtain ⟨sent,read⟩ := ih more
      constructor
      · intro a mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact h.2.1
        · exact sent a m
      · have first := h.2.2
        rw [seen] at first
        rw [List.flatMap_cons,List.flatten_cons]
        exact first.append read

theorem compose (left : Carried v r f p qs) (next : List.Forall₂ (Carried v t g) qs zs) :
    Carried v (r.comp t) (f.comp g) p zs.flatten := by
  obtain ⟨sent,chain⟩ := expand left.2.2 next
  refine ⟨left.1,left.2.1.compose sent,?_⟩
  rw [FreeTypeContext.map_comp,FormationImages.types_comp,mapTypeExpr_comp,mapTypeExpr_comp,
    steps_comp]
  exact chain

end Carried

#print axioms complete
#print axioms Carried.support
#print axioms Carried.identity
#print axioms Carried.compose

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Schedule
