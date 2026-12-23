module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StepConversions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EquationColumns

/-!
# Changing the display of an action between conversions

A new display can retype an endpoint, reorder local assumptions or
introduce a computational redex. The source and target sorts of the
action can differ. Move each adjacent equation to the original display,
use the action there, then restore both chosen displays together.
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

structure Alternatives (P : Program) (a b : Endpoint n) : Prop where
  type : Related P.root a.type b.type
  value : Related P.root a.value b.value

namespace Alternatives

theorem refl (a : Endpoint n) : Alternatives P a a := ⟨.same _,.same _⟩

theorem symm (u : Alternatives P a b) : Alternatives P b a :=
  ⟨.symm u.type,.symm u.value⟩

theorem trans (u : Alternatives P a b) (v : Alternatives P b c) : Alternatives P a c :=
  ⟨.trans u.type v.type,.trans u.value v.value⟩

theorem together (u : Alternatives P a b) (v : Alternatives P c d) :
    ∃ k, P.Displayed k a b ∧ P.Displayed k c d := by
  obtain ⟨k,ready⟩ := Motion.Display.simultaneous (T := P.root)
    (ps := [(a.type,b.type),(a.value,b.value),(c.type,d.type),(c.value,d.value)]) (by
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨u.type,u.value,v.type,v.value⟩)
  have both := ready k le_rfl
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at both
  exact ⟨k,⟨both.1,both.2.1⟩,both.2.2⟩

theorem exchange (sorts : P.Retypes) (asks : Related P.root a.type b.type)
    (first : AtPoint P.root ⟨_,Γ,hs,a⟩) (last : AtPoint P.root ⟨_,Γ,ks,b⟩) :
    AtPoint P.root ⟨_,Γ,ks,⟨b.type,a.value⟩⟩ := by
  obtain ⟨_,ok⟩ := Motion.Display.related_iff.mp asks
  exact sorts first last ok

variable {ha : AtPoint P.root ⟨n,Γ,hs,a⟩} {hb : AtPoint P.root ⟨n,Γ,hs,b⟩}
  {hc : AtPoint P.root ⟨n,Γ,ks,c⟩} {hd : AtPoint P.root ⟨n,Γ,ks,d⟩}

theorem action (facts : ∀ q, q ∈ hs ↔ q ∈ ks) (left : Alternatives P a c)
    (right : Alternatives P b d) (go : P.LocalEdge ⟨_,ha⟩ ⟨_,hb⟩) :
    P.LocalEdge ⟨_,hc⟩ ⟨_,hd⟩ := by
  obtain ⟨_,l,r⟩ := left.together right
  exact edge_display facts l r go

theorem equation (facts : ∀ q, q ∈ hs ↔ q ∈ ks) (left : Alternatives P a c)
    (right : Alternatives P b d) (types : a.type = b.type) (others : c.type = d.type)
    (eq : P.sourceGraph.Equiv ⟨_,ha⟩ ⟨_,hb⟩) : P.sourceGraph.Equiv ⟨_,hc⟩ ⟨_,hd⟩ := by
  obtain ⟨_,l,r⟩ := left.together right
  exact conversion_display facts l r types others eq

theorem around (sorts : P.Retypes) (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (left : Alternatives P a c) (right : Alternatives P b d) (go : Framed (P := P) ⟨_,ha⟩ ⟨_,hb⟩) :
    Framed (P := P) ⟨_,hc⟩ ⟨_,hd⟩ := by
  rintro ⟨s,source⟩ ⟨t,target⟩ before after
  obtain ⟨x,es⟩ := Level.of_conversion (.symm _ _ before)
  obtain ⟨y,et⟩ := Level.of_conversion after
  change s = ⟨_,Γ,ks,⟨c.type,x⟩⟩ at es
  change t = ⟨_,Γ,ks,⟨d.type,y⟩⟩ at et
  subst s t
  have x' := exchange (a := ⟨c.type,x⟩) sorts left.symm.type source ha
  have y' := exchange (a := ⟨d.type,y⟩) sorts right.symm.type target hb
  have f : ∀ q, q ∈ ks ↔ q ∈ hs := fun q => (facts q).symm
  have l : P.sourceGraph.Equiv ⟨_,x'⟩ ⟨_,ha⟩ :=
    equation (a := ⟨c.type,x⟩) (c := ⟨a.type,x⟩) f ⟨left.symm.type,.same _⟩ left.symm rfl rfl before
  have r : P.sourceGraph.Equiv ⟨_,hb⟩ ⟨_,y'⟩ :=
    equation (b := ⟨d.type,y⟩) (d := ⟨b.type,y⟩) f right.symm ⟨right.symm.type,.same _⟩ rfl rfl after
  exact action (a := ⟨a.type,x⟩) (b := ⟨b.type,y⟩) facts
    ⟨left.type,.same _⟩ ⟨right.type,.same _⟩ (go l r)

end Alternatives

theorem Framed.compatible {x y s t : P.State} (h : Framed x y) (l : P.sourceGraph.Equiv s x)
    (r : P.sourceGraph.Equiv y t) : Framed s t :=
  fun _ _ one two => h (.trans _ _ _ one l) (.trans _ _ _ r two)

#print axioms Alternatives.around

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
