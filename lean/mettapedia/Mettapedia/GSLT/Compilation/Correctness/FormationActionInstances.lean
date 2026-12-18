module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionClaims

/-!
# Transport of one selected inference instance and its premise positions
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Judgments.Meaning (Instance Leaf slots names readCall readFacts weakening signature)
open Mettapedia.TypeTheory.TelescopeJudgment (weakenHyps)

namespace Arrow

variable {P Q : Stage} (f : Arrow P Q)

def site (i : Fin P.rules.length) : Fin Q.rules.length :=
  ⟨f.index i.val,(List.getElem?_eq_some_iff.mp
    (f.rule (List.getElem?_eq_getElem i.isLt))).choose⟩

theorem at_site (i : Fin P.rules.length) :
    Q.rules.get (f.site i) = inference f.symbols (P.rules.get i) :=
  Option.some.inj ((List.getElem?_eq_getElem (f.site i).isLt).symm.trans
    (f.rule (List.getElem?_eq_getElem i.isLt)))

theorem width (i : Fin P.rules.length) :
    (slots (Q.rules.get (f.site i))).length = (slots (P.rules.get i)).length := by
  rw [f.at_site,premises,List.length_map]

def port (i : Fin P.rules.length) (k : Fin (slots (Q.rules.get (f.site i))).length) :
    Fin (slots (P.rules.get i)).length := k.cast (f.width i)

theorem at_port (i : Fin P.rules.length) (k : Fin (slots (Q.rules.get (f.site i))).length) :
    (slots (Q.rules.get (f.site i))).get k =
      leaf f.symbols ((slots (P.rules.get i)).get (f.port i k)) := by
  apply Option.some.inj
  have appearance : (slots (Q.rules.get (f.site i)))[k.val]? =
      some (leaf f.symbols ((slots (P.rules.get i)).get (f.port i k))) := by
    have read := congrArg (fun r => (slots r)[k.val]?) (f.at_site i)
    apply read.trans
    rw [premises,List.getElem?_map]
    have bound : k.val < (slots (P.rules.get i)).length := (f.port i k).isLt
    rw [List.getElem?_eq_getElem bound]
    rfl
  exact (List.getElem?_eq_getElem k.isLt).symm.trans appearance

variable {v : P.value} {i : Fin P.rules.length}

def send (u : Instance P.model P.heads (P.rules.get i) v)
    (ok : allowed f.symbols u.assign (P.rules.get i)) :
    Instance Q.model Q.heads (Q.rules.get (f.site i)) (f.value v) where
  assign := assignment f.symbols u.assign
  concl := by
    rw [f.at_site]
    exact f.actual u.concl
  premises := by
    intro l mem
    rw [f.at_site,premises] at mem
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp (u.premises _ seen)
    simp only [leaf,same_names]
    exact Option.isSome_iff_exists.mpr ⟨_,f.actual read⟩
  facts := by
    intro l mem
    rw [f.at_site,premises] at mem
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp (u.facts _ seen)
    simp only [leaf,same_length]
    exact Option.isSome_iff_exists.mpr ⟨_,f.facts read⟩
  conditions := by
    rw [f.at_site]
    exact (f.checked_iff u.conditions).mpr ok

theorem receives_iff (u : Instance P.model P.heads (P.rules.get i) v) :
    (∃ h : Instance Q.model Q.heads (Q.rules.get (f.site i)) (f.value v),
      h.assign = assignment f.symbols u.assign) ↔
      allowed f.symbols u.assign (P.rules.get i) := by
  constructor
  · rintro ⟨h,eq⟩
    apply (f.checked_iff u.conditions).mp
    rw [← f.at_site i,← eq]
    exact h.conditions
  · intro ok
    exact ⟨f.send u ok,rfl⟩

/-- A scoped child weakens the old context once for each binder.
Changing the sorts leaves the de Bruijn positions untouched. -/
theorem weaken (Γ : List TypeExpr) (n : Nat) (hs : List P.value) :
    (weakenHyps (Γ := n) (Jd := Judgments.Meaning.judgments P.model P.heads)
      weakening.wk Γ hs).map f.value =
    weakenHyps (Γ := n) (Jd := Judgments.Meaning.judgments Q.model Q.heads)
      weakening.wk (Γ.map f.sort) (hs.map f.value) := by
  induction Γ generalizing n hs with
  | nil => rfl
  | cons A Γ ih =>
    change (weakenHyps (Γ := n+1) (Jd := Judgments.Meaning.judgments P.model P.heads)
      weakening.wk Γ (hs.map (Judgments.Meaning.actJ P.model P.heads (·+1)))).map f.value =
      weakenHyps (Γ := n+1) (Jd := Judgments.Meaning.judgments Q.model Q.heads)
      weakening.wk (Γ.map f.sort)
        ((hs.map f.value).map (Judgments.Meaning.actJ Q.model Q.heads (·+1)))
    erw [ih (n+1),List.map_map,List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => f.value_ren _ x

theorem extension (Γ : List TypeExpr) (n : Nat) :
    Judgments.Meaning.contexts.extAll n Γ =
      Judgments.Meaning.contexts.extAll n (Γ.map f.sort) := by
  induction Γ generalizing n with
  | nil => rfl
  | cons _ Γ ih => exact ih (n+1)

#print axioms at_port
#print axioms receives_iff
#print axioms weaken

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
