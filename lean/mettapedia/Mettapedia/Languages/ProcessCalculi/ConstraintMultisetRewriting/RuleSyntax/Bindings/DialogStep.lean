module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog

/-!
# The response and the suspended computation change together

The address of each input is chosen before opening it. A response
requires a real task and a real host at distinct live addresses.
Both resulting occurrences are fresh.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Adaptive (Returns thenDo done)
open Interface (Frames)
open Worlds.Packages (Term extend)
open LocalProgram (System consistent)
open MeTTaCalculus.OccurrenceCommits (fire)
open Relation (ReflTransGen)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Q A E J O G : Type} {R : Q → Type}


abbrev Data (Tm : Obj → Type) (J : Type) (R : Q → Type) (A E : Type) :=
  Term Tm (Cell J R A E)

abbrev World (Tm : Obj → Type) (O G J : Type) (R : Q → Type) (A E : Type) :=
  Snapshot (Data Tm J R A E) O G

abbrev Edit (Tm : Obj → Type) (Hom : Obj → Obj → Type)
    (O G J : Type) (R : Q → Type) (A E : Type) (a : Obj) :=
  Change (Data Tm J R A E) Hom O G a

variable (X : Frames Tm Hom) (H : Handler J R E) (prior : G)

def replace (a : Obj) (i : Sites O) (u : Task J R A) (f : E) : Edit Tm Hom O G J R A E a :=
  ⟨a,X.id a,⟨[i.job,i.host],[],[i.resume,i.update]⟩,[],
    [.inr (.inl u),.inr (.inr f)],[]⟩

def machine : System (fun _ => Service J R E) (Data Tm J R A E) Hom O G where
  Site _ := PUnit.{1}
  Input _ := Sites O
  service _ := meaning H
  code a _ i := thenDo (issue i) fun p => done (replace X a i p.1 p.2)
  prior _ _ := prior

variable [DecidableEq O] (s : World Tm O G J R A E)

abbrev execution := LocalProgram.execute (extend X (Cell J R A E))
  (consistent (extend X _)) (machine (O := O) X H prior)

def live (i : O) (v : Cell J R A E) : Prop := i ∈ s.present ∧ s.label i = .inr v

theorem slot (i : O) (v : Cell J R A E) :
    (Access.atCut s).slot i = some (.inr v) ↔ live s i v := by
  simp [live,Access.atCut]

def fresh (i : Sites O) :=
  i.resume ≠ i.update ∧ i.resume ∉ s.present ∧ i.update ∉ s.present

def valid := consistent (extend X _) s.frame s.facts

def received (i : Sites O) (u : Task J R A) (f : E) : Prop :=
  ∃ t e, live s i.job (.inl t) ∧ live s i.host (.inr e) ∧ Respond H t e u f

abbrev change (i : Sites O) (u : Task J R A) (f : E) : Edit Tm Hom O G J R A E s.frame :=
  replace X s.frame i u f

def next (i : Sites O) (u : Task J R A) (f : E) :=
  publish (extend X _) s (change X s i u f)

theorem proposed (i : Sites O) (p : Edit Tm Hom O G J R A E s.frame) :
    (∃ h, LocalProgram.issued (machine X H prior) s PUnit.unit i h p) ↔
      ∃ u f, received H s i u f ∧ change X s i u f = p := by
  change Returns (Access.meaning (meaning H) (Access.atCut s))
    (thenDo (issue i) fun r => done (change X s i r.1 r.2)) p ↔ _
  rw [Adaptive.returns_then]
  simp only [Prod.exists,Adaptive.returns_done,issued_iff,slot,received]

theorem fresh_iff (i : Sites O) (u : Task J R A) (f : E)
    (got : received H s i u f) :
    (change X s i u f).Legal s ↔ fresh s i := by
  obtain ⟨t,e,⟨job,j⟩,⟨host,k⟩,_⟩ := got
  have ne : i.job ≠ i.host := by
    intro eq
    rw [eq] at j
    cases j.symm.trans k
  rw [Change.legal_iff]
  constructor
  · intro h
    have d := Finset.disjoint_left.mp h.2.2.2.1.fresh
    exact ⟨by simpa [change,replace] using h.2.1,
      d (by simp [change,replace,Selection.commit]),d (by simp [change,replace,Selection.commit])⟩
  · rintro ⟨diff,r,v⟩
    refine ⟨?_,?_,rfl,⟨?_,?_,?_,?_,?_⟩,?_⟩ <;>
      simp [change,replace,Selection.commit,Finset.insert_subset_iff,job,host,ne,diff,r,v]

omit [DecidableEq O] in
theorem facts (i : Sites O) (u : Task J R A) (f : E) :
    (change X s i u f).facts (extend X _) s = s.facts := by
  simp only [Change.facts,change,replace]
  have h : ∀ t : Data Tm J R A E s.frame,
      (extend X _).act (X.id s.frame) t = t := (extend X _).act_id
  simp [h]
  exact List.append_nil _

theorem step_iff (t : World Tm O G J R A E) :
    (execution X H prior).Moves s t ↔ valid X s ∧
      ∃ i u f, received H s i u f ∧ fresh s i ∧ next X s i u f = t := by
  rw [execution,LocalProgram.produces]
  constructor
  · rintro ⟨⟨⟩,i,h,p,issued,leg,ok,rfl⟩
    obtain ⟨u,f,active,rfl⟩ := (proposed X H prior s i p).mp ⟨h,issued⟩
    rw [facts X s i u f] at ok
    exact ⟨ok,i,u,f,active,(fresh_iff X H s i u f active).mp leg,rfl⟩
  · rintro ⟨law,i,u,f,active,free,rfl⟩
    obtain ⟨log,ok⟩ := (proposed X H prior s i _).mpr ⟨u,f,active,rfl⟩
    exact ⟨PUnit.unit,_,log,_,ok,(fresh_iff X H s i u f active).mpr free,
      by rw [facts X s i u f]; exact law,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog
