module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RuleReceipt
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Locality

/-!
# A bijection of enabled firings under request expansion

The forward map expands the original firing into its explicit requests.
The reverse implication reads the same record back with the original
program still fixed. It cannot change a choice of rule, opening,
occurrence or collection answer. This gives a multiplicity-preserving
bisimulation with independent actions on the two systems.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule

open Interface (Frames)
open LocalProgram (consistent)
open MeTTaCalculus.OccurrenceCommits

universe uObj uExt uSite
variable {Obj : Type uObj} {O Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {E : Extensions.{uObj,0,uExt} Hom} {P : Program.{uObj,0,uSite} Tm}
  [DecidableEq O] [One Q] (X : Frames Tm Hom) (order : Bulk.Listing O)

abbrev EnabledRule (E : Extensions.{uObj,0,uExt} Hom) (P : Program.{uObj,0,uSite} Tm) (u : State Tm O) :=
  {f : Firing O E P u.frame // f.Admits X u}

abbrev Realized (E : Extensions.{uObj,0,uExt} Hom) (P : Program.{uObj,0,uSite} Tm)
    (s : Snapshot Tm O Q) :=
  Locality.Choice X (consistent X) (machine X order Q E P) s

variable (s : Snapshot Tm O Q)

theorem expand_valid (f : EnabledRule X E P (underlying s)) :
    let p : Change Tm Hom O Q s.frame := Exact.delta X (underlying s) f.val
    let log := receipt X order s f.val
    offered X order s f.val p f.val.site f.val.ext log ∧ p.Legal s ∧ consistent X p.target (p.facts X s) := by
  intro p log
  obtain ⟨xs,h,ok,law⟩ := (admitted_iff X order s f.val p f.val.site f.val.ext).mpr
    ⟨rfl,rfl,f.property,rfl⟩
  rw [canonical X order s h] at h
  exact ⟨h,ok,law⟩

def expand (f : EnabledRule X E P (underlying s)) : Realized X order E P s :=
  ⟨⟨f.val.site,f.val.ext,receipt X order s f.val,Exact.delta X (underlying s) f.val,
    (projects ..).mpr ⟨f.val,(expand_valid X order s f).1⟩⟩,(expand_valid X order s f).2⟩

theorem expand_injective : Function.Injective (expand (E := E) (P := P) X order s) := by
  intro f g same
  have site : f.val.site = g.val.site := congrArg (fun e => e.val.site) same
  have ext : f.val.ext = g.val.ext := congrArg (fun e => e.val.input) same
  have log : receipt X order s f.val = receipt X order s g.val :=
    congrArg (fun e => e.val.log) same
  have orig := (expand_valid X order s f).1
  have next := (expand_valid X order s g).1
  unfold offered at orig next
  rw [site,ext,log] at orig
  exact Subtype.ext (congrArg Prod.fst (orig.1.determined next.1))

theorem expand_surjective : Function.Surjective (expand (E := E) (P := P) X order s) := by
  rintro ⟨⟨i,e,log,p,run⟩,ok,law⟩
  obtain ⟨f,h⟩ := (projects X order s p i e log).mp run
  have log_eq := canonical X order s h
  obtain ⟨rfl,rfl,ad,rfl⟩ := (admitted_iff X order s f p i e).mp ⟨log,h,ok,law⟩
  subst log
  exact ⟨⟨f,ad⟩,rfl⟩

/-- Neither domain needs to be finite or decidable. The forward map is
given as code. The inverse uses uniqueness on the successful image. -/
noncomputable def events :
    EnabledRule X E P (underlying s) ≃ Realized X order E P s :=
  Equiv.ofBijective (expand X order s) ⟨expand_injective X order s,expand_surjective X order s⟩

abbrev Action (Tm : Obj → Type) (Hom : Obj → Obj → Type) (O Q : Type)
    (P : Program.{uObj,0,uSite} Tm) := (a : Obj) × P.Site × Change Tm Hom O Q a

def original (Q : Type) [One Q] (E : Extensions.{uObj,0,uExt} Hom) (P : Program.{uObj,0,uSite} Tm) :
    Interface.EventMultiplicity.System (State Tm O) (Action Tm Hom O Q P) where
  Choice := EnabledRule X E P
  action u f := ⟨u.frame,f.val.site,Exact.delta X u f.val⟩
  next u f := f.val.result X u

def expanded (Q : Type) [One Q] (E : Extensions.{uObj,0,uExt} Hom) (P : Program.{uObj,0,uSite} Tm) :
    Interface.EventMultiplicity.System (Snapshot Tm O Q) (Action Tm Hom O Q P) where
  Choice := Realized X order E P
  action x f := ⟨x.frame,f.val.site,f.val.change⟩
  next x f := publish X x f.val.change

noncomputable def bisimulation (Q : Type) [One Q]
    (E : Extensions.{uObj,0,uExt} Hom) (P : Program.{uObj,0,uSite} Tm) :
    Interface.EventMultiplicity.Bisimulation
      (original (O := O) X Q E P) (expanded X order Q E P) (fun u x => underlying x = u) where
  choices {u x} h := by subst u; exact events X order x
  actions {u x} h f := by subst u; rfl
  successors {u x} h f := by subst u; exact Exact.publish_delta X x f.val

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule
