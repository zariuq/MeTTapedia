module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SlotImages

/-!
# Congruence permissions from a list of positions

Each source permission has an address in its original declaration list.
A receiving permission may have a different address and a different
field number. The finite comparison uses the whole formal application.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint Query)

variable {m n : Nat} {A B : Program} {a : ActionOf A B} {i j : Nat}

def atPosition (p : Program) (i : Nat) : Option Column := do
  let site ← p.source.sites[i]?
  let port ← position site
  let ⟨op,k⟩ ← port.field p.root.entry site
  return ⟨op,k,port.width⟩

namespace Column

theorem located {col : Column} (found : atPosition A i = some col) :
    ∃ (s : MovementTelescopes.Site) (p : Port), A.source.sites[i]? = some s ∧ position s = some p ∧
      p.field A.root.entry s = some ⟨col.head,col.slot⟩ ∧ p.width = col.width := by
  obtain ⟨s,here,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨p,active,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨op,k⟩,used,value⟩ := Option.bind_eq_some_iff.mp rest
  cases value
  exact ⟨s,p,here,active,used,rfl⟩

theorem active {x y : Query A.root} (part : A.child (.inl i) x = some y) :
    i < A.source.sites.length ∧ (atPosition A i).isSome := by
  obtain ⟨s,p,here,active,_,_,child⟩ := A.at_position part
  refine ⟨(List.getElem?_eq_some_iff.mp here).choose,?_⟩
  cases e : p.field A.root.entry s with
  | none =>
    obtain ⟨n,Γ,hs,g⟩ := x
    cases g <;> simp [Port.child,e] at child
  | some z => simp [atPosition,here,active,e]

theorem step {u v : Column} (one : atPosition A i = some u) (two : atPosition B j = some v)
    (f : Image a u v) {Γ : Context n} {hs : List (Call A.root.judgments n)}
    {x y : Endpoint n} {q : Query A.root}
    (part : A.child (.inl i) ⟨n,Γ,hs,.step x y⟩ = some q) :
    B.child (.inl j) (a.val.sequent ⟨n,Γ,hs,.step x y⟩) = some (a.val.sequent q) := by
  obtain ⟨s,p,atS,sp,read,sw⟩ := located one
  obtain ⟨t,r,atT,rp,next,rw'⟩ := located two
  simp only [Program.child,atS,sp,bind,Option.bind_some] at part
  obtain ⟨h,k,left,right,col,l,r',off,inner⟩ := Port.child_step.mp part
  cases Option.some.inj (col.symm.trans read)
  rw [← Port.field_slot read] at off
  rw [sw] at inner
  refine Option.bind_eq_some_iff.mpr ⟨_,atT,Option.bind_eq_some_iff.mpr ⟨_,rp,?_⟩⟩
  apply Port.child_step.mpr
  refine ⟨_,_,_,_,next,f.read l,f.read r',?_,?_⟩
  · rw [← Port.field_slot next]
    exact f.apart off
  · rw [rw']
    exact f.lift inner

private theorem positioned {x y : Query A.root} {s : MovementTelescopes.Site} {p : Port}
    (sel : A.source.sites[i]? = some s) (seen : position s = some p) :
    A.child (.inl i) x = some y ↔ p.child A.root s x = some y := by
  simp [Program.child,sel,seen]

theorem child {u v : Column} (one : atPosition A i = some u) (two : atPosition B j = some v)
    (f : Image a u v) {x y : Query A.root} (part : A.child (.inl i) x = some y) :
    B.child (.inl j) (a.val.sequent x) = some (a.val.sequent y) := by
  obtain ⟨s,p,atS,sp,_,_⟩ := located one
  obtain ⟨t,r,atT,rp,_,_⟩ := located two
  obtain ⟨n,Γ,hs,g⟩ := x
  cases g with
  | step => exact step one two f part
  | equation ty x y =>
    obtain ⟨m,Δ,ks,b,c,inside,same,rfl⟩ :=
      Port.child_equation.mp ((positioned atS sp).mp part)
    have mapped := step one two f ((positioned atS sp).mpr inside)
    apply (positioned atT rp).mpr
    apply Port.child_equation.mpr
    exact ⟨_,_,_,a.val.endpoint b,a.val.endpoint c,(positioned atT rp).mp mapped,
      congrArg (ConstantExpansion.expand a.val.symbols) same,rfl⟩
  | _ =>
    have bad := (positioned atS sp).mp part
    simp [Port.child] at bad

def independent (c : Column) := decide (c.slot ∉ c.head.before.result.support ∧
  ∀ l, c.slot ∉ (c.head.before.arguments.lookup l).support)

theorem replaces {v : Column} (two : atPosition B j = some v) (free : v.independent) :
    B.Replaces j := by
  refine Program.replaces_of_independent fun s p op k atS act present => ?_
  simp only [atPosition,atS,act,present,bind,pure,Option.bind_some] at two
  cases two
  simpa [independent,Independent] using free

end Column

/-- Only marked sites participate. A movement with side conditions
does not license a position. -/
def positionImages (a : ActionOf A B) : Bool :=
  (List.range A.source.sites.length).all fun i =>
    (atPosition A i).all fun u =>
      (List.range B.source.sites.length).any fun j =>
        (atPosition B j).any fun v => Column.fits a u v && v.independent

theorem at_position (ok : positionImages a) {x y : Query A.root}
    (part : A.child (.inl i) x = some y) :
    ∃ j, B.child (.inl j) (a.val.sequent x) = some (a.val.sequent y) ∧ B.Replaces j := by
  obtain ⟨bound,on⟩ := Column.active part
  obtain ⟨u,first⟩ := Option.isSome_iff_exists.mp on
  have found := List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  rw [first,Option.all_some] at found
  obtain ⟨j,_,last⟩ := List.any_eq_true.mp found
  obtain ⟨v,second,good⟩ := (Option.any_eq_true ..).mp last
  obtain ⟨fits,room⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨f⟩ := Column.fits_iff.mp fits
  exact ⟨j,Column.child first second f part,Column.replaces second room⟩

#print axioms at_position

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
