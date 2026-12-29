module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicBlock
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoryNames
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DisplayBlock
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorSupport

/-!
# Why external positions cannot refer to unpublished names

A conversion in the old theory can mention only names available
there, even if the spelling dictionary also has entries for future
names. Apply this bound in the successively extended local contexts.
Recursive occurrences use the variables for the group. Their domains
and indices still come from outside that group.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision (Theory familyJ)
open Mettapedia.GSLT.LanguageDef.Parametric
open Files (Names)
open ScopedConstructors (Width)
open Ordinary (params)
open _root_.Lean (Name)

namespace FamilyReading

variable {N : Type} {t : Theory} {d : InductDecl} {U i j k : Nat}
    {Γ xs is : List Expr} {fs : List Spec.Field} {us : List Lean4Lean.VLevel}
    {R : CoreReadback.Book N U} {mark : Nat → Option Bool} {a : Features}
    {hidden : List Name} {P : Name → Prop}

theorem fresh (valid : t.Valid) (prior : NameCoverage.Bound t)
    (openNames : ∀ n ∈ hidden, t.env.lookup n = none) :
    NameSources (· ∉ hidden) t.visible t.equations .safe := by
  apply prior.mono
  rintro n ⟨_,hit,_⟩ present
  rw [Theory.visible,valid.revision] at hit
  simp [Revision.visible,Env.hideProofs,openNames n present] at hit

theorem telescope_names (valid : t.Valid) (book : NameSources P t.visible t.equations .safe)
    (typed : (familyJ t .safe).TelWF U Γ xs) (prior : ContextNamesIn P (Γ.map LocalDecl.cdecl)) :
    (∀ x ∈ xs, x.NamesIn P) ∧ ContextNamesIn P ((xs.reverse ++ Γ).map LocalDecl.cdecl) := by
  induction xs generalizing Γ with
  | nil => exact ⟨(fun _ h => nomatch h),prior⟩
  | cons x xs ih =>
    obtain ⟨⟨_,domain⟩,rest⟩ := typed
    have first := ((Revision.Derives.forget (fun _ => valid.hidden) domain).namesIn book prior).1
    obtain ⟨later,total⟩ := ih (Γ := x::Γ) rest ⟨prior,first⟩
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨List.forall_mem_cons.mpr ⟨first,later⟩,total⟩

theorem argument_names {f : Expr} (support : (f.appN (xs.map (fun x => x.liftN i k))).NamesIn P) :
    ∀ x ∈ xs, x.NamesIn P := by
  induction xs generalizing f with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    rw [List.map_cons,Expr.appN_cons] at support
    exact List.forall_mem_cons.mpr ⟨(Expr.namesIn_liftN ..).mp support.fn.2,ih support⟩

theorem field_names {f : Spec.Field} (support : (localField d k f).NamesIn (· ∉ hidden)) :
    FieldViews.External hidden f := by
  unfold localField at support
  unfold FieldViews.External
  cases shape : f.kind with
  | nonrecursive =>
    rw [shape] at support
    exact ConstructorSupport.outside ((Expr.namesIn_liftN ..).mp support)
  | recursive xs j is =>
    rw [shape] at support
    change (Expr.forallTel (Expr.liftTel d.ntypes k xs) (localCall d j (k + xs.length) is)).NamesIn _ at support
    constructor
    · clear shape
      induction xs generalizing k with
      | nil => exact fun _ m => nomatch m
      | cons x xs ih =>
        rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm k xs.length] at support
        exact List.forall_mem_cons.mpr
          ⟨ConstructorSupport.outside ((Expr.namesIn_liftN ..).mp support.1),ih support.2⟩
    · exact fun _ mem => ConstructorSupport.outside (argument_names support.forallTel _ mem)

theorem Row.external (row : Row t U .safe d a j is k Γ fs us)
    (valid : t.Valid) (book : NameSources (· ∉ hidden) t.visible t.equations .safe)
    (prior : ContextNamesIn (· ∉ hidden) (Γ.map LocalDecl.cdecl)) :
    (∀ f ∈ fs, FieldViews.External hidden f) ∧ ∀ x ∈ is, x.mentions hidden = false := by
  induction row with
  | result typed =>
    have args := ((Revision.Derives.forget (fun _ => valid.hidden) typed).namesIn book prior).1
    exact ⟨(fun _ m => nomatch m),fun _ m => ConstructorSupport.outside (argument_names args _ m)⟩
  | field _ typed _ _ ih =>
    have support := ((Revision.Derives.forget (fun _ => valid.hidden) typed).namesIn book prior).1
    obtain ⟨tail,returns⟩ := ih ⟨prior,support⟩
    exact ⟨List.forall_mem_cons.mpr ⟨field_names support,tail⟩,returns⟩

theorem Questions.external (q : Questions R d mark a)
    (safe : R.safety = .safe) (valid : R.theory.Valid) (prior : NameCoverage.Bound R.theory)
    (openNames : ∀ n ∈ hidden, R.theory.env.lookup n = none) :
    DisplayBlock.External hidden d := by
  have book := fresh valid prior openNames
  have typed := q.telescope
  rw [safe] at typed
  obtain ⟨scope,full⟩ := telescope_names valid book typed (by trivial)
  rw [List.append_nil] at full
  have outside : ∀ p ∈ d.ctors, (∀ f ∈ p.2.fields, FieldViews.External hidden f) ∧
      ∀ x ∈ p.2.ret, x.mentions hidden = false := by
    intro p mem
    obtain ⟨_,row⟩ := q.constructors p mem
    rw [safe] at row
    exact row.external valid book full
  refine ⟨fun _ m => ConstructorSupport.outside (scope _ (List.mem_append_left _ m)),?_,
    fun _ m => (outside _ m).1,fun _ m => (outside _ m).2⟩
  have more := (List.forall_mem_append.mp scope).2
  suffices ∀ (ts : List InductiveType) (k : Nat),
      (∀ x ∈ FamilyDomains.staged k ts, x.NamesIn (· ∉ hidden)) →
        ∀ ty ∈ ts, (ProductFormation.signature ty).mentions hidden = false from this d.types 0 more
  intro ts
  induction ts with
  | nil => exact fun _ _ _ mem => nomatch mem
  | cons ty ts ih =>
    intro k names
    rw [FamilyDomains.staged,List.forall_mem_cons] at names
    exact List.forall_mem_cons.mpr ⟨ConstructorSupport.outside ((Expr.namesIn_liftN ..).mp names.1),
      ih _ names.2⟩

theorem Heading.unused (s : Heading t d) : ∀ n ∈ d.typeNames, t.env.lookup n = none := by
  intro n mem
  obtain ⟨ty,present,rfl⟩ := List.mem_map.mp mem
  exact s.fresh (Block.typeInfo d false ty) (List.mem_map_of_mem present)

variable {Δ : List (Ty H Empty)} {h : FormationSpine.Header (Names N) (params U) Δ}
    {ms : List (InductiveFiles.Family (Names N) Δ)}

theorem Display.scope (display : Display R d mark h ms) (start : Width R.root 0)
    {p : Nat × Spec.Constructor} (member : p ∈ d.ctors) :
    d.FieldsScoped d.nparams p.2.fields ∧
      ∀ x ∈ p.2.ret, x.ClosedN (d.nparams + p.2.fields.length) := by
  obtain ⟨arity,bound⟩ := PublicHeader.size display.header
  have width := HeaderScope.width h start
  rw [Nat.zero_add,arity] at width
  obtain ⟨ty,atType,ctor⟩ := InductDecl.mem_ctors.mp member
  obtain ⟨i,atCtor⟩ := List.getElem?_of_mem ctor
  obtain ⟨_,_,slot,here⟩ := MemberRendering.at_constructor display.members atType atCtor
  have read := (MemberRendering.aligned display.members atType slot atCtor here).2.2
  exact (ScopedConstructors.fields_iff d width (bound.trans display.plain) _ _).mp
    (Option.isSome_iff_exists.mpr ⟨_,read⟩)

theorem Display.free (display : Display R d mark h ms) (start : Width R.root 0)
    (s : Heading R.theory d) (prior : NameCoverage.Bound R.theory)
    (safe : R.safety = .safe) (q : Questions R d mark a) : Free d := by
  have away := q.external safe s.valid prior s.unused
  refine ⟨?_,away.returns⟩
  intro p mem f atField
  have outside := away.field p mem f atField
  unfold FieldViews.External at outside
  unfold ConstructorEvidence.External
  cases kind : f.kind with
  | nonrecursive => rwa [kind] at outside
  | recursive xs j is =>
    rw [kind] at outside
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp atField
    exact ⟨(((display.scope start mem).1.get i hi).2 xs j is kind).1,outside⟩

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
