module

public import Mettapedia.Languages.Lean.Spec.FieldAlignment
public import Mettapedia.Languages.Lean.Spec.Versions.ConstructorTelescopes
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionCheck

/-!
# Formation of a declared and a displayed telescope

An ordinary constructor has its own spelling for the parameters
and the domains of the fields. Its displayed version uses the family
parameters and canonical recursive applications. Compare both against
the common types in the formation judgment. This yields comparisons
of corresponding fields even when their spellings differ.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FieldDeclarations

open _root_.Lean (DefinitionSafety)
open Lean4Lean (VLevel)
open Expr FieldGuard Block
open Revision.ConstructorTelescopes (canonical domains displayed)
open FieldAlignment (Aligned)

variable {marked : Bool} {E F : Env} {eqs more : Equation → Prop} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {U i : Nat} {s t a b x y : Expr}
    {levels : List VLevel} {pg : ProjGuardPolicy} {ext : Bool}
    {d : InductDecl} {f : Field} {fs : List Field} {ty : InductiveType}
    {c : Constructor} {Δ xs ys : List Expr}

/-- A derivation already checked with a stronger projection test
can be used with the semantic guard. All data needed by earlier
dependent fields are kept. -/
theorem semantic (h : TypedDefEq ext pg E eqs U safety Γ x y t) :
    TypedDefEq true .semEqZero E eqs U safety Γ x y t := by
  have keep : ∀ l, projStructNeverProp pg l → projStructNeverProp .semEqZero l := by
    intro l nonzero
    cases pg with
    | semEqZero => exact nonzero
    | strictNeverZero => exact fun zero => nonzero [] (VLevel.equiv_def.mp zero [])
  induction h with
  | bvar h => exact .bvar h
  | bvarZeta _ h => exact .bvarZeta rfl h
  | symm _ ih => exact .symm ih
  | trans _ _ left right => exact .trans left right
  | sortDF hu hv same => exact .sortDF hu hv same
  | constDF present safe wf us vs length same => exact .constDF present safe wf us vs length same
  | appDF _ _ fn arg => exact .appDF fn arg
  | lamDF _ _ domain body => exact .lamDF domain body
  | forallEDF _ _ domain body => exact .forallEDF domain body
  | defeqDF _ _ type term => exact .defeqDF type term
  | beta _ _ fn arg => exact .beta fn arg
  | eta _ fn => exact .eta fn
  | proofIrrel _ _ _ prop left right => exact .proofIrrel prop left right
  | delta found safe defn dom body within length => exact .delta found safe defn dom body within length
  | extra law safe left right dom within length => exact .extra law safe left right dom within length
  | letDF _ _ _ _ type value body => exact .letDF rfl type value body
  | zeta _ _ _ value body => exact .zeta rfl value body
  | natLitDF _ nat _ build => exact .natLitDF rfl nat build
  | strLitDF _ string _ build => exact .strLitDF rfl string build
  | projDF _ inductiveType ctor arity _ count field params indices levels
      ctorLevels scope ctorScope _ _ typesCount domCount bodyCount initial steps next _ last _
      allowed hidden sort object dependencies fieldSort =>
    exact .projDF rfl inductiveType ctor arity hidden count field params indices levels
      ctorLevels scope ctorScope sort object typesCount domCount bodyCount initial steps next
      (fun k atField prop => dependencies k atField (fun no => prop (keep _ no)))
      last fieldSort (allowed.imp (keep _) id)
  | projBeta _ inductiveType ctor length levels field count value
      typesCount domCount bodyCount initial steps next _ _ _ arguments proj term =>
    exact .projBeta rfl inductiveType ctor length levels field count value
      typesCount domCount bodyCount initial steps next arguments proj term
  | structEta _ inductiveType ctor length levels count _ _ subject build =>
    exact .structEta rfl inductiveType ctor length levels count subject build

def uniform (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety) : Judgment :=
  fun _ Γ => Instances E eqs safety (Γ.map .cdecl)

/-- Level instantiation precedes weakening the permission test.
This order matters for a universe that can become zero. -/
theorem specialize (stable : ext = true → pg = .strictNeverZero)
    (names : E.LE F) (laws : ∀ e, eqs e → more e)
    (h : typedJ ext pg E eqs safety U Δ x y t) :
    uniform F more safety U Δ x y t := by
  intro V us wf
  exact semantic (TypedDefEq.instL wf
    (fun enabled => by rw [stable enabled]; exact projGuardStable_strict us)
    (TypedDefEq.envMono names.lookup laws h))

theorem domain (ok : FieldWF (uniform E eqs safety) d Δ f marked) :
    Instances E eqs safety (Δ.map .cdecl) f.type
      (canonical d (Δ.length - d.nparams) f) (.sort f.level) := by
  obtain ⟨_,given,_,shape⟩ := ok
  cases h : f.kind with
  | nonrecursive =>
    rw [canonical,h]
    exact fun V us wf => .trans (given V us wf) (.symm (given V us wf))
  | recursive args j is =>
    rw [h] at shape
    rw [canonical,h]
    exact shape.2.2.2.2.2

theorem fields (closed : EnvClosed E eqs) (ok : FieldsWF (uniform E eqs safety) d Δ fs marked)
    (past : d.nparams ≤ Δ.length) (result : Expr) :
    Aligned E eqs safety (Δ.map .cdecl)
      (forallTel (fs.map Field.dom) result)
      (forallTel (domains d (Δ.length - d.nparams) fs) result) (fs.map Field.level) := by
  induction fs generalizing Δ with
  | nil => exact .stop
  | cons f fs ih =>
    rw [FieldsWF] at ok
    have next := ih ok.2 (by simp; omega)
    rw [List.length_cons,show Δ.length + 1 - d.nparams = Δ.length - d.nparams + 1 by omega] at next
    have left : Instances E eqs safety (Δ.map .cdecl) f.dom f.type (.sort f.level) :=
      fun U ls good => .symm (ok.1.2.1 U ls good)
    exact .next (fun U ls good => .trans (left U ls good) (domain ok.1 U ls good))
      (next.change closed left)


theorem binders (closed : EnvClosed E eqs)
    (ok : (uniform E eqs safety).TelDefEq U Δ xs ys)
    (tail : Aligned E eqs safety ((ys.reverse ++ Δ).map .cdecl) a b levels) :
    ∃ us, us.length = ys.length ∧ Aligned E eqs safety (Δ.map .cdecl)
      (forallTel xs a) (forallTel ys b) (us ++ levels) := by
  induction xs generalizing Δ ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],rfl,tail⟩
    | cons => exact False.elim ok
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim ok
    | cons y ys =>
      rw [Judgment.TelDefEq] at ok
      obtain ⟨⟨u,conversion⟩,rest⟩ := ok
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at tail
      obtain ⟨us,size,aligned⟩ := ih rest tail
      exact ⟨u::us,congrArg Nat.succ size,.next conversion (aligned.change closed conversion)⟩

def display (d : InductDecl) (i : Nat) (c : Constructor) :=
  forallTel d.params (displayed d i c)

/-- The constructor need only pass its ordinary formation tests.
The field levels are the levels on its own declaration. -/
theorem constructor (closed : EnvClosed E eqs)
    (ok : CtorWF (uniform E eqs safety) d i c marked)
    (publicRow : d.containerOf i = none) :
    ∃ us, us.length = d.nparams ∧ Aligned E eqs safety [] (d.ctorType i c)
      (display d i c) (us ++ c.fields.map Field.level) := by
  have params := ok.2.2.2
  rw [publicRow] at params
  have tail := fields closed ok.1 (by simp [InductDecl.nparams]) (d.typeApp i c.fields.length c.ret)
  rw [List.length_reverse,show d.params.length - d.nparams = 0 from Nat.sub_self _] at tail
  rw [Revision.ConstructorTelescopes.declared publicRow]
  exact binders closed params.1 (by rw [List.append_nil]; exact tail)

theorem admitted (closed : EnvClosed F more)
    (stable : ext = true → pg = .strictNeverZero)
    (names : E.LE F) (laws : ∀ e, eqs e → more e)
    (ok : CtorWF (typedJ ext pg E eqs safety) d i c marked) (publicRow : i < d.norig) :
    ∃ us, us.length = d.nparams ∧ Aligned F more safety [] (d.ctorType i c)
      (display d i c) (us ++ c.fields.map Field.level) :=
  constructor closed (ok.mono (fun _ _ _ _ _ h => specialize stable names laws h))
    (d.containerOf_of_lt_norig publicRow)


open Revision (Theory HeaderStage addFamily)
open Revision.Layout (Verified Request Permissions)
variable {r : Request} {policy : AxiomPolicy} {index : Permissions}
    {old : Theory} {fuel : Nat} {eqL : List Equation} {prior : List Request}

theorem installed {v : Revision} (ok : Verified v pg policy E eqs r index) :
    ((typeInfos r.d r.isUnsafe).foldl Env.extend E).LE (r.after E) where
  lookup := by
    intro n ci hit
    rcases Env.lookup_foldl_extend hit with ⟨mem,rfl⟩ | before
    · exact ok.present ((HeaderStage.subset ok.matchesProfile).subset mem)
    · exact ok.grows.lookup before
  quotInit := by
    rw [Env.quotInit_foldl_extend]
    exact ok.grows.quotInit

theorem earlier (ok : Verified .v436 .strictNeverZero policy E eqs r index)
    (names : (r.after E).LE F) (laws : ∀ e, eqs e → more e)
    (closed : EnvClosed F more) (item : (i,c) ∈ r.d.ctors) (publicRow : i < r.d.norig) :
    ∃ us, us.length = r.d.nparams ∧ Aligned F more r.safety [] (r.d.ctorType i c)
      (display r.d i c) (us ++ c.fields.map Field.level) := by
  have formed : WF _ _ _ r.d r.isUnsafe := ok.formed
  exact admitted closed (fun _ => rfl) ((installed ok).trans names) laws
    (formed.2.2.2.2 _ item) publicRow

/-- The declarations referred to by a field are checked before
the block's computations enter scope. Subsequent publication can
extend the signature, but every earlier reference must be kept. -/
theorem current (valid : old.Valid) (laws : ∀ e ∈ eqL, old.equations e)
    (checked : Revision.Core.checkBlock policy old eqL fuel r prior = true)
    (names : (addFamily old r).visible.LE F)
    (active : ∀ e, (addFamily old r).equations e → more e)
    (closed : EnvClosed F more) (item : (i,c) ∈ r.d.ctors) (publicRow : i < r.d.norig) :
    ∃ us, us.length = r.d.nparams ∧ Aligned F more r.safety [] (r.d.ctorType i c)
      (display r.d i c) (us ++ c.fields.map Field.level) := by
  have ok := (Bool.and_eq_true_iff.mp checked).1
  have family := Revision.Core.family_sound laws ok
  have entry := family.verified valid
  have ready := (Bool.and_eq_true_iff.mp ok).1
  have staged := (Bool.and_eq_true_iff.mp ready).2
  rw [Revision.Core.insert_eq] at staged
  have build := Revision.Core.stages_sound laws staged
  have present : (old.append (typeInfos r.d r.isUnsafe)).visible.LE (addFamily old r).visible := by
    change (old.revision.visible _).LE (old.revision.visible _)
    rw [valid.revision]
    exact (installed entry).hideProofs
  have growth := (family.grows valid).trans (Theory.grows_contribute _ (Revision.incoming old r))
  exact admitted (ext := false) closed (fun never => nomatch never) (present.trans names)
    (fun e h => active e (growth.laws h)) (build.constructors _ item) publicRow

end Mettapedia.Languages.Lean.Spec.FieldDeclarations
