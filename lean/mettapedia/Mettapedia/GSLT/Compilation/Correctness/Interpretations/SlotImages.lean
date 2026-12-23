module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.DisplayRenaming
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PermissionImages

/-!
# Images of positions under a map of languages

Apply the written operation to its formal slots and unpack its image.
A distinguished slot must appear at the designated place and at the
transported type. The other fields may be arbitrary expressions that
do not inspect this slot. One check in the declaring telescope suffices
for every substitution and every enclosing stack of binders.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open DependentSignatures.ConstructorImage (applyAll)
open Motion (Endpoint)
open ModuleSource.MovementTelescopes (Site)

variable {m n : Nat} {A B : Program} {a : ActionOf A B} {ds ts : DependentJudgments.Signature}

private theorem substitute_all (σ : Assignment m n) {k : Nat}
    (xs : Assignment k m) (t : Term m) :
    subst σ (applyAll xs t) = applyAll (fun j => subst σ (xs j)) (subst σ t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [applyAll,subst,ih,applyAll]

theorem substitute_constructor (i : ConstructorNames.Interpretation) (σ : Assignment m n)
    (xs : Assignment i.before.arity m) :
    subst σ (ConstructorNames.apply i xs) =
      ConstructorNames.apply i (fun j => subst σ (xs j)) := by
  unfold ConstructorNames.apply DependentSignatures.ConstructorImage.invoke
  rw [substitute_all]
  rfl

theorem weaken_arguments (f : OpenAction ds ts) :
    f.arguments (fun i : Fin n => .var (wk i)) = (fun i => .var (wk i)) := by
  funext i
  rfl

theorem under_image (f : OpenAction ds ts) (k : Nat) {Γ : Context n} {hs : List (Call ds n)}
    {x y : Endpoint n} {q : Motion.Sequent ds} (inside : under k Γ hs x y = some q) :
    under k (expandCtx f.symbols Γ) (hs.map f.call) (f.endpoint x) (f.endpoint y) =
      some (f.sequent q) := by
  induction k generalizing n with
  | zero => cases inside; rfl
  | succ k ih =>
    obtain ⟨A,B,C,u,v,rfl,rfl,part⟩ := under_succ.mp inside
    apply under_succ.mpr
    refine ⟨expand f.symbols A,expand f.symbols B,expand f.symbols C,
      expand f.symbols u,expand f.symbols v,rfl,rfl,?_⟩
    have result := ih part
    simpa only [OpenAction.endpoint,ConstantExpansion.expandCtx,List.map_map,Function.comp_def,
      OpenAction.atSub,weaken_arguments] using result

structure Column where
  head : ConstructorNames.Interpretation
  slot : Fin head.before.arity
  width : Nat

namespace Column

variable {i j : Column}

abbrev sort (v : Column) := v.head.before.arguments.lookup v.slot

def template (a : ActionOf A B) (i : Column) :=
  expand a.val.symbols (ConstructorNames.apply i.head ids)

def fitsAt (a : ActionOf A B) (i j : Column) (v : Term i.head.before.arity) : Bool :=
  (unpack j.head v).any fun σ =>
    decide (i.width = j.width ∧ σ j.slot = .var i.slot ∧
      subst σ j.sort = expand a.val.symbols i.sort ∧
      ∀ p, p ≠ j.slot → i.slot ∉ (σ p).support)

structure Placement (a : ActionOf A B) (i j : Column) (v : Term i.head.before.arity) where
  fields : Assignment j.head.before.arity i.head.before.arity
  body : ConstructorNames.apply j.head fields = v
  width : i.width = j.width
  slot : fields j.slot = .var i.slot
  type : subst fields j.sort = expand a.val.symbols i.sort
  other : ∀ p, p ≠ j.slot → i.slot ∉ (fields p).freeVariables

theorem fitsAt_iff {v : Term i.head.before.arity} : fitsAt a i j v ↔ Nonempty (Placement a i j v) := by
  constructor
  · intro ok
    obtain ⟨fields,h,tests⟩ := (Option.any_eq_true ..).mp ok
    obtain ⟨width,slot,type,other⟩ := of_decide_eq_true tests
    exact ⟨⟨fields,unpack_head _ _ _ h,width,slot,type,by simpa using other⟩⟩
  · rintro ⟨f⟩
    exact (Option.any_eq_true ..).mpr ⟨f.fields,by
      exact (congrArg (unpack j.head) f.body.symm).trans (unpack_apply _ _), decide_eq_true ⟨f.width,f.slot,f.type,by simpa using f.other⟩⟩

abbrev fits (a : ActionOf A B) (i j : Column) := fitsAt a i j (template a i)
abbrev Image (a : ActionOf A B) (i j : Column) := Placement a i j (template a i)

theorem fits_iff : fits a i j ↔ Nonempty (Image a i j) := fitsAt_iff

theorem template_subst (a : ActionOf A B) (i : Column) {t : Term n}
    {σ : Assignment i.head.before.arity n} (seen : unpack i.head t = some σ) :
    subst (a.val.arguments σ) (template a i) = expand a.val.symbols t := by
  unfold template OpenAction.arguments
  rw [← ConstantExpansion.expand_subst,substitute_constructor,← unpack_head _ _ _ seen]
  rfl

namespace Placement

variable {v : Term i.head.before.arity} (f : Placement a i j v)

def useAt (σ : Assignment i.head.before.arity n) : Assignment j.head.before.arity n :=
  fun l => subst (a.val.arguments σ) (f.fields l)

theorem at_substitution (σ : Assignment i.head.before.arity n) :
    unpack j.head (subst (a.val.arguments σ) v) = some (f.useAt σ) := by
  have same := congrArg (subst (a.val.arguments σ)) f.body
  rw [substitute_constructor] at same
  rw [← same,unpack_apply]
  rfl

theorem read (image : Image a i j) {t : Term n} {σ : Assignment i.head.before.arity n}
    (seen : unpack i.head t = some σ) :
    unpack j.head (expand a.val.symbols t) = some (image.useAt σ) := by
  rw [← template_subst a i seen]
  exact image.at_substitution σ

theorem apart {σ τ : Assignment i.head.before.arity n}
    (same : (forward σ).eraseIdx i.slot.rev.val = (forward τ).eraseIdx i.slot.rev.val) :
    (forward (f.useAt σ)).eraseIdx j.slot.rev.val = (forward (f.useAt τ)).eraseIdx j.slot.rev.val := by
  apply erase_agrees
  intro k ne
  exact (subst_eq_iff_agree_freeVariables _ _ _).mpr fun l mem =>
    congrArg (expand a.val.symbols) (agree_off same l (by
      rintro rfl
      exact f.other _ ne mem))

theorem endpoint (σ : Assignment i.head.before.arity n) :
    (⟨subst (f.useAt σ) j.sort, f.useAt σ j.slot⟩ : Endpoint n) =
      a.val.endpoint ⟨subst σ i.sort,σ i.slot⟩ := by
  simp only [useAt,f.slot,subst,OpenAction.endpoint,ConstantExpansion.expand_subst]
  rw [← f.type,subst_comp]
  rfl

theorem lift {Γ : Context n} {hs : List (Call A.root.judgments n)}
    {σ τ : Assignment i.head.before.arity n} {q : Motion.Query A.root}
    (part : under i.width Γ hs ⟨subst σ i.sort,σ i.slot⟩ ⟨subst τ i.sort,τ i.slot⟩ = some q) :
    under j.width (expandCtx a.val.symbols Γ) (hs.map a.val.call)
      ⟨subst (f.useAt σ) j.sort,f.useAt σ j.slot⟩
      ⟨subst (f.useAt τ) j.sort,f.useAt τ j.slot⟩ = some (a.val.sequent q) := by
  rw [f.endpoint,f.endpoint,← f.width]
  exact under_image a.val i.width part

end Placement
end Column

#print axioms under_image
#print axioms Column.Placement.lift

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
