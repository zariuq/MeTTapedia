module

public import Mettapedia.Languages.OpenTheory.DerivedRulesEquality
public import Mettapedia.Languages.OpenTheory.SourceBinding

/-!
# Changing the variable of an abstraction

The nameless form of `λx. t` is made by closing: the free occurrences of `x`
in `t` become the position of the new binder. Opening puts a variable back.

* `DBTerm.instantiateAt_closeFreeAt`: opening with the variable that was
  closed returns the term.
* `DBTerm.closeFreeAt_applyDB`: a substitution may pass below a binder and
  change its variable, if the new variable is free in none of the other images.
  Every way of substituting in named terms, whatever names it chooses, rests on
  this equation; with no substitution at all it is α-conversion
  (`DBTerm.closeFreeAt_rename`).
* `SourceTerm.toDB_append`: one more outer binder is one more closing. So
  α-equivalent named terms agree below every list of binders, and abstraction
  and application respect α-equivalence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.OpenTheory

namespace DBTerm

/-- Opening with the variable that was closed returns the term. The indices of
the term must point to binders below the closed one. -/
theorem instantiateAt_closeFreeAt (sourceVar : SourceVar) :
    ∀ {depth : Nat} {term : DBTerm}, term.LooseBelow depth →
      instantiateAt (.free sourceVar) depth (closeFreeAt sourceVar depth term) = term
  | _, .const _ _, _ => by simp [closeFreeAt, instantiateAt]
  | _, .free other, _ => by
      by_cases same : sourceVar = other
      · subst same
        simp
      · simp [closeFreeAt_other _ _ _ same, instantiateAt]
  | _, .bound _, loose => by simp [closeFreeAt, instantiateAt, Nat.ne_of_lt loose]
  | _, .app _ _, loose => by
      simp only [closeFreeAt, instantiateAt]
      rw [instantiateAt_closeFreeAt sourceVar loose.1, instantiateAt_closeFreeAt sourceVar loose.2]
  | _, .abs _ body, loose => by
      simp only [closeFreeAt, instantiateAt]
      rw [instantiateAt_closeFreeAt sourceVar (term := body) loose]

/-- A substitution passes below a binder and changes its variable. `inner` is
applied to the body with its variable `old` still free: it must send `old` to
`new`, act on every other free variable as `outer` does, and none of those
images may contain `new`. -/
theorem closeFreeAt_applyDB {outer inner : TermSubst} (types : inner.types = outer.types)
    {old new : SourceVar} : ∀ {term : DBTerm},
      (FreeOccurrence old term → inner.applyDB (.free old) = .free new) →
      (∀ other, FreeOccurrence other term → other ≠ old →
        inner.applyDB (.free other) = outer.applyDB (.free other) ∧
          ¬ FreeOccurrence new (outer.applyDB (.free other))) →
      ∀ depth, closeFreeAt new depth (inner.applyDB term) =
        outer.applyDB (closeFreeAt old depth term)
  | .const _ _, _, _, _ => by simp [closeFreeAt, types]
  | .bound _, _, _, _ => by simp [closeFreeAt]
  | .free other, renamed, others, depth => by
      by_cases same : other = old
      · subst same
        rw [renamed .here, closeFreeAt_exact, closeFreeAt_exact, TermSubst.applyDB_bound]
      · obtain ⟨image, absent⟩ := others other .here same
        rw [closeFreeAt_other old other depth (Ne.symm same), image,
          closeFreeAt_of_not_freeOccurrence absent]
  | .app function argument, renamed, others, depth => by
      simp only [TermSubst.applyDB_app, closeFreeAt]
      rw [closeFreeAt_applyDB types (fun found => renamed (.appFunction found))
          (fun other found => others other (.appFunction found)) depth,
        closeFreeAt_applyDB types (fun found => renamed (.appArgument found))
          (fun other found => others other (.appArgument found)) depth]
  | .abs _ body, renamed, others, depth => by
      simp only [TermSubst.applyDB_abs, closeFreeAt, types]
      rw [closeFreeAt_applyDB (term := body) types (fun found => renamed (.absBody found))
          (fun other found => others other (.absBody found)) (depth + 1)]

/-- α-conversion: closing the new variable in the renamed body is closing the
old one in the body, if the new variable is not free there. -/
theorem closeFreeAt_rename {old new : SourceVar} {term : DBTerm}
    (fresh : FreeOccurrence new term → new = old) (depth : Nat) :
    closeFreeAt new depth
        ((TermSubst.mk .empty [(old, .ofVariable new)]).applyDB term) =
      closeFreeAt old depth term := by
  have image (other : SourceVar) (different : other ≠ old) :
      (TermSubst.mk .empty [(old, .ofVariable new)]).applyDB (.free other) = .free other := by
    simp [TermSubst.applyDB, TermSubst.lookup, TermSubst.keySame, TypeSubst.applyVar,
      Ne.symm different]
  have unchanged := closeFreeAt_applyDB (outer := .empty)
    (inner := .mk .empty [(old, .ofVariable new)]) rfl (old := old) (new := new) (term := term)
    (fun _ => by
      simp [TermSubst.applyDB, TermSubst.lookup, TermSubst.keySame, TypeSubst.applyVar,
        CheckedSourceTerm.canonical, CheckedSourceTerm.ofVariable, SourceTerm.toDB, boundIndex])
    (fun other found different => by
      have identity := TermSubst.typeInstance_identity (.free other)
      refine ⟨(image other different).trans identity.symm, fun occurs => ?_⟩
      rw [show TermSubst.empty.applyDB (.free other) = .free other from identity] at occurs
      cases occurs
      exact different (fresh found))
    depth
  exact unchanged.trans (TermSubst.typeInstance_identity _)

end DBTerm

namespace SourceTerm

/-- One more outer binder is one more closing. -/
theorem toDB_append (source : SourceTerm) (binders : List SourceVar) (outermost : SourceVar) :
    source.toDB (binders ++ [outermost]) =
      DBTerm.closeFreeAt outermost binders.length (source.toDB binders) := by
  cases source with
  | const => simp [SourceTerm.toDB, DBTerm.closeFreeAt]
  | var name ty =>
      simp only [SourceTerm.toDB, boundIndex_append_last]
      cases boundIndex (⟨name, ty⟩ : SourceVar) binders with
      | some _ => simp [DBTerm.closeFreeAt]
      | none =>
          by_cases same : outermost = (⟨name, ty⟩ : SourceVar)
          · subst same
            simp
          · simp [DBTerm.closeFreeAt, same, Ne.symm same]
  | app function argument =>
      simp [SourceTerm.toDB, DBTerm.closeFreeAt, toDB_append function binders outermost,
        toDB_append argument binders outermost]
  | abs name ty body =>
      simp only [SourceTerm.toDB, DBTerm.closeFreeAt, DBTerm.abs.injEq, true_and]
      exact toDB_append body (⟨name, ty⟩ :: binders) outermost
termination_by sizeOf source

theorem toDB_abs (name : Name) (ty : Ty) (body : SourceTerm) :
    (SourceTerm.abs name ty body).toDB [] =
      .abs ty (DBTerm.closeFreeAt ⟨name, ty⟩ 0 (body.toDB [])) := by
  rw [SourceTerm.toDB]
  exact congrArg _ (toDB_append body [] ⟨name, ty⟩)

/-- α-equivalent terms have the same nameless form below every list of binders. -/
theorem AlphaEq.toDB_eq {left right : SourceTerm} (same : left.AlphaEq right)
    (binders : List SourceVar) : left.toDB binders = right.toDB binders := by
  induction binders using List.reverseRecOn with
  | nil => exact (alphaEq_iff_toDB_eq left right).mp same
  | append_singleton binders outermost ih => rw [toDB_append, toDB_append, ih]

theorem AlphaEq.app {function function' argument argument' : SourceTerm}
    (functions : function.AlphaEq function') (arguments : argument.AlphaEq argument') :
    (SourceTerm.app function argument).AlphaEq (.app function' argument') := by
  rw [alphaEq_iff_toDB_eq]
  simp only [SourceTerm.toDB, functions.toDB_eq, arguments.toDB_eq]

theorem AlphaEq.abs {body body' : SourceTerm} (same : body.AlphaEq body') (name : Name) (ty : Ty) :
    (SourceTerm.abs name ty body).AlphaEq (.abs name ty body') := by
  rw [alphaEq_iff_toDB_eq]
  simp only [SourceTerm.toDB, same.toDB_eq]

/-- The variable of an abstraction may be renamed to one that is not free in
its body. -/
theorem alphaEq_abs_of_rename {old new : Name} {ty : Ty} {body body' : SourceTerm}
    (fresh : DBTerm.FreeOccurrence ⟨new, ty⟩ (body.toDB []) → new = old)
    (renamed : body'.toDB [] =
      (TermSubst.mk .empty [(⟨old, ty⟩, .ofVariable ⟨new, ty⟩)]).applyDB (body.toDB [])) :
    (SourceTerm.abs new ty body').AlphaEq (.abs old ty body) := by
  rw [alphaEq_iff_toDB_eq, toDB_abs, toDB_abs, renamed]
  exact congrArg _ (DBTerm.closeFreeAt_rename (fun found => by rw [fresh found]) 0)

end SourceTerm

namespace BinderRenamingControls

def x : SourceVar := ⟨.global "x", Ty.bool⟩
def y : SourceVar := ⟨.global "y", Ty.bool⟩
def z : SourceVar := ⟨.global "z", Ty.bool⟩

/-- `λx. x y` and `λz. z y` are the same term. -/
theorem fresh_variable :
    (SourceTerm.abs z.name z.ty (.app (.var z.name z.ty) (.var y.name y.ty))).AlphaEq
      (.abs x.name x.ty (.app (.var x.name x.ty) (.var y.name y.ty))) := by
  refine SourceTerm.alphaEq_abs_of_rename (fun found => ?_) ?_
  · have occurs := (DBTerm.hasFree_eq_true_iff _ _).mpr found
    simp [SourceTerm.toDB, boundIndex, DBTerm.hasFree, x, y, z, Name.global] at occurs
  · simp [SourceTerm.toDB, boundIndex, TermSubst.applyDB, TermSubst.lookup, TermSubst.keySame,
      TypeSubst.applyVar, x, y, z, Name.global, CheckedSourceTerm.canonical,
      CheckedSourceTerm.ofVariable]

/-- `λx. x y` and `λy. y y` are different: renaming to a variable that is free
in the body captures it. -/
theorem captured_variable :
    ¬ (SourceTerm.abs y.name y.ty (.app (.var y.name y.ty) (.var y.name y.ty))).AlphaEq
      (.abs x.name x.ty (.app (.var x.name x.ty) (.var y.name y.ty))) := by
  rw [SourceTerm.alphaEq_iff_toDB_eq]
  simp [SourceTerm.toDB, boundIndex, x, y, Name.global]

/-- An index that already points to the closed binder is not returned by
opening. -/
theorem dangling_index :
    DBTerm.instantiateAt (.free x) 0 (DBTerm.closeFreeAt x 0 (.bound 0)) ≠ .bound 0 := by
  simp [DBTerm.closeFreeAt]

end BinderRenamingControls

end Mettapedia.Languages.OpenTheory
