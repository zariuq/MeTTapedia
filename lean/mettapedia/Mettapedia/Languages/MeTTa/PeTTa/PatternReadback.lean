module

public import Mettapedia.Languages.MeTTa.PeTTa.OperandSupport
public import Mettapedia.Languages.MeTTa.PeTTa.MatchValueExtension

/-!
# Reading a matched PeTTa pattern through a binding tree

Opening the captured environment instantiates the whole pattern at once.
Only list views present in the original pattern are interpreted. A variable
whose value happens to look like a list pattern stays opaque. Quotation
requests the structural view, including for a literal cons constructor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.BoundOperands

open OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK
open SpaceSemantics (ValueMatch ValueMatches matchBinding matchValue)

namespace Pattern

def pack (patterns items : List Atom) : Option Atom :=
  match patterns with
  | [.symbol "cons", _, _] =>
    match items with
    | [_,head,.expression tail] => some (.expression (head :: tail))
    | _ => none
  | _ => some (.expression items)

mutual
  def restore : Atom → Atom → Option Atom
    | .expression ps, .expression vs => do pack ps (← restoreAll ps vs)
    | .expression _, _ => none
    | _, v => some v

  def restoreAll : List Atom → List Atom → Option (List Atom)
    | [], [] => some []
    | p :: ps, v :: vs => do return (← restore p v) :: (← restoreAll ps vs)
    | _, _ => none
end

def read (b : Subst) (pat : Atom) : Option Atom :=
  (specialize b pat).bind (restore pat)

def binding (b : Subst) : Atom → Option Atom
  | .expression [.symbol "quote",raw] => specialize b raw
  | pat => read b pat

variable {b e f : Subst} {p v : Atom}

/-- A later match may add names. The structural part of the old
pattern still sees the values bound when it was matched. -/
theorem structural (m : MatchAtomRel b p v e) (keep : f.lookupExtends e) :
    applySubst f p = v := by
  induction m with
  | @var_fresh _ n x _ =>
    have h := keep n x (by simp [Subst.lookup])
    simp [applySubst,h]
  | var_bound known => simp [applySubst,keep _ _ known]
  | symbol | grounded | expr_nil => rfl
  | expr_cons _ rest ih tail =>
    have left := ih (Subst.lookupExtends_trans (matchAtom_lookupExtends (matchAtom_complete rest)) keep)
    have right := Atom.expression.inj (tail keep)
    simp only [applySubst,applySubst.applySubstList,left,right]

mutual
  theorem restores {b e f : Subst} {p v : Atom} (m : ValueMatch b p v e) (keep : f.lookupExtends e) :
      restore p (applySubst f p) = some v := by
    cases m with
    | cons left right =>
      have first := restores left (Subst.lookupExtends_trans right.lookupExtends keep)
      have rest := restores right keep
      simp only [applySubst, applySubst.applySubstList, restore, restoreAll,
        first, rest, bind, Option.bind, pure, Pure.pure, pack]
    | expression plain fields =>
      rw [applySubst, restore, restoresAll fields keep]
      simp only [bind,Option.bind]
      unfold pack
      split
      · exact (plain _ _ rfl).elim
      · rfl
    | atomic non m =>
      rw [structural m keep]
      cases p with
      | expression => exact (non _ rfl).elim
      | _ => rfl
  termination_by sizeOf p

  theorem restoresAll {b e f : Subst} {ps vs : List Atom} (m : ValueMatches b ps vs e) (keep : f.lookupExtends e) :
      restoreAll ps (applySubst.applySubstList f ps) = some vs := by
    cases m with
    | nil => rfl
    | cons left right =>
      rw [applySubst.applySubstList, restoreAll,
        restores left (Subst.lookupExtends_trans right.lookupExtends keep), restoresAll right keep]
      rfl
  termination_by sizeOf ps
end

theorem matched (m : matchValue b p v = some e) (keep : f.lookupExtends e) : read f p = some v := by
  rw [read, specialize_eq]
  exact restores (SpaceSemantics.matchValue_sound m) keep

theorem bound (m : matchBinding b p v = some e) (keep : f.lookupExtends e) :
    binding f p = some v := by
  unfold binding
  split
  · rw [SpaceSemantics.matchBinding_quote] at m
    rw [specialize_eq,structural (matchAtom_sound m) keep]
  · rename_i ordinary
    rw [SpaceSemantics.matchBinding_ordinary _ _ _ ordinary] at m
    exact matched m keep

theorem shape {result : Atom}
    (m : matchBinding b p v = some e) (keep : f.lookupExtends e)
    (visible : restore p (applySubst f p) = some result)
    (plain : ∀ lit, p ≠ .expression [.symbol "quote",lit]) : v = result := by
  have observed := bound m keep
  have eq : binding f p = read f p := by
    unfold binding
    split
    · exact (plain _ rfl).elim
    · rfl
  rw [eq, read, specialize_eq] at observed
  exact Option.some.inj (observed.symm.trans visible)

theorem unique {b' e' : Subst} {w : Atom} (first : matchBinding b p v = some e)
    (second : matchBinding b' p w = some e') (left : f.lookupExtends e)
    (right : f.lookupExtends e') : v = w :=
  Option.some.inj ((bound first left).symm.trans (bound second right))

end Pattern

end Mettapedia.Languages.MeTTa.PeTTa.BoundOperands
