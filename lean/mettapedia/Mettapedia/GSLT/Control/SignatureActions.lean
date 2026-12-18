module

public import Mettapedia.GSLT.Control.OperationImages

/-!
# An interpretation determined on finite signatures

A finite signature is a list of operator codes with arities. Lists may
repeat declarations, and two lists need not order their declarations
alike. An interpretation supplies an action at each such signature and
the actions agree under inclusion. Its value at a term is computed from
the finite signature of that term.

A substitution may have infinitely many entries. Only those at the
loose indices of the term can matter. The substituted term, the term
and these entries are all read together in one finite signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment substitute substitute_congr_of_isWellScopedAt)
open OperatorTemplates (Action term args substitution)

namespace Alphabet

mutual
/-- Include operations on syntax here: the action is on raw patterns. -/
def ofPattern : Pattern → Alphabet
  | .fvar _ | .bvar _ => []
  | .apply op xs => (op,xs.length) :: ofPatterns xs
  | .lambda _ t | .multiLambda _ _ t => ofPattern t
  | .subst t u => ofPattern t ++ ofPattern u
  | .collection _ xs _ => ofPatterns xs
termination_by structural p => p

def ofPatterns : List Pattern → Alphabet
  | [] => []
  | x :: xs => ofPattern x ++ ofPatterns xs
termination_by structural xs => xs
end

theorem included {p : Pattern} {xs : List Pattern} (inList : p ∈ xs) :
    ofPattern p ⊆ ofPatterns xs := by
  induction xs with
  | nil => cases inList
  | cons x xs ih =>
    rw [ofPatterns]
    rcases List.mem_cons.mp inList with rfl | m
    · exact (List.subset_append_left _ _)
    · exact List.Subset.trans (ih m) (List.subset_append_right _ _)

theorem within {sig : Alphabet} {p : Pattern} (h : ofPattern p ⊆ sig) : admits sig p := by
  induction p using Pattern.inductionOn with
  | hfvar | hbvar => rfl
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih h
  | hsubst _ _ left right =>
    rw [ofPattern] at h
    exact Bool.and_eq_true_iff.mpr ⟨left (List.Subset.trans (List.subset_append_left _ _) h),
      right (List.Subset.trans (List.subset_append_right _ _) h)⟩
  | happly c xs ih =>
    rw [ofPattern] at h
    rw [admits,Bool.and_eq_true,List.contains_iff_mem,fields_iff]
    exact ⟨h List.mem_cons_self,fun p m => ih p m (fun _ k => h (List.mem_cons_of_mem _ (included m k)))⟩
  | hcollection _ xs _ ih =>
    rw [ofPattern] at h
    exact (fields_iff ..).mpr fun p m => ih p m (List.Subset.trans (included m) h)

end Alphabet

structure SignatureActions where
  table : Alphabet → Action
  agrees : ∀ {i j : Alphabet}, i ⊆ j →
    Alphabet.equal i (term (table i)) (term (table j))

namespace SignatureActions

variable (L : SignatureActions)

def read (p : Pattern) := term (L.table (Alphabet.ofPattern p)) p

theorem here {p : Pattern} {sig : Alphabet} (fits : Alphabet.admits sig p) :
    L.read p = term (L.table sig) p := by
  let both := Alphabet.ofPattern p ++ sig
  have law {i : Alphabet} (m : i ⊆ both) (h : Alphabet.admits i p) :
      term (L.table i) p = term (L.table both) p :=
    (Alphabet.equal_iff (SyntaxAction.templates _) (SyntaxAction.templates _)).mp (L.agrees m) _ h
  exact (law (List.subset_append_left _ _) (Alphabet.within (List.Subset.refl _))).trans
    (law (List.subset_append_right _ _) fits).symm

theorem together {xs : List Pattern} {x : Pattern} (m : x ∈ xs) :
    L.read x = term (L.table (Alphabet.ofPatterns xs)) x :=
  L.here (Alphabet.within (Alphabet.included m))

theorem scopedAt {n : Nat} {x : Pattern} (ok : x.isWellScopedAt n) :
    (L.read x).isWellScopedAt n :=
  (SyntaxAction.templates _).scopedAt ok

theorem natural (σ : Assignment) (x : Pattern) :
    L.read (substitute σ x) = substitute (L.read ∘ σ) (L.read x) := by
  let n := x.looseBVarRange
  let xs := substitute σ x :: x :: (List.range n).map σ
  have joint {t} (m : t ∈ xs) := L.together m
  have fit : x.isWellScopedAt n := (Pattern.isWellScopedAt_iff_looseBVarRange_le ..).mpr le_rfl
  rw [joint List.mem_cons_self,substitution]
  have first := joint (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [← first]
  apply substitute_congr_of_isWellScopedAt _ (L.scopedAt fit)
  intro i hi
  exact (joint (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)))).symm

theorem action : SyntaxAction L.read where
  substituteAt := L.natural
  variableAt _ := rfl
  indexAt _ := rfl
  lambdaAt _ _ := rfl
  groupAt _ _ _ := rfl
  explicitAt x y := by
    have left := L.together (xs := [x,y]) List.mem_cons_self
    have right := L.together (xs := [x,y]) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [left,right]
    simp only [read,term,Alphabet.ofPattern,Alphabet.ofPatterns,List.append_nil]
  collectionAt k xs rest := by
    change term (L.table (Alphabet.ofPatterns xs)) (.collection k xs rest) = _
    rw [term,args]
    exact congrArg (fun ys => Pattern.collection k ys rest)
      (List.map_congr_left fun _ m => (L.together m).symm)

/-- The receiving signature contains precisely the operators used by
the images of the generic applications in this batch. -/
def output (sig : Alphabet) :=
  Alphabet.ofPatterns (sig.map fun l => term (L.table sig) (genericApplication l.1 l.2))

theorem lands (sig : Alphabet) : Alphabet.accepts sig (L.output sig) (term (L.table sig)) := by
  refine List.all_eq_true.mpr fun row present => Alphabet.within (Alphabet.included ?_)
  exact List.mem_map.mpr ⟨row,present,rfl⟩

variable (K : SignatureActions)

def composite (sig : Alphabet) :=
  OperatorTemplates.compose (L.table sig) (K.table (L.output sig))

theorem composite_at {sig : Alphabet} {p : Pattern} (yes : Alphabet.admits sig p) :
    term (L.composite K sig) p = K.read (L.read p) := by
  have within := (Alphabet.accepts_iff (SyntaxAction.templates _)).mp (L.lands sig) p yes
  rw [composite,OperatorTemplates.applied,L.here yes,K.here within]

def comp : SignatureActions where
  table := L.composite K
  agrees sub := by
    refine (Alphabet.equal_iff (SyntaxAction.templates _) (SyntaxAction.templates _)).mpr ?_
    intro x h
    have cover {small big : Alphabet} (incl : small ⊆ big) (seen : Alphabet.admits small x) :
        Alphabet.admits big x := by
      have valid : Alphabet.accepts small big id :=
        List.all_eq_true.mpr fun _ m => Alphabet.formal _ (incl m)
      exact (Alphabet.accepts_iff SyntaxAction.identity).mp valid _ seen
    rw [L.composite_at K h,L.composite_at K (cover sub h)]

theorem read_comp : (L.comp K).read = K.read ∘ L.read := by
  funext x
  exact L.composite_at K (Alphabet.within (List.Subset.refl _))

#print axioms read_comp

def restrict (f : Pattern → Pattern) (h : SyntaxAction f) : SignatureActions where
  table := h.images
  agrees sub := (Alphabet.equal_iff (SyntaxAction.templates _)
    (SyntaxAction.templates _)).mpr fun _ ok => (h.extension sub ok).symm

theorem read_restrict (f : Pattern → Pattern) (h : SyntaxAction f) :
    (restrict f h).read = f := by
  funext x
  exact h.realize (Alphabet.within (List.Subset.refl _))

def Same (K : SignatureActions) :=
  ∀ sig, Alphabet.equal sig (term (L.table sig)) (term (K.table sig))

theorem same_iff (K : SignatureActions) : L.Same K ↔ L.read = K.read := by
  constructor
  · intro test
    funext x
    exact (Alphabet.equal_iff (SyntaxAction.templates _) (SyntaxAction.templates _)).mp
      (test _) _ (Alphabet.within (List.Subset.refl _))
  · intro eq sig
    refine (Alphabet.equal_iff (SyntaxAction.templates _) (SyntaxAction.templates _)).mpr ?_
    intro x h
    rw [← L.here h,← K.here h,eq]

def equivalence : Setoid SignatureActions where
  r := Same
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · exact fun a => (a.same_iff _).mpr rfl
    · exact fun {a b} h => (b.same_iff _).mpr ((a.same_iff _).mp h).symm
    · exact fun {a b c} f g =>
        (a.same_iff _).mpr (((a.same_iff _).mp f).trans ((b.same_iff _).mp g))

/-- The semantics of coherent finite tables, identifying tables by
their tests at each signature, is exactly the algebra of syntax actions. -/
def classification :
    Quotient equivalence ≃ {f : Pattern → Pattern // SyntaxAction f} where
  toFun := Quotient.lift (fun t => ⟨t.read,t.action⟩)
    (fun p q h => Subtype.ext ((p.same_iff q).mp h))
  invFun f := Quotient.mk equivalence (restrict f.val f.property)
  left_inv := by
    intro x
    refine Quotient.inductionOn x (fun p => ?_)
    exact Quotient.sound ((same_iff _ _).mpr (read_restrict p.read p.action))
  right_inv f := Subtype.ext (read_restrict f.val f.property)

#print axioms same_iff
#print axioms classification

#print axioms natural
#print axioms action

end SignatureActions
end Mettapedia.GSLT.Control
