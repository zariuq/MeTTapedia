module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ProductQuestions

/-!
# Products exposed by a recursor or by identity elimination

Move only the demanded argument into focus. On return a constructor
determines the rule, leaving the methods and any further eliminations
in their original context. This calculation preserves written syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ComputedProducts

open ProductExposure TowerNumbersModel NumbersWithIdentity

variable {n : Nat} (l : Levels)

abbrev Term (n : Nat) := ATm Tower.Head n

def recursor (P z s : Term n) : Term n :=
  .app (.app (.app (.const numRec) P) z) s

def eliminate (A x P d y : Term n) : Term n :=
  .app (.app (.app (.app (.app (.const J) A) x) P) d) y

private theorem root {a b : Term n} (fs : List (Frame Tower.Head n))
    (h : (rules l).computation.step a.erase b.erase) :
    StepCore (rules l).computation (rules l).headEq (plug a fs).erase (plug b fs).erase := by
  have move : StepCore (rules l).computation (rules l).headEq
      (subst ids a.erase) (subst ids b.erase) := by
    rw [subst_ids,subst_ids]
    exact .root h
  simpa only [subst_ids] using under_frames (R := rules l) (a := a) (b := b) fs move

def number : Plan Tower.Head n
  | (.const r, .apply P :: .apply z :: .apply s :: .apply v :: fs) =>
      if r = numRec then some (v, .inspectedBy (recursor P z s) :: fs) else none
  | (.const c, .inspectedBy (.app (.app (.app (.const r) _) z) _) :: fs) =>
      if r = numRec ∧ c = zero then some (z,fs) else none
  | (.const c, .apply v :: .inspectedBy (.app (.app (.app (.const r) P) z) s) :: fs) =>
      if r = numRec ∧ c = succ then
        some (.app (.app s v) (.app (recursor P z s) v),fs)
      else none
  | _ => none

def path : Plan Tower.Head n
  | (.const j, .apply A :: .apply x :: .apply P :: .apply d :: .apply y :: .apply p :: fs) =>
      if j = J then some (p, .inspectedBy (eliminate A x P d y) :: fs) else none
  | (.refl _, .inspectedBy (.app (.app (.app (.app (.app (.const j) _) _) _) d) _) :: fs) =>
      if j = J then some (d,fs) else none
  | _ => none

theorem number_licensed : Licensed (rules l) (number (n := n)) := by
  intro p q h
  fun_cases number p <;> simp_all [number] <;> subst q <;> try exact .inl rfl
  · rename_i _ _ P z s fs _
    right
    apply root l (a := .app (recursor P z s) (.const zero)) (b := z) fs
    exact .inl ⟨P.erase,[z.erase,s.erase],0,zero,[],[],z.erase,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rename_i _ v _ P z s fs _
    right
    apply root l (a := .app (recursor P z s) (.app (.const succ) v))
      (b := .app (.app s v) (.app (recursor P z s) v)) fs
    exact .inl ⟨P.erase,[z.erase,s.erase],1,succ,[.recursive],[v.erase],s.erase,
      rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem path_licensed : Licensed (rules l) (path (n := n)) := by
  intro p q h
  fun_cases path p <;> simp_all [path] <;> subst q <;> try exact .inl rfl
  · rename_i v A x P d y fs
    right
    apply root l (a := .app (eliminate A x P d y) (.refl v)) (b := d) fs
    exact .inr ⟨A.erase,x.erase,P.erase,d.erase,y.erase,v.erase,rfl,rfl⟩

def plan : Plan Tower.Head n := fun p => (number p).orElse fun _ => path p

theorem licensed : Licensed (rules l) (plan (n := n)) := by
  intro p q h
  unfold plan at h
  cases step : number p with
  | none => rw [step] at h; exact path_licensed l p q h
  | some t =>
    rw [step] at h
    obtain rfl := Option.some.inj (show some t = some q from h)
    exact number_licensed l p _ step

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ComputedProducts
