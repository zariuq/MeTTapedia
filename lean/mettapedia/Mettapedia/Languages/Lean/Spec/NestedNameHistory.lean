module

public import Mettapedia.Languages.Lean.Spec.NestedNameControl
public import Mettapedia.Languages.Lean.Spec.NestedSoundness
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# A declared family and the preceding ordinary definitions

The completed environment also contains the recursor of Empty.
It is built from the empty theory by one ordinary inductive
declaration followed by n safe definitions, with no axioms.
The definitions occupy consecutive generated suffixes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.NameControl

open _root_.Lean (Name)

def emptyDecl : InductDecl :=
  ⟨0,[type0],[⟨`Empty,.forallE type0 type0,[],.succ .zero,[],none⟩]⟩

def recursor := Block.recInfo emptyDecl false 0
def base (n : Nat) := Check.extendN (crowded n) recursor
def rules := Nested.equations (fun _ => False) emptyDecl

theorem printed : recursor.name = `Empty.rec := by with_unfolding_all rfl

theorem constructor_info :
    Block.blockInfos emptyDecl false = [family,recursor] := by with_unfolding_all rfl

theorem before : base 0 = published Env.empty emptyDecl := by
  rw [base,published_eq,constructor_info,Check.extendN_eq]
  have zero : crowded 0 = Env.empty.extend family := by
    unfold crowded Env.extend
    congr 1
    funext x
    by_cases same : x = `Empty <;> simp [family,ConstInfo.name,nameEqB_iff,held,Env.empty,same]
  rw [zero]
  rfl

def definitionAt (n : Nat) :=
  ConstInfo.defnInfo (candidate `Empty (n+1)) 0 type0 (.sort .zero) .safe

theorem new_name (n : Nat) :
    candidate `Empty (n+1) ≠ `Empty ∧ candidate `Empty (n+1) ≠ recursor.name := by
  rw [label,printed]
  constructor
  · intro eq
    cases (Name.str.inj eq).1
  · intro eq
    exact (by decide : `_nested ≠ `Empty) (Name.str.inj eq).1

theorem inserted (n : Nat) : crowded (n+1) = (crowded n).extend (definitionAt n) := by
  unfold crowded Env.extend
  congr 1
  funext x
  have more : held (n+1) = held n ++ [candidate `Empty (n+1)] := by
    rw [held,held,List.range_succ,List.map_append,List.map_singleton]
  by_cases eq : x = candidate `Empty (n+1)
  · subst x
    simp [definitionAt,ConstInfo.name,nameEqB_iff,(new_name n).1,more]
  · simp [definitionAt,ConstInfo.name,nameEqB_iff,more,eq]

theorem next (n : Nat) : base (n+1) = (base n).extend (definitionAt n) := by
  rw [base,base,inserted,Check.extendN_eq]
  unfold Env.extend
  congr 1
  funext x
  change (if x = recursor.name then _ else _) = _
  have printedDef : (definitionAt n).name = candidate `Empty (n+1) := rfl
  by_cases eq : x = candidate `Empty (n+1)
  · subst x
    simp only [printedDef,ite_eq_right (new_name n).2]
  · simp only [printedDef,ite_eq_right eq]

theorem nonquot (n : Nat) : isQuotFamily (candidate `Empty (n+1)) = false := by
  rw [label]
  simp [isQuotFamily,quotName,quotMkName,quotLiftName,quotIndName]

theorem vacant (n : Nat) : (base n).lookup (candidate `Empty (n+1)) = none := by
  rw [base,Check.extendN_eq,Env.lookup_extend_ne _ _ (new_name n).2,query,
    ite_eq_right (Nat.lt_irrefl n)]

theorem installed (n : Nat) :
    TypedEnvExt true .strictNeverZero {}
      (Env.empty,fun _ => False) (base n,rules) := by
  induction n with
  | zero =>
    rw [before,published_eq]
    have accepted : Check.verdict true .strictNeverZero {} Env.empty [] [] 24
        (.inductDecl false emptyDecl) = .ok () := by
      apply Check.verdict_ok_iff.mpr
      decide +kernel
    exact .step (.refl _) (Check.checkDecl_sound (eqL := []) (arithL := [])
      (eqs := fun _ => False) (fun _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (Check.verdict_ok_iff.mp accepted) rfl)
  | succ n ih =>
    rw [next]
    exact .step ih (.addDef _ 0 type0 (.sort .zero) .safe (.succ (.succ .zero))
      (vacant n) (nonquot n) (by decide) (fun h => nomatch h) trivial trivial
      (.sortDF (l := .succ .zero) (l' := .succ .zero) trivial trivial rfl)
      (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl))

theorem probe (n fuel start : Nat) :
    nextName (base n) `Empty fuel (start+1) = nextName (crowded n) `Empty fuel (start+1) := by
  induction fuel generalizing start with
  | zero => rfl
  | succ k ih =>
    conv => lhs; rw [nextName]
    conv => rhs; rw [nextName]
    have same : (base n).lookup (candidate `Empty (start+1)) =
        (crowded n).lookup (candidate `Empty (start+1)) := by
      rw [base,Check.extendN_eq,Env.lookup_extend_ne _ _ (new_name start).2]
    rw [same]
    cases (crowded n).lookup (candidate `Empty (start+1)) with
    | none => rfl
    | some => exact ih (start+1)

theorem real_boundary (n : Nat) :
    nextName (base n) `Empty n 1 = .error .exhausted ∧
    nextName (base n) `Empty (n+1) 1 = .ok (candidate `Empty (n+1),n+2) :=
  ⟨(probe n n 0).trans (boundary n).1,(probe n (n+1) 0).trans (boundary n).2⟩

theorem blocked (n : Nat) :
    enqueue (base n) n key [`Empty] {} = .error .exhausted := by
  have stop := (real_boundary n).1
  rw [enqueue]
  simp [stop]
  rfl

theorem picked (n : Nat) :
    enqueue (base n) (n+1) key [`Empty] {} =
      .ok ⟨[⟨key,candidate `Empty (n+1)⟩],n+2⟩ := by
  have pick := (real_boundary n).2
  rw [enqueue]
  simp [pick,enqueue,key]
  rfl

end Mettapedia.Languages.Lean.Spec.Nested.NameControl
