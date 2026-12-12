module

public import Mettapedia.GSLT.Control.FocusedDispatch
public import Mettapedia.GSLT.Control.DispatchControls

/-! # The pair-dispatch group in the focused evaluator

Both leading arms fit the pair (A,B). The first returns the captured B;
reversing the first two arms returns A. Here the input check reads the
two finite tag positions. The qualification proof concerns exactly the
well-shaped inputs admitted by the check.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.FocusedDispatchControls
open DispatchControls
open FocusedDispatch

def project : Answer → Term
  | .resA t | .resB t | .resDef t => t
  | .same | .ok => a
  | .diff | .fallback => b

def termArm (x : DArm) : Arm signature Label Question Term :=
  ⟨x.label,x.shape,x.premises,project ∘ x.result⟩

def isTag : Term → Bool
  | .node .tagA [] | .node .tagB [] => true
  | _ => false

private theorem tagCases {t : Term} (tag : isTag t = true) : t = a ∨ t = b := by
  unfold isTag at tag
  split at tag <;> first | exact .inl rfl | exact .inr rfl | contradiction

def admitted : Term → Bool
  | .node .matchPair [.node .pair [x,y]] => isTag x && isTag y
  | _ => false

def groups (arms : List DArm) : Groups signature Label Question where
  admit := admitted
  byHead c := if c = Op.matchPair then some (arms.map termArm) else none

private theorem qualified (arms : List DArm) (good : ∀ arm ∈ arms, arm.Sound valuesDecl answer Op.matchPair) :
    Qualified valuesDecl (groups arms) answer where
  inputs t ok c ts _ viewed _ := by
    change admitted t = true at ok
    unfold admitted at ok
    split at ok
    next x y =>
      obtain ⟨tx,ty⟩ := Bool.and_eq_true_iff.mp ok
      cases viewed
      exact .cons (conforms_pair (tagCases tx) (tagCases ty)) .nil
    next => contradiction
  arms c given reg x mem := by
    change (if c = Op.matchPair then _ else none) = some given at reg
    split at reg
    next same =>
      subst c
      cases reg
      obtain ⟨r,inList,rfl⟩ := List.mem_map.mp mem
      exact good r inList
    next => contradiction
  active t ok c ts arms' viewed reg := by
    change (if c = Op.matchPair then _ else none) = some arms' at reg
    split at reg
    next same => rw [valuesDecl.isValue_of_view viewed,same]; rfl
    next => contradiction

theorem order_changes_lowered_step :
    Root valuesDecl (groups orderAB) answer (askPair (pair a b)) b ∧
    ¬ Root valuesDecl (groups orderAB) answer (askPair (pair a b)) a ∧
      Root valuesDecl (groups orderBA) answer (askPair (pair a b)) a := by
  have ab := qualified orderAB orderAB_sound
  have swap : orderBA.Perm orderAB := List.Perm.swap ..
  have ba := qualified orderBA fun x hx => orderAB_sound x (swap.mem_iff.mp hx)
  rw [← root_iff ab, ← root_iff ab, ← root_iff ba]
  change b ∈ [b] ∧ a ∉ [b] ∧ a ∈ [a]
  exact ⟨List.mem_cons_self,by simp [a,b],List.mem_cons_self⟩

theorem malformed_has_no_contraction :
    successors (groups orderAB) answer (askPair (.node .pair [])) = [] := rfl
end Mettapedia.GSLT.Control.FocusedDispatchControls
