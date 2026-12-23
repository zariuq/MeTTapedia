module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentSplit

/-!
# Two approvals lead to one receiving history

One candidate reuses a premise and another violates the intermediate
child boundary. Both have the correct outer boundaries and none of
their individual target events is invalid. The interpreter issues
neither address. The two legitimate receipts have different origins.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Menu

theorem single_play (m : Menu f) (e : Firing A) (i : ℕ) (b : Output f e)
    (yes : atIndex m e i = some b) :
    play m (Exchange.unit e) [i] = some ⟨_,_,b⟩ := by
  apply (play_iff ..).mpr
  refine ⟨[⟨e,b⟩],?_,rfl,rfl,rfl,?_⟩
  · change rows m [e] [i] = _
    rw [rows,yes];rfl
  · change word b.val ++ [] = word b.val
    exact List.append_nil _

def verify (m : Menu f) (p : History A) (is : List ℕ) (q : History B) :=
  ((play m p is).map (same q)).getD false

theorem verify_iff (m : Menu f) (p : History A) (is : List ℕ) (q : History B) :
    verify m p is q = true ↔ (is,q) ∈ issue m p := by
  rw [issued_iff,verify]
  cases h : play m p is with
  | none => simp
  | some z =>
    change same q z = true ↔ some z = some q
    rw [same_iff,Option.some.injEq]
    exact eq_comm

end Menu

namespace Split

open Ordered.Split (earlier later chosen)
open Ordered.Native.Copying.Interpretation (block)

theorem receipts : Menu.issue offers incoming = [([0],output),([2],output)] := by
  have yes : Menu.play offers incoming [0] = some output :=
    Menu.single_play offers input 0 (block accepted.1.2) both_choices.1
  have also : Menu.play offers incoming [2] = some output :=
    Menu.single_play offers input 2 (block accepted.1.2) both_choices.2
  have options : Menu.choices offers (authentic incoming.block.val) = [[0],[2]] := by
    change (Menu.indices offers input :: []).sections = _
    rw [positions]
    rfl
  unfold Menu.issue
  rw [options]
  simp [yes,also]

theorem exactly (is : List ℕ) (q : History later) :
    Menu.verify offers incoming is q = true ↔ (is = [0] ∨ is = [2]) ∧ q = output := by
  refine (Menu.verify_iff ..).trans ?_
  rw [receipts]
  simp [or_and_right]

theorem wrong_receipt :
    Menu.verify offers incoming [1] output = false ∧
    Menu.verify offers incoming [3] output = false ∧
    Menu.verify offers incoming [2,0] output = false ∧
    Menu.verify offers incoming [] output = false := by
  simp only [← Bool.not_eq_true,exactly]
  decide

theorem followers :
    (Menu.controller offers [0]).image incoming = some output ∧
    (Menu.controller offers [2]).image incoming = some output :=
  ⟨Menu.implements _ _ _ _ (by rw [receipts];simp),
   Menu.implements _ _ _ _ (by rw [receipts];simp)⟩

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
universe u

theorem live {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G) (q : History later) :
    Live.translates X a prior (lift (Menu.permits offers))
        (Live.encode X a prior ⟨earlier⟩ incoming) (Live.encode X a prior ⟨later⟩ q) ↔
      q = output := by
  refine (Menu.live offers X a prior incoming q).trans ?_
  simp only [receipts,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,l|r⟩
    · exact l.2
    exact r.2
  · rintro rfl
    exact ⟨_,Or.inl ⟨rfl,rfl⟩⟩

theorem work :
    (Menu.issue offers incoming).length = 2 ∧
      (Menu.issue offers incoming).map Prod.snd = [output,output] ∧
      (Menu.issue offers incoming).map Prod.fst = [[0],[2]] := by
  rw [receipts]
  exact ⟨rfl,rfl,rfl⟩

end Split

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
