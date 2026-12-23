module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedReceipts
public import Mettapedia.GSLT.Compilation.Correctness.OrderedDisplayedSections
public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityControls
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Shifted provider fields over the actual Down record

The off-index row is a pair at its supplied fixed provider header.
Only its projection to the destination uses the typed map on terms.
The projected endpoints have separate formation proofs. A section
receipt compares them over the lifted path, with the original
records still accessible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Motion
open ModuleGrammar

open Identity (asked offered)

set_option maxHeartbeats 0
set_option maxRecDepth 70000

def link (b : Bool) : Path (theory b) .nil [] nat (succ zero) zero :=
  .citation (downCheck b) (equation b) (accepted b).1

def send : Templates (sig false) (sig true) :=
  ⟨id,fun i => match i with
    | ⟨0,_⟩ => row (header true) (n:=2) (succ (.var 1))⟩

theorem typed_map : DependentJudgments.Typed
    (L := Rows.lang (sig false)) (K := Rows.lang (sig true)) send := by
  refine ⟨(Rows.advance_typed false).constants,?_⟩
  intro i
  match i with
  | ⟨0,_⟩ => exact (Rows.advance_typed false).fields ⟨0,Nat.zero_lt_succ _⟩

def raw : Call (sig false) 0 :=
  ⟨⟨0,Nat.zero_lt_succ _⟩,(outer (succ zero) (tag zero)).values⟩

def projectedCall := send.call raw

theorem fixed_input :
    At (theory false) .nil (succ zero) nat ∧
    At (theory false) .nil (.lam (tag zero)) (.pi nat (value zero)) ∧
    forward raw.values = [succ zero,.lam (tag zero)] ∧
    forward (guardCall false).values = [zero,.lam (tag zero)] := by
  refine ⟨(link false).typed.1,?_,rfl,rfl⟩
  exact (DependentFormation.answers_iff (P := program entry)
    (Check.field .nil (.lam (tag zero)) (.pi nat (value zero))).answer).mp
    (good (qs := [.field .nil (.lam (tag zero)) (.pi nat (value zero))])
      (by kernel_reflexivity) _ List.mem_cons_self)

theorem projection :
    projectedCall = row (header true) offered ∧
    send.call (guardCall false) = guardCall true := by
  constructor
  · apply congrArg (Call.mk _)
    funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  · rw [exact_guard false,exact_guard true]
    apply congrArg (Call.mk _)
    funext i
    change Fin 2 at i
    fin_cases i <;> rfl

theorem typed_field {n : Nat} {Γ : Context n} {u a : Term n} (b : Bool)
    (yes : tests [.field Γ u a]) : At (theory b) Γ u a :=
  (DependentFormation.answers_iff (P := program entry) (Check.field Γ u a).answer).mp
    (good yes _ List.mem_cons_self)

def successorMap : Term 1 := succ (.var 0)

def path : Path (theory true) .nil [] nat offered asked :=
  (link true).map successorMap (typed_field true (by kernel_reflexivity))

def tagFamily : Section (theory true) .nil nat :=
  ⟨value (.var 0),tag (.var 0),typed_field true (by kernel_reflexivity)⟩

def moved : tagFamily.Receipt [] offered asked :=
  ⟨path,tag offered,tag asked,rfl,rfl⟩

theorem displayed_comparison :
    tagFamily.visit path (tag offered) = some moved ∧
    moved.path.origins = [equation true] ∧
    forward projectedCall.values = [offered,moved.before] ∧
    forward (guardCall true).values = [asked,moved.after] ∧
    At (theory true) .nil moved.before (value offered) ∧
    At (theory true) .nil moved.after (value asked) :=
  ⟨(Section.visit_iff ..).mpr ⟨rfl,rfl⟩,rfl,rfl,rfl,moved.typed⟩

theorem wrong_member :
    tagFamily.visit path (tag asked) = none := by
  have wrong : tag (asked (n:=0)) ≠ tagFamily.point offered := by
    change tag (succ zero) ≠ tag (succ (succ (zero (n:=0))))
    decide
  simp [Section.visit,wrong]

theorem back :
    tagFamily.visit (path.trans path.reverse) (tag offered) =
      some (moved.thenDo moved.reverse) ∧
    (moved.thenDo moved.reverse).after = tag offered ∧
    (moved.thenDo moved.reverse).path.origins = [equation true,equation true] :=
  ⟨(moved.composed moved.reverse).1,rfl,rfl⟩

#print axioms typed_map
#print axioms fixed_input
#print axioms projection
#print axioms displayed_comparison
#print axioms wrong_member
#print axioms back

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed
