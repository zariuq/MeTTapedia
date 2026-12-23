module

public import Mettapedia.Languages.HOLLight.ReplayRetained

/-!
# An alias, a pending theorem and a label after drops

Two reflexivity records produce equal objects at distinct identifiers.
Only identifier zero is emitted and labelled. The final drop of both
identifiers must preserve both captures, including across delivery.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.ReplayOccupancy.Controls

open Mettapedia.Machines.SparseOccupancy
open RuleModulePrimitives RuleModuleKernelSoundness RuleModuleKernelSyntax

def ty : HTy := .Tyvar nmT
def tm : HTerm := .Var nmT ty
def proved : HThm := ⟨.tmnil,mkEqDirect ty tm tm⟩
def object : Obj := .thm proved .nil

def r0 := initialReplay .sealed .strict
def r1 := commitOk {r0 with tables := {r0.tables with names := tablePut emptyTable (.ok (.name nmT))}}
def r2 := commitOk (putType r1 ty)
def r3 := commitOk (putTerm r2 tm)
def r4 := commitOk (putThm r3 proved .nil)
def r5 := commitOk (putThm r4 proved .nil)
def r6 := commitOk {r5 with book := {r5.book with emitted := .cons proved .nil}}
def r7 := commitOk {r6 with book := {r6.book with labels := .cons .nz nmT .nil}}
def r8 := commitOk {r7 with tables := {r7.tables with thms := tableSet r7.tables.thms .nz .dropped}}
def r9 := commitOk {r8 with tables := {r8.tables with thms := tableSet r8.tables.thms (enc 1) .dropped}}
def r10 := commitOk {r9 with tables := {r9.tables with types := tableSet r9.tables.types .nz .dropped}}
def r11 := commitOk {r10 with tables := {r10.tables with terms := tableSet r10.tables.terms .nz .dropped}}

def path : List (Record × Replay) :=
  [(.name nmT,r1),(.tyvar .nz,r2),(.var .nz .nz,r3),
    (.refl .nz,r4),(.refl .nz,r5),(.emit .nz,r6),(.label .nz .nz,r7),
    (.dropThm .nz,r8),(.dropThm (enc 1),r9),(.dropType .nz,r10),(.dropTerm .nz,r11)]

theorem trajectory : Prefix r0 path r11 := by
  refine .next (.ok (by decide) .name) ?_
  refine .next (.ok (by decide) (.tyvar (s := nmT) (by decide))) ?_
  refine .next (.ok (by decide) (.var (s := nmT) (ty := ty) (by decide) (by decide))) ?_
  refine .next (.ok (by decide) (.refl (x := tm) (th := proved) (by decide) (.mk (by decide)))) ?_
  refine .next (.ok (by decide) (.refl (x := tm) (th := proved) (by decide) (.mk (by decide)))) ?_
  refine .next (.ok (by decide) (.emit (th := proved) (d := .nil) (by decide))) ?_
  refine .next (.ok (by decide) (.label (s := nmT) (by decide))) ?_
  refine .next (.ok (by decide) .dropThm) ?_
  refine .next (.ok (by decide) .dropThm) ?_
  refine .next (.ok (by decide) .dropType) ?_
  exact .next (.ok (by decide) .dropTerm) .empty

def saved := capture (capture Kept.start r5 (.emit .nz) r6) r6 (.label .nz .nz) r7

theorem aliases :
    fullScan r5.tables.thms = [object,object] ∧
    fullScan r8.tables.thms = [object] ∧
    getThm? r8.tables .nz = none ∧ getThm? r8.tables (enc 1) = some (proved,.nil) ∧
    fullScan r9.tables.thms = [] := by decide +kernel

theorem roots :
    visit (run initial r0 path) r11.tables saved = [object,object] := by
  rw [r0,after_prefix trajectory]
  decide +kernel

theorem retained :
    saved.pending = [object] ∧ saved.labels = [(.nz,nmT,object)] ∧
    saved.deliver false = (none,saved) ∧
    (saved.deliver true).2.pending = [] ∧ (saved.deliver true).2.handles = [object] ∧
    (saved.deliver true).2.roots = [object,object] := by decide +kernel

theorem stale :
    validate r11.tables (.dropThm .nz) = .invalid .droppedRef ∧
    validate r11.tables (.emit .nz) = .invalid .droppedRef ∧
    validate r11.tables (.emit (enc 2)) = .invalid .futureRef := by decide +kernel

def failed := tablePut (tablePut emptyTable .failed) .failed

theorem failed_slots :
    val failed.next = 2 ∧ fullScan failed = [] ∧ vUse failed .nz = .depfail ∧
    vDrop failed .nz = .valid ∧
    vDrop (tableSet failed .nz .dropped) .nz = .invalid .droppedRef := by decide +kernel

theorem failed_step :
    Covers (outputs initial r0.tables false .thm2) (putFailed r0.tables .thm2) :=
  (start .sealed .strict).failed _

end Mettapedia.Languages.HOLLight.ReplayOccupancy.Controls
