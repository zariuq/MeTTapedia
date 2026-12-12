module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordFrameReaders
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordNativePending

/-! # Reading a charged source cursor from native controller states

Each raw continuation remembers a source place and the obligation to resume
the remaining instructions at its parent. Head tests and Boolean choices
carry the interpretation of their selected continuation. The charged source
prefix starts at the public load and records each original redex.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Control.LocalStrategy (Word Place inspect)
open Control.LocalStrategy.Cursor (Saved State Walk Execution)
open SestoftAgreement (Active recorded)
open Control.Sestoft (Term)
open PortRules (str state)
open Payload (publicObject nat)
open Sites (log word)
open Publication (form)
open RootExecution (request eval)
open NativeControl (ret doneRow)

abbrev Ready (p : Program) (s : Bool) (m : String) (t : Pattern) (w : Word) :=
  Control.LocalStrategy.Progress.Ready p.interface (Active p) (Term s) m t (inspect p.interface m t w)

inductive Stack (p : Program) (s : Bool) (root : String) :
    {m : String} → Saved p.interface root m → Atom → Prop where
  | halt : Stack p s root .nil (.symbol "halt")
  | push {outer sub : String} {k : Saved p.interface root outer} {wire : Atom} (tail : Stack p s root k wire)
      {t key x} (site : Sites.Site p) (put : site.put = x.put) (found : p.interface.locate t key = some x)
      (rest : Word) (mode : Active p outer) (resume : ∀ v, Term s v → Term s (x.put v) ∧ Ready p s outer (x.put v) rest) :
      Stack p s root (k.push t key rest x found sub) (site.saved outer rest wire)

theorem Stack.ground {p s root m k wire} (stack : Stack p s root (m := m) k wire) : isGroundAtom wire = true := by
  induction stack with
  | halt => rfl
  | push _ site _ _ rest _ _ ih => exact Sites.ground_saved site _ rest ih

def Trace (p : Program) (root : String) (start : Pattern) (budget : Nat) (q : State p.interface root)
    (fuel : Nat) (history : List Pattern) : Prop :=
  ∃ trail, Execution p.interface (.eval start .nil) budget [] trail q fuel history

theorem Trace.silent {p root start budget q r fuel hist} (path : Trace p root start budget q fuel hist)
    (step : Control.LocalStrategy.Cursor.Step p.interface q [] r) : Trace p root start budget r fuel hist := by
  obtain ⟨w,run⟩ := path
  obtain ⟨walk,amount,stored⟩ := Execution.exact.mp run
  exact ⟨w,Execution.exact.mpr ⟨by simpa using walk.append (.cons step .nil),amount,stored⟩⟩

theorem Trace.charge {p root start budget q r t e fuel hist} (path : Trace p root start budget q (fuel+1) hist)
    (step : Control.LocalStrategy.Cursor.Step p.interface q [(t,e)] r) : Trace p root start budget r fuel (t :: hist) := by
  obtain ⟨w,run⟩ := path
  obtain ⟨walk,amount,stored⟩ := Execution.exact.mp run
  refine ⟨w ++ [(t,e)],Execution.exact.mpr ⟨by simpa using walk.append (.cons step .nil),?_,?_⟩⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · simp [stored,List.reverse_append]

inductive At (p : Program) (s : Bool) (root : String) (start : Pattern) (budget : Nat) : Atom → Prop where
  | eval {m t k wire fuel hist} (stack : Stack p s root (m := m) k wire) (mode : Active p m) (typed : Term s t)
      (path : Trace p root start budget (.eval t k) fuel hist) :
      At p s root start budget (RootExecution.eval (str m) (publicObject t) wire (nat fuel) (log hist))
  | run {m t items k wire fuel hist} (stack : Stack p s root (m := m) k wire) (mode : Active p m) (typed : Term s t)
      (ctor : ∃ h xs, t = Pattern.apply h xs) (ready : Ready p s m t items)
      (path : Trace p root start budget (.run t items k) fuel hist) :
      At p s root start budget (state (str m) (publicObject t) (word m items) wire (nat fuel) (log hist))
  | ret {m v k wire fuel hist} (stack : Stack p s root (m := m) k wire) (typed : Term s v)
      (path : Trace p root start budget (.ret v k) fuel hist) :
      At p s root start budget (NativeControl.ret (publicObject v) wire (nat fuel) (log hist))
  | request {m t k wire fuel hist e v} (stack : Stack p s root (m := m) k wire) (mode : Active p m) (typed : Term s v)
      (roots : p.interface.roots t = [(e,v)]) (path : Trace p root start budget (.request t k) fuel hist) :
      At p s root start budget (RootExecution.request (str m) (publicObject t) wire (nat fuel) (log hist))
  | test (obj : Guards.Subject) (head : String) (pol : Bool) (on off : Atom)
      (next : At p s root start budget (if obj.hit head = pol then on else off)) :
      At p s root start budget (Guards.test obj.atom (str head) (Guards.polarity pol) on off)
  | choice (hit pol : Bool) (on off : Atom) (next : At p s root start budget (if hit = pol then on else off)) :
      At p s root start budget (Guards.choice hit (Guards.polarity pol) on off)
  | done {v fuel hist} (path : Trace p root start budget (.ret v .nil) fuel hist) :
      At p s root start budget (doneRow (publicObject v) (log hist))
  | pending {m t} {k : Saved p.interface root m} {hist e v}
      (roots : p.interface.roots t = [(e,v)]) (path : Trace p root start budget (.request t k) 0 hist) :
      At p s root start budget (form "w-pending" [publicObject t,log hist])

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
