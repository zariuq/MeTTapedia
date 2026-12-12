module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordThreads

/-! # Nested call/return through a live public program

A subsidiary may perform arbitrary controller and cache work between entry
and return. Its path composes with the two exposed source-field firings.
The same evaluator also admits an explicit instruction cursor whose finite
publications preserve and reflect the independent source judgment, remaining
guest budget and complete physical redex log.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open PortRules (str cons state)
open Publication (form)
open Sites (Site word log)
open Payload (publicObject)
open Threads (Chain)
open Control.LocalStrategy

namespace Sites
/-- The operand and parent do not have to share a strategy. Fuel and history
at return need not equal what was present at entry. -/
theorem Site.subcall {p n text} (image : Frames.Inspected p n text) (s : Site p) (m sub : String) (rest : Word)
    (k : Atom) (ground : isGroundAtom k = true) (startFuel endFuel : Nat) (past later : List Pattern) (value : Pattern)
    (aux : Nat → Set Atom) (j r : Nat) (commands : List Atom)
    (child : Chain image.rows aux (j+1)
      (form "w-eval" [str sub,publicObject s.child,s.saved m rest k,Payload.nat startFuel,log past]) commands r
      (form "w-ret" [publicObject value,s.saved m rest k,Payload.nat endFuel,log later])) :
    let before := state (str m) (publicObject s.parent) (cons (form "visit" [str sub,str s.key]) (word m rest)) k
      (Payload.nat startFuel) (log past)
    let entry := form "w-eval" [str sub,publicObject s.child,s.saved m rest k,Payload.nat startFuel,log past]
    let returned := form "w-ret" [publicObject value,s.saved m rest k,Payload.nat endFuel,log later]
    let after_ := state (str m) (publicObject (s.put value)) (word m rest) k (Payload.nat endFuel) (log later)
    let pushed := PortRules.transfer (PortRules.Action.push.label s.ordinal s.slot.val) (before,entry)
    let popped := PortRules.transfer (PortRules.Action.pop.label s.ordinal s.slot.val) (returned,after_)
    Chain image.rows aux j before (popped :: (commands ++ [pushed])) (r+1) after_ := by
  intro before entry returned after_ pushed popped
  have push := (Site.push_iff image s m sub rest k ground startFuel past entry).mpr rfl
  have pop := (Site.pop_iff image s m rest k ground endFuel later value after_).mpr rfl
  have first := Threads.frame_step (Chain.start (aux := aux) j before rfl) push rfl rfl
  exact Threads.frame_step (first.append child) pop rfl rfl

end Sites

namespace SestoftAgreement
/-- Rebuild the public redex atom from the ordered captures without needing
the erased display on the contracted binder. -/
def recorded (s : Bool) : Witness → Option Atom
  | .rule 0 [(k,x),(h,y)] [] =>
    let (b,a) := if s then (x,y) else (y,x)
    if (k,h) = (if s then ("body","argument") else ("argument","body")) then
      some (publicObject (Control.Sestoft.app s (Control.Sestoft.lam none b) a))
    else none
  | _ => none

theorem from_root {p s t w u} (law : Laws p s) (hit : (w,u) ∈ p.interface.roots t) :
    recorded s w = some (publicObject t) := by
  rw [law.scan] at hit
  cases h : Beta.redex? (names s) t with
  | none => simp [Beta.contractum,h] at hit
  | some triple =>
    obtain ⟨d,b,a⟩ := triple
    obtain rfl := (Beta.redex_iff ..).mp h
    obtain ⟨rfl,_⟩ := (by simpa [Beta.contractum,h] using hit : w = _ ∧ u = _)
    cases s <;> simp [recorded,names,Beta.Names.captures,Beta.Names.app,Control.Sestoft.app,Control.Sestoft.lam]

theorem read_history {p s m} (law : Laws p s) {q r : Cursor.State p.interface m} {trail}
    (path : Cursor.Walk p.interface q trail r) :
    (trail.map Prod.snd).mapM (recorded s) = some (trail.map (publicObject ∘ Prod.fst)) := by
  induction path with
  | nil => rfl
  | cons edge _ ih =>
    cases edge <;> try exact ih
    rename_i hit continuation
    simp [from_root law hit,ih]

/-- Every returning instruction-by-instruction execution has the requested
budget and raw history exactly when the independent lambda inference rules
produce them. Multiplicity and chronological order survive the conversion. -/
theorem Verified.registers_iff {m layout} (source : Verified m layout) {t} (term : Control.Sestoft.Term layout t)
    (v : Pattern) (fuel left : Nat) (w : List Witness) (history : List Atom) :
    (∃ trail stored, Cursor.Execution source.program.interface (.eval t (.nil : Cursor.Saved source.program.interface m.key m.key))
      fuel [] trail (.ret v .nil) left stored ∧ trail.map Prod.snd = w ∧ stored.map publicObject = history) ↔
      Control.Sestoft.Derives layout (witness layout) m t w v ∧ fuel = left + w.length ∧
        w.mapM (recorded layout) = some history.reverse := by
  constructor
  · rintro ⟨trail,_,run,rfl,rfl⟩
    obtain ⟨path,spent,rfl⟩ := Cursor.Execution.exact.mp run
    have result := (source.bigStep term ..).mp path.readback
    exact ⟨result,by simpa using spent,by simpa [List.map_reverse,List.map_map] using read_history source.laws path⟩
  · rintro ⟨ev,amount,tape⟩
    have typed := (Control.LocalStrategy.machine_iff ..).mp ((source.bigStep term ..).mpr ev)
    obtain ⟨trail,path,rfl⟩ := (Cursor.returns_iff ..).mpr typed
    have logs := (read_history source.laws path).symm.trans tape
    have actual := congrArg List.reverse (Option.some.inj logs)
    refine ⟨trail,(trail.map Prod.fst).reverse,Cursor.Execution.exact.mpr ⟨path,by simpa using amount,by simp⟩,rfl,?_⟩
    simpa [List.map_reverse,List.map_map] using actual

end SestoftAgreement
end Mettapedia.GSLT.Compilation.EvaluationLocalWords
