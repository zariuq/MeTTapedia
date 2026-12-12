module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordReadbackState

/-! # Source readback of running native instructions

A constructor visit, a root attempt and a sibling guard each advance the
source cursor at the named occurrence. A guard may take two further
physical firings before exposing the next cursor state.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Control.LocalStrategy (Word Place Item inspect Offers)
open Control.LocalStrategy.Cursor (Saved)
open SestoftAgreement (Active)
open Control.Sestoft (Term)
open Payload (publicObject nat)
open PortRules (str state cons)
open Sites (log word)
open Publication (form)
open RootExecution (request eval)
open SetExecution (rounds Firing consequence)
open ControlReaders (frame_output)

def startRow (root : String) (start : Pattern) (budget : Nat) :=
  eval (str root) (publicObject start) (.symbol "halt") (nat budget) (.symbol "nil")

def Enabled {mode text} (image : Frames.CheckedReading mode text) (start : Pattern) (budget j : Nat) (f : Firing image.installed.rows) :=
  (↑(consequence f).read : Set Atom) ⊆ rounds (consequence (code := image.installed.rows)) {startRow mode.key start budget} j

variable {mode : Control.Sestoft.Reading} {text : String} (image : Frames.CheckedReading mode text)
variable {start : Pattern} {budget : Nat} {m : String} {t : Pattern} {k : Saved image.source.program.interface mode.key m}
variable {stack : Atom} {fuel : Nat} {hist : List Pattern} {rest : Word}

private theorem missed (ctx : Stack image.source.program image.functionLast mode.key k stack)
    (active : Active image.source.program m) (typed : Term image.functionLast t) (ctor : ∃ h xs, t = Pattern.apply h xs)
    (ok : Ready image.source.program image.functionLast m t (.root :: rest))
    (trace : Trace image.source.program mode.key start budget (.run t (.root :: rest) k) fuel hist)
    (empty : image.source.program.interface.roots t = []) :
    At image.source.program image.functionLast mode.key start budget (state (str m) (publicObject t) (word m rest) stack (nat fuel) (log hist)) := by
  have next : Ready image.source.program image.functionLast m t rest := by
    have closed : image.source.program.interface.closed t = true := rfl
    simpa only [Ready,inspect,empty,closed,↓reduceIte] using ok
  exact .run ctx active typed ctor next (trace.silent (.miss k rest empty rfl))

private theorem run_root (ctx : Stack image.source.program image.functionLast mode.key k stack)
    (active : Active image.source.program m) (typed : Term image.functionLast t) (ctor : ∃ h xs, t = Pattern.apply h xs)
    (ok : Ready image.source.program image.functionLast m t (.root :: rest))
    (trace : Trace image.source.program mode.key start budget (.run t (.root :: rest) k) fuel hist)
    (j : Nat) (f : Firing image.installed.rows) (enabled : Enabled image start budget j f)
    (hit : state (str m) (publicObject t) (word m (.root :: rest)) stack (nat fuel) (log hist) ∈ f.reads) :
    At image.source.program image.functionLast mode.key start budget f.made := by
  cases typed with
  | free | bound => obtain ⟨_,_,eq⟩ := ctor; contradiction
  | ok =>
    rw [ControlReaders.other_root image _ _ _ _ _ _ "Ok" (by decide) f hit]
    exact missed image ctx active .ok ctor ok trace (by rw [image.source.laws.scan]; rfl)
  | abs label body =>
    rw [ControlReaders.other_root image _ _ _ _ _ _ "Lam" (by decide) f hit]
    exact missed image ctx active (.abs label body) ctor ok trace ((image.source.laws.scan _).trans (SestoftAgreement.root_lam ..))
  | @apply fn arg ft at_ =>
    let s := image.functionLast
    let app := Control.Sestoft.app s fn arg
    let yes := request (str m) (publicObject app) stack (nat fuel) (log hist)
    let no := state (str m) (publicObject app) (word m rest) stack (nat fuel) (log hist)
    have physical : publicObject app = PortRules.object "App" (if s then [publicObject arg,publicObject fn] else [publicObject fn,publicObject arg]) := by
      dsimp [app]; cases s <;> simp [Control.Sestoft.app]
    have branch : f.made = Guards.test (publicObject fn) (str "Lam") (str "when") yes no := by
      dsimp [yes,no]; rw [physical]
      exact ControlReaders.application_root image start budget j _ _ _ _ _ _ _ f (physical ▸ hit) enabled
    obtain ⟨subject,code,head⟩ := Guards.subject_of_term (p := image.source.program) ft
    rw [branch,←code]
    refine At.test subject "Lam" true yes no ?_
    have criterion := (NativeControl.app_root_present (p := image.source.program) ft arg)
    rw [head]
    rcases SestoftAgreement.frontier image.source.laws (.apply ft at_) with empty | ⟨⟨e,v⟩,found,vt⟩
    · have neg : image.source.program.interface.hasHead fn "Lam" ≠ true := by
        intro yes
        have some_ := criterion.mpr yes
        rw [←image.source.laws.scan,empty] at some_; contradiction
      simp only [neg]
      exact missed image ctx active (.apply ft at_) ctor ok trace empty
    · have pos := criterion.mp (by rw [←image.source.laws.scan,found]; rfl)
      simp only [pos,↓reduceIte]
      exact .request ctx active vt found (trace.silent (.ask k rest found))

private theorem run_field (ctx : Stack image.source.program image.functionLast mode.key k stack)
    (active : Active image.source.program m) (typed : Term image.functionLast t) (key : String) (sub : Option String)
    (ok : Ready image.source.program image.functionLast m t (.field key sub :: rest))
    (trace : Trace image.source.program mode.key start budget (.run t (.field key sub :: rest) k) fuel hist)
    (f : Firing image.installed.rows) (hit : state (str m) (publicObject t) (word m (.field key sub :: rest)) stack (nat fuel) (log hist) ∈ f.reads) :
    At image.source.program image.functionLast mode.key start budget f.made := by
  unfold Ready at ok
  cases found : image.source.program.interface.locate t key with
  | none => rw [(Control.LocalStrategy.inspect_iff ..).mpr (Offers.missing found)] at ok; cases ok
  | some x =>
    rw [(Control.LocalStrategy.inspect_iff ..).mpr (Offers.child found)] at ok
    cases ok with
    | child modeOK childOK resume =>
      obtain ⟨site,parent,field,child,put⟩ := Sites.lambda_site image.source.laws typed found
      have step := site.pushes m (sub.getD m) rest stack fuel hist
      rw [parent,field,child] at step
      rw [frame_output image site step f hit]
      exact .eval (.push ctx site put found rest active
        (fun v well => ⟨(NativeControl.typed_field image.source.laws typed found).2 v well,resume v well⟩))
        modeOK childOK (trace.silent (.visit k rest found))

private theorem run_guard (ctx : Stack image.source.program image.functionLast mode.key k stack)
    (active : Active image.source.program m) (typed : Term image.functionLast t) (ctor : ∃ h xs, t = Pattern.apply h xs)
    (g : Control.LocalStrategy.HeadTest String) (key : String) (sub : Option String)
    (ok : Ready image.source.program image.functionLast m t (.guarded g key sub :: rest))
    (trace : Trace image.source.program mode.key start budget (.run t (.guarded g key sub :: rest) k) fuel hist)
    (f : Firing image.installed.rows) (hit : state (str m) (publicObject t) (word m (.guarded g key sub :: rest)) stack (nat fuel) (log hist) ∈ f.reads) :
    At image.source.program image.functionLast mode.key start budget f.made := by
  cases found : image.source.program.interface.locate t g.field with
  | none =>
    have missing : Control.LocalStrategy.test image.source.program.interface t g = none := by simp [Control.LocalStrategy.test,found]
    unfold Ready at ok
    rw [(Control.LocalStrategy.inspect_iff ..).mpr (Offers.guardMissing missing)] at ok
    cases ok
  | some x =>
    obtain ⟨site,parent,field,child,_⟩ := Sites.lambda_site image.source.laws typed found
    let on := state (str m) (publicObject t) (word m (.field key sub :: rest)) stack (nat fuel) (log hist)
    let off := state (str m) (publicObject t) (word m rest) stack (nat fuel) (log hist)
    have edge := ((site.guard_iff image.installed m key g.head sub g.positive rest stack ctx.ground fuel hist _).mpr rfl)
    have step := ((PortRules.installed_iff image.installed .guardField site.registered ..).mp edge).1
    rw [parent,field,child] at step
    have produced : f.made = Guards.test (publicObject x.child) (str g.head) (Guards.polarity g.positive) on off := frame_output image site step f hit
    obtain ⟨subject,code,head⟩ := Guards.subject_of_term (p := image.source.program) ((NativeControl.typed_field image.source.laws typed found).1)
    rw [produced,←code]; refine At.test subject g.head g.positive on off ?_
    rw [head]
    by_cases same : image.source.program.interface.hasHead x.child g.head = g.positive
    · have yes : Control.LocalStrategy.test image.source.program.interface t g = some true := by simp [Control.LocalStrategy.test,found,same]
      simp only [same,↓reduceIte]
      exact .run ctx active typed ctor (by simpa only [Ready,inspect,yes] using ok) (trace.silent (.guardYes k rest yes))
    · have no : Control.LocalStrategy.test image.source.program.interface t g = some false := by simp [Control.LocalStrategy.test,found,same]
      simp only [same,↓reduceIte]
      exact .run ctx active typed ctor (by simpa only [Ready,inspect,no] using ok) (trace.silent (.guardNo k rest no))

theorem from_run (ctx : Stack image.source.program image.functionLast mode.key k stack)
    (active : Active image.source.program m) (typed : Term image.functionLast t) (ctor : ∃ h xs, t = Pattern.apply h xs)
    (ops : Word) (ok : Ready image.source.program image.functionLast m t ops)
    (trace : Trace image.source.program mode.key start budget (.run t ops k) fuel hist)
    (j : Nat) (f : Firing image.installed.rows) (enabled : Enabled image start budget j f)
    (hit : state (str m) (publicObject t) (word m ops) stack (nat fuel) (log hist) ∈ f.reads) :
    At image.source.program image.functionLast mode.key start budget f.made := by
  cases ops with
  | nil =>
    rw [ControlReaders.empty_output image _ _ _ _ _ f hit]
    obtain ⟨m,rfl,yes⟩ := active
    exact .ret ctx typed (trace.silent (.finish k (image.source.laws.accepts yes t)))
  | cons op ops =>
    cases op with
    | root => exact run_root image ctx active typed ctor ok trace j f enabled hit
    | field key sub => exact run_field image ctx active typed key sub ok trace f hit
    | guarded g key sub => exact run_guard image ctx active typed ctor g key sub ok trace f hit

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
