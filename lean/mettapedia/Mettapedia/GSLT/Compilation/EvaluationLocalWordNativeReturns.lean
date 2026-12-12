module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordNativeSelection

/-! # Realization of budgeted refocusing runs on the complete native store

Each reachable continuation retains the physical saved frame and the
source obligation for its resumption. A finite observation can finish in
a child, at any root request or at the outer return. The simulation also
covers finite prefixes of computations that never return.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeControl
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Mettapedia.Machines.Refocusing (Configuration)
open Control.LocalStrategy (Stack Config Frame Word Offer Offers inspect machine eventAt)
open SestoftAgreement (Active recorded witness)
open Control.Sestoft (Term Derives)
open PortRules (str)
open Sites (log)
open Payload (publicObject nat)
open RootExecution (eval request)
open SetExecution (rounds consequence)
open Publication (form)
namespace Runs

private abbrev Ready (p : Program) (s : Bool) :=
  Control.LocalStrategy.Progress.Ready p.interface (Active p) (Term s)

private inductive StackAt (p : Program) (s : Bool) (root : String) :
    {m : String} → Stack Pattern String String Witness root m → Atom → Prop where
  | halt : StackAt p s root .nil (.symbol "halt")
  | push {outer inner : String} {k : Stack Pattern String String Witness root outer} {wire : Atom}
      (previous : StackAt p s root k wire) (active : Active p outer) (site : Sites.Site p)
      (f : Frame Pattern String String) (put : site.put = f.put)
      (resume : ∀ v, Term s v → Term s (f.put v) ∧ Ready p s outer (f.put v) (inspect p.interface outer (f.put v) f.rest)) :
      StackAt p s root (m := inner) (k.cons f) (site.saved outer f.rest wire)

private theorem StackAt.ground {p s root m k wire} (stack : StackAt p s root (m := m) k wire) : isGroundAtom wire = true := by
  induction stack with
  | halt => rfl
  | push _ _ site f _ _ ih => exact Sites.ground_saved site _ f.rest ih

private inductive At (p : Program) (s : Bool) (table : Set Atom) (root : String) (fuel : Nat) (hist : List Pattern) :
    Config Pattern String String Witness root → Prop where
  | eval {m t k wire} (stack : StackAt p s root (m := m) k wire) (active : Active p m) (typed : Term s t)
      (loaded : RootExecution.eval (str m) (publicObject t) wire (nat fuel) (log hist) ∈ table) :
      At p s table root fuel hist (.search (.eval t k))
  | ret {m v k wire} (stack : StackAt p s root (m := m) k wire) (typed : Term s v)
      (returned : NativeControl.ret (publicObject v) wire (nat fuel) (log hist) ∈ table) :
      At p s table root fuel hist (.search (.ret v k))
  | focus {m t e k wire} (stack : StackAt p s root (m := m) k wire) (active : Active p m) (typed : Term s e.2)
      (legal : e ∈ p.interface.roots t) (asked : request (str m) (publicObject t) wire (nat fuel) (log hist) ∈ table) :
      At p s table root fuel hist (.focus k (t,e,[]))
  | attempt {m t e k wire} (stack : StackAt p s root (m := m) k wire) (active : Active p m) (typed : Term s e.2)
      (legal : e ∈ p.interface.roots t) (asked : request (str m) (publicObject t) wire (nat fuel) (log hist) ∈ table) :
      At p s table root fuel hist (.attempt k (t,e,[]) e)

private theorem dispatch {p s text root m k wire t items fuel hist} (image : Frames.Inspected p (SestoftAgreement.names s) text)
    (law : SestoftAgreement.Laws p s) (seed : Finset Atom) (mode : Active p m) (typed : Term s t)
    (stack : StackAt p s root (m := m) k wire)
    (ready : Ready p s m t (inspect p.interface m t items))
    (current : work m t items wire fuel hist ∈ Table image.rows seed) :
    At p s (Table image.rows seed) root fuel hist
      (Configuration.dispatch k ((inspect p.interface m t items).decision m t)) := by
  generalize eq : inspect p.interface m t items = offer at ready ⊢
  have exposed := expose image law seed typed ((Control.LocalStrategy.inspect_iff ..).mp eq) wire stack.ground fuel hist current
  cases ready with
  | value valid => cases exposed with | returned done_ => exact .ret stack valid done_
  | root valid =>
    cases exposed with
    | requested frontier req => exact .focus stack mode valid (frontier ▸ List.mem_cons_self) req
  | @child _ sub x rest active valid resume =>
    cases exposed with
    | child site fromTerm fromChild fromPut issued =>
      have lookup := site.located
      rw [fromTerm,fromChild,fromPut] at lookup
      exact .eval (.push stack mode site ⟨x.put,rest⟩ fromPut
        (fun v well => ⟨(typed_field law typed lookup).2 v well,resume v well⟩)) active valid issued

/-- Raw observation of a charged word, with the historical register supplied
by the enclosing call. The next witness of a pending result names its redex. -/
def Observed (s : Bool) (table : Set Atom) (hist : List Pattern) (w : List Witness) (result : Control.LocalStrategy.Budget.Result Pattern Witness) : Prop :=
  ∃ past : List Pattern, w.mapM (recorded s) = some (past.map publicObject) ∧
    match result with
    | .answer v => doneRow (publicObject v) (log (past.reverse ++ hist)) ∈ table
    | .pending t e => recorded s e = some (publicObject t) ∧ form "w-pending" [publicObject t,log (past.reverse ++ hist)] ∈ table

private theorem Observed.cons {s table hist w result t e}
    (legal : recorded s e = some (publicObject t)) (tail : Observed s table (t :: hist) w result) :
    Observed s table hist (e :: w) result := by
  obtain ⟨terms,events,last⟩ := tail
  refine ⟨t :: terms,by simp [legal,events],?_⟩
  cases result <;> simpa [List.append_assoc] using last

private theorem run {reading text} (image : Frames.CheckedReading reading text) (seed : Finset Atom)
    {root fuel q w result} (path : Control.LocalStrategy.Budget.Run image.source.program.interface (root := root) fuel q w result) :
    ∀ hist, At image.source.program image.functionLast (Table image.installed.rows seed) root fuel hist q →
      Observed image.functionLast (Table image.installed.rows seed) hist w result := by
  let law := image.source.laws
  have total := SestoftAgreement.total law
  induction path with
  | stop terminal =>
    intro hist state
    cases terminal with
    | returned =>
      cases state with
      | ret stack _ held => cases stack; exact ⟨[],rfl,publish image.installed seed _ _ hist held⟩
    | pending =>
      cases state with
      | attempt stack _ _ legal req => exact ⟨[],rfl,SestoftAgreement.from_root law legal,budgetStop image.installed seed _ _ _ stack.ground hist req⟩
  | @step fuel q r w result edge enough _ ih =>
    intro hist state
    cases state with
    | eval stack active typed held =>
      obtain rfl := List.mem_singleton.mp edge
      exact ih hist (dispatch image.installed law seed active typed stack (total _ _ active typed)
        (entry image.installed law seed active typed _ stack.ground fuel hist held))
    | @ret m v k wire stack typed held =>
      cases stack with
      | halt => cases edge
      | @push outer inner k wire previous active site f put resume =>
        obtain rfl := List.mem_singleton.mp edge
        have back := unary ((Sites.Site.pop_iff image.installed site outer f.rest wire previous.ground fuel hist v _).mpr rfl) held
        have restored : work outer (f.put v) f.rest wire fuel hist ∈ Table image.installed.rows seed := by
          rw [←put]; exact back
        exact ih hist (dispatch image.installed law seed active (resume v typed).1 previous (resume v typed).2 restored)
    | focus stack active typed legal ask =>
      obtain rfl := List.mem_singleton.mp edge
      exact ih hist (.attempt stack active typed legal ask)
    | @attempt m t e k wire stack active typed legal ask =>
      obtain rfl := List.mem_singleton.mp edge
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        have next := contraction image seed m legal wire stack.ground fuel hist ask
        exact Observed.cons (SestoftAgreement.from_root law legal) (ih (t :: hist) (.eval stack active typed next))

/-- The complete checked program realizes every finite budget observation
from the public load, including an observation on a nonreturning run. -/
theorem loaded {m text} (image : Frames.CheckedReading m text) {t w fuel result}
    (typed : Term image.functionLast t) (path : Control.LocalStrategy.Budget.Run image.source.program.interface fuel
      (.search (.eval (kind := m.key) t .nil)) w result) :
    let start := eval (str m.key) (publicObject t) (.symbol "halt") (nat fuel) (.symbol "nil")
    Observed image.functionLast (Table image.installed.rows {start}) [] w result := by
  intro start
  let seed : Finset Atom := {start}
  have allowed : Active image.source.program m.key := ⟨m,rfl,image.source.availableKey⟩
  have first : start ∈ Table image.installed.rows seed := SetStoreClosure.seed_subset_closure _ _ (Finset.mem_singleton_self _)
  exact run image seed path [] (.eval .halt allowed typed first)

/-- The modeled scheduler publishes this observation after finitely many
physical rounds, even if other demands in the program remain live. -/
theorem budget_publication {m text} (image : Frames.CheckedReading m text) {t w fuel result}
    (typed : Term image.functionLast t) (path : Control.LocalStrategy.Budget.Run image.source.program.interface fuel
      (.search (.eval (kind := m.key) t .nil)) w result) :
    let start := eval (str m.key) (publicObject t) (.symbol "halt") (nat fuel) (.symbol "nil")
    ∃ events : List Atom, w.mapM (recorded image.functionLast) = some events ∧
      match result with
      | .answer v => ∃ j, doneRow (publicObject v) (PortRules.cells events.reverse) ∈ rounds (consequence (code := image.installed.rows)) {start} j
      | .pending red e => recorded image.functionLast e = some (publicObject red) ∧ ∃ j,
          form "w-pending" [publicObject red,PortRules.cells events.reverse] ∈ rounds (consequence (code := image.installed.rows)) {start} j := by
  intro start
  let seed : Finset Atom := {start}
  obtain ⟨terms,events,last⟩ := loaded image typed path
  refine ⟨_,events,?_⟩
  cases result with
  | answer v =>
    apply (SetExecution.finite_round_iff ..).mpr
    change doneRow _ _ ∈ Table image.installed.rows seed
    simpa [log,List.map_reverse] using last
  | pending t e =>
    obtain ⟨event,stopped⟩ := last
    refine ⟨event,(SetExecution.finite_round_iff ..).mpr ?_⟩
    change form "w-pending" _ ∈ Table image.installed.rows seed
    simpa [log,List.map_reverse] using stopped

end Runs

/-- A sufficiently budgeted finite derivation produces a raw done row
in a finite physical round, with its exact value and redex history. -/
theorem source_publishes {m text} (image : Frames.CheckedReading m text) {t v w}
    (typed : Term image.functionLast t) (source : Derives image.functionLast (witness image.functionLast) m t w v)
    (fuel : Nat) (enough : w.length ≤ fuel) :
    let start := eval (str m.key) (publicObject t) (.symbol "halt") (nat fuel) (.symbol "nil")
    ∃ events : List Atom, w.mapM (recorded image.functionLast) = some events ∧ ∃ j,
      doneRow (publicObject v) (PortRules.cells events.reverse) ∈ rounds (consequence (code := image.installed.rows)) {start} j :=
  Runs.budget_publication image typed ((SetExecution.budget_answer image typed ..).mpr ⟨source,enough⟩)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeControl
