module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordReadbackRun

/-! # Reconstructing the source path of every reachable native control row

The induction ranges over physical store rounds, including concurrent
activations and replies retained from earlier requests. The single control
read gives the source prefix to extend. Intermediate tests and choices
select the justified continuation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Control.LocalStrategy (inspect Word)
open Control.LocalStrategy.Cursor (Saved)
open SestoftAgreement (Active)
open Control.Sestoft (Term)
open Payload (publicObject nat)
open PortRules (str state)
open Sites (log word)
open Publication (form isControl)
open RootExecution (request eval)
open SetExecution (rounds Firing consequence)
open NativeControl (ret doneRow)

variable {lib : ModuleProgram.Library} {doc : LanguageDef.ModuleSource.Document} {mode : Control.Sestoft.Reading}
variable {name text : String} {image : Frames.CheckedReading mode text}
variable (verified : Frames.verifyReading lib doc mode name text = .ok image)
variable {start : Pattern} {budget : Nat} {m : String} {t : Pattern} {k : Saved image.source.program.interface mode.key m}
variable {stack : Atom} {fuel : Nat} {hist : List Pattern}

include verified

private theorem from_eval (ctx : Stack image.source.program image.functionLast mode.key k stack)
    (active : Active image.source.program m) (typed : Term image.functionLast t)
    (trace : Trace image.source.program mode.key start budget (.eval t k) fuel hist)
    (j : Nat) (f : Firing image.installed.rows) (enabled : Enabled image start budget j f)
    (hit : eval (str m) (publicObject t) stack (nat fuel) (log hist) ∈ f.reads) :
    At image.source.program image.functionLast mode.key start budget f.made := by
  have full := SestoftAgreement.total image.source.laws _ _ active typed
  have constructor {h xs} (head : t = Pattern.apply h xs) : At image.source.program image.functionLast mode.key start budget f.made := by
    subst t
    rw [ControlReaders.entry_output verified start budget j m h xs stack (nat fuel) (log hist) f hit enabled]
    exact .run ctx active typed ⟨_,_,rfl⟩ full (trace.silent (.enter k))
  obtain ⟨reading,rfl,yes⟩ := active
  have variableCase (bound : Bool) (x : Atom) (code : publicObject t = form (if bound then "bv" else "fv") [x])
      (ops : image.source.program.interface.word reading.key t = [.root]) (empty : image.source.program.interface.roots t = []) :
      At image.source.program image.functionLast mode.key start budget f.made := by
    have fast := ControlReaders.variable_entry image bound (str reading.key) x stack (nat fuel) (log hist) f (code ▸ hit)
    rw [←code] at fast
    rw [fast]; apply At.ret ctx typed
    have afterEnter := trace.silent (.enter k)
    rw [ops] at afterEnter
    exact (afterEnter.silent (.miss k [] empty rfl)).silent (.finish k (image.source.laws.accepts yes t))
  cases typed with
  | free x => exact variableCase false (str x) rfl rfl (by rw [image.source.laws.scan]; rfl)
  | bound i => exact variableCase true (nat i) rfl rfl (by rw [image.source.laws.scan]; rfl)
  | ok | abs | apply => exact constructor rfl

theorem advance {q} (at_ : At image.source.program image.functionLast mode.key start budget q)
    (j : Nat) (f : Firing image.installed.rows) (ready : Enabled image start budget j f)
    (hit : q ∈ f.reads) (visible : isControl f.made = true) :
    At image.source.program image.functionLast mode.key start budget f.made := by
  cases at_ with
  | eval ctx active typed trace => exact from_eval verified ctx active typed trace j f ready hit
  | run ctx active typed ctor ok trace => exact from_run image ctx active typed ctor _ ok trace j f ready hit
  | @ret m v k wire fuel hist ctx typed path =>
    cases ctx with
    | halt =>
      rw [ControlReaders.outer_return image _ _ _ f hit]
      exact .done path
    | @push outer sub k stack ctx t key x site put found rest active resume =>
      rw [ControlReaders.frame_output image site (site.pops outer rest stack fuel hist v) f hit,put]
      have ctor : ∃ h xs, x.put v = Pattern.apply h xs := ⟨_,_,by rw [←put]; rfl⟩
      exact .run ctx active (resume v typed).1 ctor (resume v typed).2 (path.silent (.pop k rest found _ v))
  | @request m t k wire fuel hist e v ctx active typed roots trace =>
    have out := ControlReaders.request_output image start t budget j m wire fuel hist f hit ready
    cases fuel with
    | zero =>
      rw [out]; exact .pending roots trace
    | succ left =>
      rcases out with demand | ⟨w,u,atRoot,made⟩
      · rw [demand] at visible; contradiction
      · rw [roots] at atRoot
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp atRoot)
        rw [made]; apply At.eval ctx active typed
        exact trace.charge (.commit k (roots ▸ List.mem_cons_self))
  | test obj head pol on off next =>
    rw [ControlReaders.test_output image obj head (Guards.polarity pol) on off f hit]
    exact .choice (obj.hit head) pol on off next
  | choice yes pol on off next =>
    rw [ControlReaders.choice_output image pol yes on off f hit]; exact next
  | done => exact False.elim ((ControlReaders.terminal image f _).1 hit)
  | pending => exact False.elim ((ControlReaders.terminal image f _).2 hit)

/-- Every reachable control fact from the public input has a metered
source interpretation. -/
theorem reachable (typed : Term image.functionLast start) (round : Nat) :
    ∀ q ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key start budget} round,
      isControl q = true → At image.source.program image.functionLast mode.key start budget q := by
  induction round with
  | zero =>
    intro q initial _
    obtain rfl := Finset.mem_singleton.mp initial
    exact .eval .halt ⟨mode,rfl,image.source.availableKey⟩ typed ⟨[],.nil⟩
  | succ j ih =>
    rintro q (old | ⟨f,ready,made⟩) control
    · exact ih q old control
    obtain rfl := Finset.mem_singleton.mp made
    obtain ⟨pred,read⟩ := Threads.one_read image.installed f control
    have predecessor := List.mem_filter.mp (read ▸ List.mem_singleton_self pred)
    exact advance verified (ih pred (ready (List.mem_toFinset.mpr predecessor.1)) predecessor.2) j f ready predecessor.1 control

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
