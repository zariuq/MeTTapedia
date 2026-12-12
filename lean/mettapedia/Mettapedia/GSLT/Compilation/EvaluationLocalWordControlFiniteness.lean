module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordDelivery

/-! # Finitely many raw control facts for a fixed guest allowance

The set store retains all earlier states. Each reachable control state has
at most one possible control successor across all rounds. An actual path
to a publication exists and the publication has no outgoing reader. Its
finite prefix therefore contains every reachable control state.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Control.Sestoft (Term)
open Control.LocalStrategy (inspect Offers Word)
open PortRules (str state)
open Payload (publicObject nat)
open Sites (log word)
open Publication (form isControl)
open SetExecution (rounds Firing consequence)
open RootExecution (request eval)
open NativeControl (ret doneRow)

variable {lib : ModuleProgram.Library} {doc : LanguageDef.ModuleSource.Document} {mode : Control.Sestoft.Reading}
variable {name text : String} {image : Frames.CheckedReading mode text}
variable (verified : Frames.verifyReading lib doc mode name text = .ok image)
variable {start : Pattern} {budget : Nat}

structure Reader (image : Frames.CheckedReading mode text) (start : Pattern) (budget : Nat) (q : Atom) where
  tick : Nat
  fire : Firing image.installed.rows
  enabled : Enabled image start budget tick fire
  matched : q ∈ fire.reads
  control : isControl fire.made = true

private def Functional (image : Frames.CheckedReading mode text) (start : Pattern) (budget : Nat) (q : Atom) :=
  ∀ a b : Reader image start budget q, a.fire.made = b.fire.made

private theorem fixed {q} {row : Atom} (eq : ∀ r : Reader image start budget q, r.fire.made = row) :
    Functional image start budget q := fun a b => (eq a).trans (eq b).symm

private theorem at_port (site : Sites.Site image.source.program) {act q out} (step : PortRules.Operates site.grammar site.slot act q out) :
    Functional image start budget q := fixed (fun r => ControlReaders.frame_output image site step r.fire r.matched)

include verified in
private theorem eval_unique {m t stack fuel hist} (typed : Term image.functionLast t) :
    Functional image start budget (eval (str m) (publicObject t) stack fuel hist) := by
  have ctor {h xs} (eq : t = Pattern.apply h xs) : Functional image start budget (eval (str m) (publicObject t) stack fuel hist) := by
    subst t; exact fixed (fun r => ControlReaders.entry_output verified _ _ r.tick m h xs stack fuel hist r.fire r.matched r.enabled)
  cases typed with
  | free x => exact fixed (fun r => ControlReaders.variable_entry image false (str m) (str x) stack fuel hist r.fire r.matched)
  | bound i => exact fixed (fun r => ControlReaders.variable_entry image true (str m) (nat i) stack fuel hist r.fire r.matched)
  | ok | abs | apply => exact ctor rfl

private theorem run_unique {m t ops stack fuel hist} (typed : Term image.functionLast t) (ctor : ∃ h xs, t = Pattern.apply h xs)
    (closed : Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom stack = true) (ready : Ready image.source.program image.functionLast m t ops) :
    Functional image start budget (state (str m) (publicObject t) (word m ops) stack (nat fuel) (log hist)) := by
  cases ops with
  | nil => exact fixed (fun r => ControlReaders.empty_output image _ _ _ _ _ r.fire r.matched)
  | cons op rest => cases op with
    | root =>
      cases typed with
      | free | bound => obtain ⟨_,_,eq⟩ := ctor; contradiction
      | ok => exact fixed (fun r => ControlReaders.other_root image _ _ _ _ _ _ "Ok" (by decide) r.fire r.matched)
      | abs label body => exact fixed (fun r => ControlReaders.other_root image _ _ _ _ _ _ "Lam" (by decide) r.fire r.matched)
      | @apply fn arg ft at_ =>
        have physical : publicObject (Control.Sestoft.app image.functionLast fn arg) =
            PortRules.object "App" (if image.functionLast then [publicObject arg,publicObject fn] else [publicObject fn,publicObject arg]) := by
          cases image.functionLast <;> simp [Control.Sestoft.app]
        rw [physical]
        exact fixed (fun r => ControlReaders.application_root image start budget r.tick _ _ _ _ _ _ _ r.fire r.matched r.enabled)
    | field key sub =>
      cases found : image.source.program.interface.locate t key with
      | none => unfold Ready at ready; rw [(Control.LocalStrategy.inspect_iff ..).mpr (Offers.missing found)] at ready; cases ready
      | some x =>
        obtain ⟨site,parent,fieldName,_,_⟩ := Sites.lambda_site image.source.laws typed found
        have step := site.pushes m (sub.getD m) rest stack fuel hist
        rw [parent,fieldName] at step
        exact at_port site step
    | guarded g key sub =>
      cases found : image.source.program.interface.locate t g.field with
      | none =>
        have miss : Control.LocalStrategy.test image.source.program.interface t g = none := by simp [Control.LocalStrategy.test,found]
        unfold Ready at ready; rw [(Control.LocalStrategy.inspect_iff ..).mpr (Offers.guardMissing miss)] at ready; cases ready
      | some x =>
        obtain ⟨site,parent,fieldName,_,_⟩ := Sites.lambda_site image.source.laws typed found
        have edge := ((site.guard_iff image.installed m key g.head sub g.positive rest stack closed fuel hist _).mpr rfl)
        have step := ((PortRules.installed_iff image.installed .guardField site.registered ..).mp edge).1
        rw [parent,fieldName] at step
        exact at_port site step

include verified in
private theorem unique_next {q} (okay : At image.source.program image.functionLast mode.key start budget q) :
    Functional image start budget q := by
  cases okay with
  | eval ctx mode typed trace => exact eval_unique verified typed
  | run ctx mode typed ctor ready trace => exact run_unique typed ctor ctx.ground ready
  | @ret m v k wire fuel hist ctx typed path =>
    cases ctx with
    | halt => exact fixed (fun r => ControlReaders.outer_return image _ _ _ r.fire r.matched)
    | @push outer sub k stack ctx t key x site put found rest active resume => exact at_port site (site.pops outer rest stack fuel hist v)
  | @request m t k wire fuel hist e v ctx active typed roots trace =>
    cases fuel with
    | zero => exact fixed (fun r => ControlReaders.request_output image start t budget r.tick m wire 0 hist r.fire r.matched r.enabled)
    | succ left =>
      apply fixed (row := eval (str m) (publicObject v) wire (nat left) (log (t :: hist)))
      intro r
      rcases ControlReaders.request_output image start t budget r.tick m wire (left+1) hist r.fire r.matched r.enabled
          with demand | ⟨a,u,legal,made⟩
      · have visible := r.control; rw [demand] at visible; contradiction
      · rw [roots] at legal
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp legal)
        exact made
  | test obj head pol on off next => exact fixed (fun r => ControlReaders.test_output image obj head (Guards.polarity pol) on off r.fire r.matched)
  | choice yes pol on off next => exact fixed (fun r => ControlReaders.choice_output image pol yes on off r.fire r.matched)
  | done => exact fun r _ => False.elim ((ControlReaders.terminal image r.fire _).1 r.matched)
  | pending => exact fun r _ => False.elim ((ControlReaders.terminal image r.fire _).2 r.matched)

def Edge (image : Frames.CheckedReading mode text) (start : Pattern) (budget : Nat) (a b : Atom) :=
  isControl a = true ∧ ∃ f : Reader image start budget a, b = f.fire.made

include verified in
/-- All successors of a reachable control fact agree. The participating
firings may have read different snapshots. -/
theorem control_deterministic {q a b} (well : Term image.functionLast start)
    (first : Edge image start budget q a) (other : Edge image start budget q b) : a = b := by
  obtain ⟨ctrl,one,rfl⟩ := first
  obtain ⟨_,two,rfl⟩ := other
  have live := one.enabled (List.mem_toFinset.mpr one.matched)
  exact unique_next verified (reachable verified well one.tick q live ctrl) one two

private theorem from_chain {j q w} (chain : Threads.Chain image.installed.rows
    (Threads.auxiliary image.installed.rows {startRow mode.key start budget}) 0 (startRow mode.key start budget) w j q) :
    Relation.ReflTransGen (Edge image start budget) (startRow mode.key start budget) q := by
  induction chain with
  | start => exact .refl
  | wait _ ih => exact ih
  | @fire _ j q previous f selected side control ih =>
    obtain ⟨active,here⟩ := previous.sound (Finset.mem_singleton_self _)
    have member := (List.mem_filter.mp (selected ▸ List.mem_singleton_self q)).1
    apply ih.tail
    refine ⟨active,⟨j,f,?_,member,control⟩,rfl⟩
    intro x h
    have read := List.mem_toFinset.mp (show x ∈ f.reads.toFinset from h)
    cases c : isControl x with
    | false => exact (side _ read c).2
    | true =>
      have chosen := List.mem_filter.mpr ⟨read,c⟩
      rw [selected] at chosen
      exact List.mem_singleton.mp chosen ▸ here

private theorem linked {j q} (ctrl : isControl q = true) (seen : q ∈ rounds (consequence (code := image.installed.rows))
    {startRow mode.key start budget} j) : Relation.ReflTransGen (Edge image start budget) (startRow mode.key start budget) q := by
  obtain ⟨_,seed,w,path⟩ := (Threads.round_iff image.installed _ j q).mp ⟨ctrl,seen⟩
  obtain rfl := Finset.mem_singleton.mp seed
  exact from_chain path

private theorem finite_path {α : Type} {R : α → α → Prop} (single : ∀ {x y z}, R x y → R x z → y = z)
    {x stop : α} (ended : ∀ z, ¬R stop z) (path : Relation.ReflTransGen R x stop) :
    {z | Relation.ReflTransGen R x z}.Finite := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    apply (Set.finite_singleton stop).subset
    intro a h; obtain eq | ⟨z,edge,_⟩ := h.cases_head
    · exact eq.symm
    · exact False.elim (ended z edge)
  | head edge _ ih =>
    apply (ih.insert _).subset
    intro a h; obtain eq | ⟨z,next,tail⟩ := h.cases_head
    · exact .inl eq.symm
    · obtain rfl := single edge next
      exact .inr tail

include verified in
/-- The complete set of control facts over all physical rounds is finite. -/
theorem finite_controls (well : Term image.functionLast start) (budget : Nat) :
    {q | isControl q = true ∧ ∃ j, q ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key start budget} j}.Finite := by
  obtain ⟨b,v,h,j,seen⟩ := native_delivers image well budget
  have ctrl : isControl (observation b v h) = true := by cases b <;> rfl
  have ended (z) : ¬Edge image start budget (observation b v h) z := by
    rintro ⟨_,r,_⟩
    cases b with
    | false => exact (ControlReaders.terminal image r.fire _).1 r.matched
    | true => exact (ControlReaders.terminal image r.fire _).2 r.matched
  apply (finite_path (R := Edge image start budget) (control_deterministic verified well) ended (linked ctrl seen)).subset
  rintro q ⟨active,n,reached⟩; exact linked active reached

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
