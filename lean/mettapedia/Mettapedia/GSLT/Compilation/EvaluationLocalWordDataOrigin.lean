module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordBetaTransaction

/-! # Origin of the native plan and beta declarations

The full raw store contains the emitted initial declarations. A later
transfer cannot manufacture a different declaration, including when a
dynamic guard restores its continuation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.DataOrigin
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.OSLF.MeTTaIL Syntax
open Frames (substitute substitute_form)
open Publication (form Supported Cmd)
open SetExecution (rounds Firing consequence)
open PortRules (str)

def reserved : Atom → Bool
  | .expression (.symbol key :: _) => key == "w-plan" || key == "w-beta"
  | _ => false

private def protects (reads : List Atom) : Atom → Bool
  | a@(.var _) => Publication.continuation reads a
  | .expression (.symbol key :: _) => !(key == "w-plan" || key == "w-beta")
  | _ => false

private def protectedRule : Atom → Bool := fun a => match Publication.parse a with
  | some (.transfer _ reads out) | some (.apart _ reads out _ _) => protects reads out
  | _ => false

private theorem dynamic_free {a : Atom} (saved : Publication.dynamic a = true) : reserved a = false := by
  unfold Publication.dynamic at saved; split at saved <;> try contradiction
  obtain rfl | rfl := (by simpa using saved : _ = _ ∨ _ = _) <;> rfl

private theorem protected_output {xs out} (σ : String → Atom) {prior : Set Atom}
    (clean : ∀ a ∈ xs, Supported prior (substitute σ a)) (safe : protects xs out = true) :
    reserved (substitute σ out) = false := by
  unfold protects at safe; split at safe <;> try contradiction
  · exact dynamic_free (Publication.continued σ clean safe)
  · rename_i h args
    change reserved (substitute σ (form h args)) = false
    rw [substitute_form]
    simpa [reserved,form] using safe

theorem grounded (σ : String → Atom) (a : Atom) (closed : isGroundAtom a = true) : substitute σ a = a := by
  cases a with
  | var x => contradiction
  | symbol _ => simp
  | grounded v => simp [substitute]
  | expression xs =>
    rw [substitute]; congr 1
    apply List.ext_getElem (by simp)
    intro i _ good
    simp only [List.getElem_map,List.getElem_attach]
    apply grounded
    have parts : xs.all isGroundAtom = true := by
      change isGroundAtom.isGroundList xs = true at closed
      have same (ys : List Atom) : isGroundAtom.isGroundList ys = ys.all isGroundAtom := by
        induction ys with | nil => rfl | cons x ys ih => simp only [isGroundAtom.isGroundList,List.all_cons,ih]
      rwa [←same]
    exact List.all_eq_true.mp parts _ (List.getElem_mem good)
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem (List.getElem_mem good); simp_wf; omega

private theorem emitted {p : Program} {s : Bool} {code r} (built : Frames.completeProgram p (SestoftAgreement.names s) = some code)
    (member : r ∈ code) : r = Protocol.betaFact (SestoftAgreement.names s) ∨ r ∈ Inventory.expectedPlans p ∨ protectedRule r = true := by
  have guard : (Guest.Wire.rules (SestoftAgreement.names s)).any (fun rs => rs.all protectedRule) = true := by
    cases s <;> decide_cbv
  obtain ⟨guest,library,ok⟩ := (Option.any_eq_true ..).mp guard
  obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,library,bind,Option.bind,pure] using built)
  simp only [List.mem_append,List.mem_singleton] at member
  rcases member with (((((rfl | plan) | port) | admin) | rfl) | last)
  · exact .inl rfl
  · exact .inr (.inl plan)
  · obtain ⟨⟨g,i⟩,_,ops⟩ := List.mem_flatMap.mp port
    obtain ⟨j,_,actions⟩ := List.mem_flatMap.mp ops
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp actions
    apply Or.inr; apply Or.inr; cases a <;> rfl
  · exact .inr (.inr (List.all_eq_true.mp (show Protocol.rules.all protectedRule = true by decide_cbv) _ admin))
  · exact .inr (.inr (by cases s <;> rfl))
  · exact .inr (.inr (List.all_eq_true.mp ok _ last))

theorem origin {mode text} (image : Frames.CheckedReading mode text) (seed : Finset Atom)
    (licensed : ∀ a ∈ seed, Supported (seed : Set Atom) a) (k : Nat) :
    ∀ a ∈ rounds (consequence (code := image.installed.rows)) seed k, reserved a = true →
      a ∈ seed ∨ a = Protocol.betaFact (SestoftAgreement.names image.functionLast) ∨ a ∈ Inventory.expectedPlans image.source.program := by
  obtain ⟨code,built,_⟩ := (Frames.checkComplete_iff ..).mp image.installed.complete
  induction k with
  | zero => exact fun _ h _ => .inl h
  | succ k ih =>
    let prior := rounds (consequence (code := image.installed.rows)) seed k
    have clean : ∀ a ∈ prior, Supported prior a := by
      cases k with
      | zero => exact licensed
      | succ j => exact fun a h => Publication.supported_mono (fun _ held => Or.inl held) (Publication.next_supported image.installed.publication seed licensed j a h)
    rintro a (old | ⟨f,ready,made⟩) protected_
    · exact ih a old protected_
    obtain rfl : a = f.made := Finset.mem_singleton.mp made
    obtain ⟨r,inside,σ,eq⟩ := (image.installed.instances built f.command).mp f.present
    have instr := f.instruction
    rw [←eq] at instr
    rcases emitted built inside with rfl | plan | safe
    · let n := SestoftAgreement.names image.functionLast
      have out := (Publication.ground_ports (.beta [str n.application,str n.abstraction]) σ instr).2
      rw [out]; exact .inr (.inl (grounded σ _ (by simp [Cmd.output])))
    · obtain ⟨⟨m,c⟩,_,inside⟩ := List.mem_flatMap.mp plan
      obtain ⟨⟨h,items⟩,_,rfl⟩ := List.mem_map.mp inside
      have out := (Publication.ground_ports (.plan [str m,str h,Sites.word m items]) σ instr).2
      have fixed := grounded σ (form "w-plan" [str m,str h,Sites.word m items]) (by simp)
      rw [out]; exact .inr (.inr (fixed.symm ▸ plan))
    · unfold protectedRule at safe; split at safe <;> try contradiction
      all_goals
        rename_i parsed
        rw [Publication.parsed parsed] at instr
        obtain ⟨ins,out⟩ := Publication.ground_ports _ σ instr
        rw [out] at protected_
        have no := protected_output σ (prior := prior) (fun a h => clean _ (ready (by
          change substitute σ a ∈ f.reads.toFinset
          rw [ins]; exact List.mem_toFinset.mpr (List.mem_map_of_mem h)))) safe
        simp only [Cmd.output] at protected_
        rw [no] at protected_; contradiction

/-- The two names consulted by the negative root guard are those of the
checked beta declaration throughout an execution from a public load. -/
theorem live_beta {mode text} (image : Frames.CheckedReading mode text) (loaded : Pattern) (budget k : Nat) (app lam : Atom) :
    let start := RootExecution.eval (str mode.key) (Payload.publicObject loaded) (.symbol "halt") (Payload.nat budget) (.symbol "nil")
    form "w-beta" [app,lam] ∈ rounds (consequence (code := image.installed.rows)) {start} k →
      app = str "App" ∧ lam = str "Lam" := by
  intro start held
  have lic : ∀ a ∈ ({start} : Finset Atom), Supported (↑({start} : Finset Atom) : Set Atom) a := by
    intro a h; obtain rfl := Finset.mem_singleton.mp h; trivial
  rcases origin image {start} lic k _ held (by rfl) with seed | same | plan
  · have eq := Finset.mem_singleton.mp seed; simp [start,RootExecution.eval,form] at eq
  · change form "w-beta" [app,lam] = form "w-beta" [str "App",str "Lam"] at same
    simpa [form] using same
  · obtain ⟨entry,_,inside⟩ := List.mem_flatMap.mp plan
    obtain ⟨⟨h,items⟩,_,eq⟩ := List.mem_map.mp inside
    change form "w-plan" _ = form "w-beta" _ at eq
    simp [form] at eq

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.DataOrigin
