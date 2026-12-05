module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Stopping specialization before the first input observation

A program can read its language and its input adaptively. Specialization
drives only the prefix which reads the language; the residual is a program,
not the answer from some earlier input. Its input need not even exist when
that prefix is driven.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.PlanCapture

open ReadOnlyQuery
variable {S I V A : Type*}

structure Plan (S I V A : Type*) where
  prefixReads : Reads S V
  residual : Program (S ⊕ I) V A

def prepare (language : S → V) : Program (S ⊕ I) V A → Plan S I V A
  | .pure a => ⟨[], .pure a⟩
  | .read (.inr i) next => ⟨[], .read (.inr i) next⟩
  | .read (.inl s) next =>
    let tail := prepare language (next (language s))
    ⟨(s, language s) :: tail.prefixReads, tail.residual⟩

def Plan.resume (plan : Plan S I V A) (language : S → V) (capture : I → V) :
    Observation (S ⊕ I) V A :=
  let rest := run (Sum.elim language capture) plan.residual
  ⟨rest.answer, plan.prefixReads.map (fun (k,v) => (Sum.inl k, v)) ++ rest.reads⟩

theorem prepare_valid (language : S → V) (program : Program (S ⊕ I) V A) :
    Agrees language (prepare language program).prefixReads := by
  induction program with
  | pure a => simp [prepare, Agrees]
  | read key next ih =>
    cases key with
    | inr i => simp [prepare, Agrees]
    | inl s =>
      intro read member
      rcases List.mem_cons.mp member with rfl | later
      · rfl
      · exact ih (language s) read later

/-- Every new input is allowed. Only static reads already performed have
to agree. Later static reads, even those selected by the new input, are
performed at resumption. The complete ordered read trace is preserved. -/
theorem resume_eq_run (old current : S → V) (capture : I → V) (program : Program (S ⊕ I) V A)
    (valid : Agrees current (prepare old program).prefixReads) :
    (prepare old program).resume current capture = run (Sum.elim current capture) program := by
  induction program with
  | pure a => rfl
  | read key next ih =>
    cases key with
    | inr i => rfl
    | inl s =>
      have here : current s = old s := valid (s, old s) (by simp [prepare])
      have later := ih (old s) (fun read mem => valid read (List.mem_cons_of_mem _ mem))
      change (prepare old (next (old s))).resume current capture = _ at later
      have lift := congrArg (fun (obs : Observation (S ⊕ I) V A) =>
        Observation.mk obs.answer ((Sum.inl s, old s) :: obs.reads)) later
      simpa only [prepare, Plan.resume, run, Sum.elim_inl, here, List.map_cons, List.cons_append] using lift

def chooseInput : Program (Unit ⊕ Bool) Bool Bool :=
  .read (.inl ()) fun gate => if gate then .read (.inr false) .pure else .pure false

theorem same_plan_two_captures :
    let language := fun _ : Unit => true
    let plan := prepare language chooseInput
    (plan.resume language id).answer = false ∧
      (plan.resume language not).answer = true := ⟨rfl, rfl⟩

theorem caching_the_first_answer_is_not_resumption :
    let language := fun _ : Unit => true
    (run (Sum.elim language id) chooseInput).answer ≠
      ((prepare language chooseInput).resume language not).answer := by decide

#print axioms prepare_valid
#print axioms resume_eq_run
#print axioms same_plan_two_captures
#print axioms caching_the_first_answer_is_not_resumption

end Mettapedia.Machines.Specialization.PlanCapture
