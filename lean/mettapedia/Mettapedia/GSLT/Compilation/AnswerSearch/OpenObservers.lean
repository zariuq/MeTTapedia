module

public import Mettapedia.GSLT.Compilation.AnswerSearch.OpenAnswers
public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingAdequacy
public import Mettapedia.GSLT.Compilation.AnswerSearch.Observations

/-!
# Which open answers can be committed early?

The right test compares the models of the entire answer packet.
A determined display value alone does not determine the constraints
on the caller. Existence and exhaustion also make different demands.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.OpenAnswers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open EagerDFS
open UnifyingConstraintPresentation (presentation)
open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

def agrees (σ : Env) (b : Subst) : Bool :=
  (presentation b).all fun p => decide (Destination.read σ p.1 = Destination.read σ p.2)

theorem agrees_iff (σ : Env) (b : Subst) : agrees σ b = true ↔ Satisfies σ b := by
  simp [agrees,List.all_eq_true,Satisfies,Destination.Solves]

/-- Every solution of a later branch is covered by the first
symbolic solution. This condition permits arbitrary differences
among the tails. -/
def Dominates (answers : List Subst) : Prop :=
  ∀ σ b, b ∈ answers → Satisfies σ b → ∃ h, answers.head? = some h ∧ Satisfies σ h

private theorem filter_empty (σ : Env) (answers : List Subst) :
    answers.filter (agrees σ) = [] ↔ ∀ b ∈ answers, ¬ Satisfies σ b := by
  simp [List.filter_eq_nil_iff,agrees_iff]

theorem cut_iff (answers : List Subst) :
    (∀ σ, (answers.take 1).filter (agrees σ) = (answers.filter (agrees σ)).take 1) ↔
      Dominates answers := by
  cases answers with
  | nil => simp [Dominates]
  | cons h t =>
    constructor
    · intro same σ b mem solved
      refine ⟨h,rfl,?_⟩
      by_contra no
      have empty : ((h::t).filter (agrees σ)).take 1 = [] := by
        rw [← same]
        simp [agrees_iff,no]
      have absent : (h::t).filter (agrees σ) = [] := by
        cases e : (h::t).filter (agrees σ) with
        | nil => rfl
        | cons a xs => rw [e] at empty;cases empty
      exact (filter_empty σ _).mp absent b mem solved
    · intro control σ
      by_cases good : Satisfies σ h
      · simp [agrees_iff,good]
      · have absent : (h::t).filter (agrees σ) = [] := by
          apply (filter_empty ..).mpr
          intro b mem sat
          obtain ⟨_,eq,yes⟩ := control σ b mem sat
          cases eq
          exact good yes
        rw [absent]
        simp [agrees_iff,good]

/-- Negating an open call as a whole asks for lack of *every*
compatible assignment. It cannot certify failure for a particular
later assignment by observing one incompatible solution. -/
theorem absence_iff {Q : Type} {F : Q → Reading Q} {D : Definition (Q × Subst) Subst}
    (ok : Checked D F) {q : Q} {o : Order} {b : Subst} (valid : Unifying.Idempotent b)
    {answers : Multiset Subst} (done : (compile D).Returns o (q,b) answers) :
    answers = 0 ↔ ¬∃ σ, Satisfies σ b ∧ Proves F σ q := by
  constructor
  · rintro rfl ⟨σ,solved,holds⟩
    obtain ⟨_,mem,_⟩ := (models ok valid done σ).mp ⟨solved,holds⟩
    cases mem
  · intro absent
    by_contra nonempty
    obtain ⟨z,mem⟩ := Multiset.ne_zero_iff_exists_mem.mp nonempty
    have model := UnifyingConstraintPresentation.environment_models_presentation z
      (answer_valid ok valid done mem)
    exact absent ⟨_,(models ok valid done _).mpr ⟨z,mem,model⟩⟩

/-- For a completed written search, a cut keeps a representative
for every source model exactly if the first packet covers the rest.
This tests compatibility of callers, not the number of proofs. -/
theorem first_models_iff {Q : Type} {F : Q → Reading Q} {D : Definition (Q × Subst) Subst}
    (ok : Checked D F) {q : Q} {b : Subst} (valid : Unifying.Idempotent b)
    {answers : List Subst} (done : (compile D).runs .written (q,b) (.done answers)) :
    (∀ σ, Satisfies σ b ∧ Proves F σ q ↔
      ∃ chosen, Search.once ((compile D).runs .written (q,b)) (.done chosen) ∧
        ∃ z ∈ chosen, Satisfies σ z) ↔ Dominates answers := by
  have equivalent (σ : Env) := models ok valid (answers := ↑answers)
    (q := q) (o := .written) ⟨answers,done,rfl⟩ σ
  simp only [equivalent,Multiset.mem_coe,first_when_done _ _ done,exists_eq_left]
  cases answers with
  | nil => simp [Dominates]
  | cons z zs =>
    simp only [List.take_succ_cons,List.take_zero,List.mem_singleton,exists_eq_left]
    constructor
    · intro seen σ b mem solved
      exact ⟨z,rfl,(seen σ).mp ⟨b,mem,solved⟩⟩
    · intro coverage σ
      constructor
      · rintro ⟨a,mem,sat⟩
        obtain ⟨u,h,s⟩ := coverage σ a mem sat
        cases h
        exact s
      · exact fun sat => ⟨_,List.mem_cons_self,sat⟩

theorem free_first (more : List Subst) : Dominates ([] :: more) :=
  fun _ _ _ _ => ⟨[],rfl,by intro _ mem;cases mem⟩

namespace Controls

inductive Query where
  | pick (name : String)
  | shared
  | separate

def choose (name nameOfColor : String) : Branch Query :=
  constrain (.var name) (.symbol nameOfColor) (fun b => .give b)

def search : Definition (Query × Subst) Subst
  | (.pick x,b) => .alt (choose x "red" b) (.alt (choose x "red" b) (choose x "blue" b))
  | (.shared,b) => .use (.pick "x",b) (fun z => .use (.pick "x",z) .give)
  | (.separate,b) => .use (.pick "x",b) (fun z => .use (.pick "y",z) .give)

def color (name nameOfColor : String) : Reading Query :=
  fun σ _ => Destination.read σ (.var name) = Destination.read σ (.symbol nameOfColor) ∧ True

def system : Query → Reading Query
  | .pick x => fun σ M => color x "red" σ M ∨ color x "red" σ M ∨ color x "blue" σ M
  | .shared => fun _ M => M (.pick "x") ∧ M (.pick "x") ∧ True
  | .separate => fun _ M => M (.pick "x") ∧ M (.pick "y") ∧ True

theorem site (x c : String) : Shape (choose x c) (color x c) := .equation _ _ .accept

theorem checked : Checked search system := by
  intro q
  cases q with
  | pick x => exact .choice (site x "red") (.choice (site x "red") (site x "blue"))
  | shared => exact .invoke (Query.pick "x") (.invoke (Query.pick "x") .accept)
  | separate => exact .invoke (Query.pick "x") (.invoke (Query.pick "y") .accept)

def red : Subst := [("x",.symbol "red")]
def blue : Subst := [("x",.symbol "blue")]

theorem pick : (compile search).runs .written (.pick "x",[]) (.done [red,red,blue]) :=
  (end_iff ..).mpr ⟨1,rfl⟩

theorem shared : (compile search).runs .written (.shared,[]) (.done [red,red,red,red,blue]) :=
  (end_iff ..).mpr ⟨2,rfl⟩

def apart : List Subst :=
  [red,red,blue].flatMap fun b =>
    [("y",Atom.symbol "red")::b,("y",Atom.symbol "red")::b,("y",Atom.symbol "blue")::b]

theorem independent :
    (compile search).runs .written (.separate,[]) (.done apart) ∧ apart.length = 9 :=
  ⟨(end_iff ..).mpr ⟨2,rfl⟩,rfl⟩

theorem one_reading :
    ¬ InstanceOf [.var "x",.var "x"] [.symbol "red",.symbol "blue"] := by
  rintro ⟨_,eq⟩
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
  exact (by decide : "red" ≠ "blue") (Atom.symbol.inj (eq.1.symm.trans eq.2.1))

theorem later_answer_lost :
    ¬ Dominates [red,red,blue] := by
  intro dom
  have good : Unifying.Idempotent blue := by
    intro x v h
    simp [blue,Subst.lookup] at h
    obtain ⟨_,rfl⟩ := h
    intro _ mem
    cases mem
  have solved := UnifyingConstraintPresentation.environment_models_presentation blue good
  obtain ⟨h,head,seen⟩ := dom _ blue (by simp) solved
  obtain rfl : red = h := Option.some.inj head
  have impossible := seen _ (List.mem_cons_self (a := (Atom.var "x",Atom.symbol "red")) (l := []))
  rw [UnifyingConstraintPresentation.read_environment,
    UnifyingConstraintPresentation.read_environment] at impossible
  change Atom.symbol "blue" = Atom.symbol "red" at impossible
  exact (by decide : "blue" ≠ "red") (Atom.symbol.inj impossible)

end Controls
end Mettapedia.GSLT.Compilation.AnswerSearch.OpenAnswers
