module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedRuns
public import Mettapedia.GSLT.Compilation.AnswerSearch.Determination
public import Mettapedia.GSLT.Compilation.AnswerSearch.OpenObservers

/-!
# Negative guards on open answer packets

A guard can be executed on a residual substitution exactly when it
makes the same decision in every compatible instance. For a structural
operand this reduces to invariance of the guard under further substitution
of the resolved term. Fixing every field is sufficient. Fixing only the
outer constructor already suffices for a variable test.

An open negative query has a second issue. A completed empty search
means there is no compatible witness at all. Failure at a particular
future assignment has that meaning exactly when the negative test is
uniform over the packet.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stratified

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst isGroundAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open EagerDFS
open Unifying (Idempotent resolve unify)
open UnifyingConstraintPresentation (environment read_environment read_expression
  environment_models_presentation absorbs_of_solves successful_models_iff)
open OpenAnswers

namespace Guard

def Uniform (b : Subst) (test : Env → Prop) : Prop :=
  ∀ σ τ, Satisfies σ b → Satisfies τ b → (test σ ↔ test τ)

def Invariant (test : Atom → Prop) (a : Atom) : Prop :=
  ∀ τ : Env, test a ↔ test (Destination.read τ a)

variable {a : Atom} {b b' : Subst} {g : Atom → Prop} {test : Env → Prop}

theorem Uniform.negate (stable : Uniform b test) : Uniform b (fun σ => ¬ test σ) :=
  fun σ τ s t => not_congr (stable σ τ s t)

theorem Uniform.refine (stable : Uniform b test) {x y : Atom}
    (valid : Idempotent b) (next : unify b x y = .ok b') : Uniform b' test :=
  fun σ τ s t => stable σ τ ((successful_models_iff _ _ _ _ _ valid next σ).mp s).1
    ((successful_models_iff _ _ _ _ _ valid next τ).mp t).1

theorem Uniform.of_determined (fixed : Determined b a) (g : Atom → Prop) :
    Uniform b (fun σ => g (Destination.read σ a)) :=
  fun σ τ s t => iff_of_eq (congrArg g (fixed σ τ s t))

/-- The residual environment itself is a compatible instance, and
every refinement of it is also compatible. -/
theorem uniform_iff (valid : Idempotent b) (g : Atom → Prop) (a : Atom) :
    Uniform b (fun σ => g (Destination.read σ a)) ↔ Invariant g (resolve b a) := by
  constructor
  · intro h τ
    have root : Satisfies (environment b) b := environment_models_presentation b valid
    have both := h _ _ root (root.after τ)
    simpa only [read_after,read_environment] using both
  · intro h σ τ s t
    dsimp only
    rw [← absorbs_of_solves σ b s a,← absorbs_of_solves τ b t a]
    exact (h σ).symm.trans (h τ)

theorem exact_iff (valid : Idempotent b) (g : Atom → Prop) (a : Atom) :
    (∀ σ, Satisfies σ b → (g (resolve b a) ↔ g (Destination.read σ a))) ↔
      Invariant g (resolve b a) := by
  rw [← uniform_iff valid]
  constructor
  · intro h σ τ s t
    exact (h σ s).symm.trans (h τ t)
  · intro h σ s
    have root : Satisfies (environment b) b := environment_models_presentation b valid
    simpa only [read_environment] using h _ _ root s

theorem every_guard (valid : Idempotent b) (a : Atom) :
    (∀ g : Atom → Prop, Invariant g (resolve b a)) ↔ isGroundAtom (resolve b a) = true := by
  rw [← determined_iff valid]
  constructor
  · intro h σ τ s t
    exact ((uniform_iff valid _ a).mpr (h (fun y => Destination.read σ a = y)) σ τ s t).mp rfl
  · intro fixed g
    exact (uniform_iff valid _ _).mp (.of_determined fixed g)

variable {Q : Type} {F : Q → Reading Q} {D : Definition (Q × Subst) Subst}

/-- The exact condition for interchanging negation and specialization
of a completed positive query. -/
theorem open_absence_iff (ok : Checked D F) {q : Q} {o : Order}
    (valid : Idempotent b) {answers : Multiset Subst}
    (done : (compile D).Returns o (q,b) answers) :
    (∀ σ, Satisfies σ b → (answers = 0 ↔ ¬ Proves F σ q)) ↔
      Uniform b (fun σ => ¬ Proves F σ q) := by
  constructor
  · intro h σ τ s t
    exact (h σ s).symm.trans (h τ t)
  · intro h σ s
    rw [absence_iff ok valid done]
    constructor
    · exact fun none yes => none ⟨σ,s,yes⟩
    · rintro no ⟨τ,t,yes⟩
      exact (h σ τ s t).mp no yes

/-- A positive unification program cannot lose a successful assignment
merely because its remaining parameters were instantiated. -/
theorem positive_after (ok : Checked D F) {σ : Env} {q : Q}
    (yes : Proves F σ q) (τ : Env) :
    Proves F (Mettapedia.Logic.LP.Subst.comp τ σ) q := by
  have empty : Idempotent [] := by intro x a h; cases h
  obtain ⟨z,trace,_,solved⟩ := ok.complete yes empty (by intro x h; cases h)
  intro M closed
  exact ((ok.sound _ M closed _ _ trace empty).2 (solved.after τ)).2

/-! ## The HE variable guard -/

def heIsVar (a : Atom) : Prop := a.isVariable = true

theorem variable_iff (a : Atom) : Invariant heIsVar a ↔ a.isVariable = false := by
  cases a with
  | var x =>
    constructor
    · intro h
      have impossible := (h (assign "fixed")).mp rfl
      simp [heIsVar,Destination.read,Destination.encode,Destination.decode,assign,Atom.isVariable] at impossible
    · intro h
      cases h
  | symbol _ | grounded _ =>
    exact ⟨fun _ => rfl,fun _ _ => by rw [read_ground _ _ rfl]⟩
  | expression xs =>
    exact ⟨fun _ => rfl,fun _ σ => by rw [read_expression]; exact Iff.rfl⟩

theorem not_variable_iff (a : Atom) :
    Invariant (fun t => ¬ heIsVar t) a ↔ a.isVariable = false := by
  rw [← variable_iff]
  constructor
  · intro h τ
    exact not_iff_not.mp (h τ)
  · intro h τ
    exact not_congr (h τ)

theorem he_exact (valid : Idempotent b) (a : Atom) :
    (∀ σ, Satisfies σ b → (¬ heIsVar (resolve b a) ↔ ¬ heIsVar (Destination.read σ a))) ↔
      (resolve b a).isVariable = false :=
  (exact_iff valid _ a).trans (not_variable_iff _)

theorem open_inside_expression (x : String) :
    Invariant (fun t => ¬ heIsVar t) (.expression [.var x]) ∧
    isGroundAtom (.expression [.var x]) = false :=
  ⟨(not_variable_iff _).mpr rfl,rfl⟩

theorem variable_not_positive (ok : Checked D F) (q : Q) (x : String) :
    ¬ ∀ σ, Proves F σ q ↔ heIsVar (Destination.read σ (.var x)) := by
  intro describes
  have idRead : Destination.read (environment []) (.var x) = .var x := by
    rw [read_environment]
    rfl
  have yes := (describes (environment [])).mpr (by rw [idRead];rfl)
  have impossible := (describes _).mp (positive_after ok yes (assign "fixed"))
  rw [read_after,idRead] at impossible
  simp [heIsVar,Destination.read,Destination.encode,Destination.decode,assign,Atom.isVariable] at impossible

/-! ## The head classification in QuietCallsOf -/

/-- The direct-word clause and the alternative supplied by the
missing-operand judgment. -/
def word (w : Atom) : Atom := .expression [.symbol "Lit",w]

def Direct (missing : Atom → Prop) (h : Atom) := (∃ w, h = word w) ∨ missing h

def Quiet (missing : Atom → Prop) (h : Atom) := ¬ Direct missing h

theorem literal_direct (missing : Atom → Prop) (w : Atom) :
    Invariant (fun h => ¬ Quiet missing h) (word w) := by
  intro σ
  have eq : Destination.read σ (word w) = word (Destination.read σ w) := by
    rw [word,read_expression,List.map_cons,List.map_cons,List.map_nil,
      read_ground σ (.symbol "Lit") rfl]
    rfl
  rw [eq]
  exact ⟨fun _ no => no (.inl ⟨_,rfl⟩),fun _ no => no (.inl ⟨_,rfl⟩)⟩

/-- A bare variable with no missing-operand certificate may become
a literal word. The classification therefore cannot be frozen. -/
theorem variable_not_quiet (missing : Atom → Prop) (x : String)
    (openHead : ¬missing (.var x)) :
    ¬ Invariant (fun h => ¬ Quiet missing h) (.var x) := by
  intro stable
  have quiet : Quiet missing (.var x) := by
    rintro (⟨w,eq⟩|yes)
    · cases eq
    · exact openHead yes
  let w := word (.symbol "f")
  let σ : Env := fun _ => Destination.encode w
  have eq : Destination.read σ (.var x) = w := by
    simp [Destination.read,Destination.encode,σ,Mettapedia.Logic.LP.Subst.applyTerm]
  have next : ¬ Quiet missing (Destination.read σ (.var x)) := by
    rw [eq]
    exact fun no => no (.inl ⟨_,rfl⟩)
  exact ((stable σ).mpr next) quiet

end Guard

end Mettapedia.GSLT.Compilation.AnswerSearch.Stratified
