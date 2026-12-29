module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ModedHorn

/-!
# Completed equation searches read back to authored Horn judgments

The source of the equivalence is the independent model over the
original constructor signature. A finite list indexes *occurrences*
of authored clauses. Even if two entries are equal they contribute
different branches. There is no assumption of a finite model or a
complete table of instances.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.ModedHorn

open Mettapedia.Logic.LP (Atom Subst)
open Mettapedia.GSLT.Parsing
open CanonicalHornModule
open CanonicalHornSemantics
open ModedRuleModule (CallRow BodyLiteral literalHolds)
open Hosting.Premises.CallReturn (Answers)

variable {L : Type} [DecidableEq L]

abbrev Table (L : Type) := L → ModedRuleModule.Clause (Signature L)

variable (facts : Set (Atom (Signature L))) [DecidablePred (· ∈ facts)] (table : Table L)

def rules : List L → Definition (Datum L) (Datum L)
  | [], _ => .fail
  | i :: is, q =>
    let row := table i
    .alt (lower facts row.head.output row.body row.head.input q) (rules is q)

theorem rules_positive (sites : List L) (q : Datum L) :
    Positive (rules facts table sites q) := by
  induction sites with
  | nil => exact .fail
  | cons _ _ ih => exact .alt (lower_positive ..) ih

def Safe (table : Table L) :=
  ∀ i, loadBody (table i).head.output (table i).head.input.freeVars (table i).body = true

theorem rules_iff (safe : Safe table) (sites : List L) (M : Answers (Datum L) (Datum L))
    (q a : Datum L) :
    holds M (rules facts table sites q) a ↔
      ∃ i ∈ sites, ∃ θ : Subst (Signature L),
        (∀ l ∈ (table i).body, literalHolds facts (model M) θ l) ∧
        (table i).head.instantiate θ = (q,a) := by
  induction sites with
  | nil => simp [rules,holds]
  | cons i is ih =>
    rw [rules,holds,lower_iff _ _ _ _ _ _ _ (safe i),ih]
    constructor
    · rintro (⟨θ,h,all,e⟩ | ⟨j,m,θ,all,e⟩)
      · exact ⟨i,.head _,θ,all,Prod.ext h e⟩
      · exact ⟨j,.tail _ m,θ,all,e⟩
    · rintro ⟨j,m,θ,all,e⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact Or.inl ⟨θ,congrArg Prod.fst e,all,congrArg Prod.snd e⟩
      · exact Or.inr ⟨j,m,θ,all,e⟩

theorem least_iff (safe : Safe table) {sites : List L} (cover : ∀ i, i ∈ sites)
    (q a : Datum L) :
    supported (rules facts table sites) q a ↔ ModedRuleModule.Least table facts (q,a) := by
  constructor
  · intro proof M closed
    let A : Answers (Datum L) (Datum L) := fun x y => (x,y) ∈ M
    have le : supported (rules facts table sites) ≤ A := by
      apply supported_le
      intro x y g
      obtain ⟨i,_,θ,all,eq⟩ := (rules_iff facts table safe sites A x y).mp g
      change (x,y) ∈ M
      rw [← eq]
      exact closed i θ all
    exact le q a proof
  · intro least
    apply least (model (supported (rules facts table sites)))
    intro i θ premises
    apply realizes
    exact (rules_iff facts table safe sites _ _ _).mpr ⟨i,cover i,θ,premises,rfl⟩

open DeclaredHornReading (Label emitted emitted_at)

variable {p : HornCertificate.Program} {modes : Modes}
    {out : List (ModedRuleModule.Clause (Signature (Label p)))}

def definition (ok : compileProgram? modes p = some out)
    (provider : Set (Atom (Signature (Label p)))) [DecidablePred (· ∈ provider)] :
    Definition (Datum (Label p)) (Datum (Label p)) :=
  rules provider (emitted ok) (List.finRange p.length)

/-- Every returned tuple of an admitted canonical program, and only
such a tuple, satisfies the original source judgment. The compiler's
existing mode check supplies the entire bound-variable obligation. -/
theorem authored_iff (ok : compileProgram? modes p = some out)
    (ext : Set RawAtom) [DecidablePred (· ∈ (wrapAtom (Labels := Label p) '' ext))]
    (q : RawAtom) (row : CallRow (Signature (Label p)))
    (mode : lowerAtom? modes q = some (.intensional row))
    {o : Order} {b : Multiset (Datum (Label p))}
    (done : (compile (definition ok (wrapAtom '' ext))).Returns o row.input b) :
    row.output ∈ b ↔ SourceLeast (rolesOf modes) (fun i : Label p => p[i.val]) ext q := by
  have safe : Safe (emitted ok) := fun i => (compileRule?_components (emitted_at ok i)).2.2
  let facts : Set (Atom (Signature (Label p))) := wrapAtom '' ext
  have pos := rules_positive facts (emitted ok) (List.finRange p.length)
  refine (answers_iff pos done row.output).trans ?_
  exact (least_iff facts _ safe (sites := List.finRange p.length) (by simp)
    row.input row.output).trans (least_iff_source modes (fun i : Label p => p[i.val])
      _ (emitted_at ok) ext q row mode)

end Mettapedia.GSLT.Compilation.AnswerSearch.ModedHorn
