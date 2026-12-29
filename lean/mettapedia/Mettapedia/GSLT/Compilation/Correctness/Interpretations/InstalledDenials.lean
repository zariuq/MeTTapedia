module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.AskedNames
public import Mettapedia.GSLT.Compilation.Correctness.Observations.StepsWithNot

/-!
# Meaning of the negative premises of an installed program

The finite dependency test of the source reader sees every name that can
be asked under substitution. In particular this holds when a test of a
collection opens its body at many different places. The test excludes
cycles through a negative premise in the compiled system.

Every installation therefore has a unique meaning. The denial of a
judgment holds exactly in the absence of an answer in the same context
when that denial is not itself assumed. If the signature contains no
denials this is the ordinary derivability relation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open DependentJudgments
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion (PremiseForm Query)

namespace Name

variable {ds : Signature} {m n : Nat}

theorem substitute (p : Motion.Goal ds m) (σ : Assignment m n) :
    goal (p.atSub σ) = goal p := by cases p <;> rfl

theorem compare (p : Motion.Goal ds m) (σ : Assignment m n) :
    goal (Motion.Guard.instanceAt σ p) = goal p := by cases p <;> rfl

/-- Each child produced by a premise asks a name mentioned in its
finite description, even with repeated or nested collection tests. -/
theorem asked_at (form : PremiseForm ds m) (j : Nat) (σ : Assignment m n) (Γ : Context n)
    (hs : List (Call ds n)) (q : Motion.Sequent ds)
    (mem : q ∈ (form.branchAt j σ Γ hs).children) : goal q.goal ∈ requested form := by
  induction form generalizing n j with
  | empty => contradiction
  | both p q' ih ik =>
    simp only [PremiseForm.branchAt,Motion.together,Motion.Tasks.all,List.map_cons,List.map_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at mem
    exact List.mem_append.mpr (mem.imp (ih j σ Γ hs) (ik j σ Γ hs))
  | goal g =>
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_singleton.mpr (compare g σ)
  | fresh a p ih => exact ih j (liftSub σ) (Γ.snoc (subst σ a)) (hs.map Call.weaken) mem
  | assuming h p ih => exact ih j σ Γ (h.atSub σ :: hs) mem
  | entry a ys p ih =>
    rw [PremiseForm.branchAt] at mem
    unfold Motion.entry at mem
    dsimp only at mem
    split at mem
    · rename_i v _
      exact ih j (Fin.cases v σ) Γ hs mem
    · contradiction
  | each k a xs p ih =>
    rw [PremiseForm.branchAt] at mem
    unfold Motion.eachApplied Motion.visit at mem
    dsimp only at mem
    split at mem
    · split at mem
      · simp only [Motion.members,Motion.Tasks.all,List.flatMap_map,List.mem_flatMap] at mem
        obtain ⟨v,_,child⟩ := mem
        exact ih v.2 (Fin.cases v.1 σ) Γ hs child
      · contradiction
    · contradiction

end Name

namespace Program

variable {P : Program} {table : List (Denial P.root.judgments)}

theorem name_goal (q : Query P.root) : P.name q = Name.goal q.goal := by
  obtain ⟨_,_,_,g⟩ := q
  cases g <;> rfl

theorem declared_edge {one other} (used : P.Declares one other) :
    (one, other) ∈ Name.rules P.root := by
  obtain ⟨i, n, Γ, hs, σ, rfl, q, mem, rfl⟩ := used
  rw [name_goal, name_goal]
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨Name.goal q.goal,?_,?_⟩⟩
  · have found := Option.some_get (Motion.rootForm_isSome P.root i)
    change q ∈ ((P.root.atIndex i).premises σ Γ hs).children at mem
    rw [Motion.rootForm_branch found.symm] at mem
    exact Name.asked_at _ 0 σ Γ hs q mem
  · exact Prod.ext (Name.substitute _ σ).symm rfl

theorem written_edge {one other} (asked : P.LeadsTo table one other) :
    (one,other) ∈ Name.dependencies P.root (P.services.map Service.name) table := by
  unfold Name.dependencies
  rcases asked with clause | ⟨rfl,s,mem,j,rfl,named⟩ | ⟨d,mem,rfl,rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (declared_edge clause))
  · exact List.mem_append_left _ (List.mem_append_right _ <| List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _, List.contains_iff_mem.mpr
        (List.mem_map.mpr ⟨s,mem,named.symm⟩)⟩, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map_of_mem mem)

/-- Which signatures were read, what is allowed to supply them, and
which dependencies were checked. -/
structure CheckedDenials (P : Program) (table : List (Denial P.root.judgments)) : Prop where
  covered : ∀ i ∈ Denial.indices P.root.judgments, ∃ d ∈ table, d.denial = i
  agrees : ∀ d ∈ table, d.Matches
  separate : ∀ d ∈ table, independentDenial P.root (P.services.map Service.name) d
  noCircle : ∀ d ∈ table, ¬ Relation.ReflTransGen (P.LeadsTo table) (.judgment d.judgment) (.judgment d.denial)

theorem checked_denials (read : P.readDenials = .ok table) : P.CheckedDenials table := by
  let ds := P.root.judgments
  let js := Denial.indices ds
  let rows := js.filterMap (Denial.atIndex ds)
  let names := P.services.map Service.name
  let edges := Name.dependencies P.root names rows
  unfold readDenials checkDenials at read
  dsimp only at read
  split at read
  case isFalse => contradiction
  rename_i full
  split at read
  case isFalse => contradiction
  rename_i separate
  have result : table = rows ∧
      rows.all (fun d => Name.separate edges (.judgment d.judgment) (.judgment d.denial)) := by
    split at read
    · rename_i empty
      have same : rows = [] := List.isEmpty_iff.mp empty
      cases read
      rw [same]
      exact ⟨rfl,rfl⟩
    · split at read
      · exact ⟨(Except.ok.inj read).symm, by assumption⟩
      · contradiction
  obtain ⟨rfl,acyclic⟩ := result
  refine ⟨?_,?_,List.all_eq_true.mp separate,?_⟩
  · intro i mem
    obtain ⟨d, recorded⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp full i mem)
    exact ⟨d,List.mem_filterMap.mpr ⟨i,mem,recorded⟩,(Denial.atIndex_ok recorded).1⟩
  · intro d mem
    obtain ⟨_,_,read⟩ := List.mem_filterMap.mp mem
    exact (Denial.atIndex_ok read).2
  · intro d mem
    exact fun returnPath => Name.separate_iff.mp (List.all_eq_true.mp acyclic d mem)
      (Relation.ReflTransGen.mono (fun _ _ => written_edge) _ _ returnPath)

theorem CheckedDenials.denial_iff (checked : P.CheckedDenials table) {holds : Set P.Claim}
    (meaning : (P.negations table).theory.Meaning holds)
    {d : Denial P.root.judgments} (listed : d ∈ table)
    {n : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {asked : Assignment (P.root.judgments.get d.denial).count n}
    (unassumed : ∀ q ∈ hs, q.index ≠ d.denial)
    {x : P.Claim} (form : x.val = ⟨n, Γ, hs, .judgment ⟨d.denial, asked⟩⟩) :
    x ∈ holds ↔ ∀ y ∈ (P.negations table).denied x, y ∉ holds := by
  obtain ⟨services,rules⟩ := Bool.and_eq_true_iff.mp (checked.separate d listed)
  refine Program.denial_iff meaning listed ?_ ?_ unassumed form
  · intro i c result eq
    have forbidden := List.all_eq_true.mp rules i (List.mem_finRange _)
    rw [result] at forbidden
    simp [Name.goal,eq] at forbidden
  · intro s hs equal
    have mem := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := Service.name) hs)
    rw [equal,mem] at services
    contradiction

theorem refusal_of_circle {d : Denial P.root.judgments}
    (negative : d ∈ table)
    (cycle : Relation.ReflTransGen (P.LeadsTo table) (.judgment d.judgment) (.judgment d.denial)) :
    P.readDenials ≠ .ok table :=
  fun ok => (checked_denials ok).noCircle d negative cycle

end Program

namespace Installation

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)

variable (A : Installation)

/-- Every way to install the presentation checks the same table. -/
def denials : List (Denial A.program.root.judgments) :=
  A.program.readDenials.toOption.get (A.program.validLayout_iff.mp A.layout).2.2.2.1

theorem read_denials : A.program.readDenials = .ok A.denials := by
  have seen := Option.some_get (A.program.validLayout_iff.mp A.layout).2.2.2.1
  change some A.denials = A.program.readDenials.toOption at seen
  cases h : A.program.readDenials <;> rw [h] at seen <;> cases seen
  rfl

theorem checked_denials : A.program.CheckedDenials A.denials :=
  Program.checked_denials A.read_denials

/-- No assumption about a stratification or the choice of a meaning
is needed from the caller. -/
theorem unique_meaning : ∃! holds, (A.program.negations A.denials).theory.Meaning holds :=
  Program.existsUnique_of_written A.denials A.checked_denials.noCircle

theorem ordinary_meaning (no : Denial.indices A.program.root.judgments = [])
    {holds : Set A.program.Claim} (meaning : (A.program.negations A.denials).theory.Meaning holds) :
    holds = {q | A.program.closed q} := by
  have same := Except.ok.inj (A.read_denials.symm.trans (A.program.without_denials no))
  exact A.unique_meaning.unique meaning (by rw [same]; exact A.program.meaning_nil)

/-- All five observation types use the meaning determined by this
source. Execution uses only finitely many of the valid denials. -/
theorem observations_with_not {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : G) :
    let M := A.program.negations A.denials
    ∃ holds, M.theory.Meaning holds ∧
      ∀ (test : Test) (x y : A.program.State), test.holds (A.program.dynamics (· ∈ holds)) x y ↔
        test.holds (A.program.dynamics (A.program.provedFrom X o prior (M.lacking holds))) x y := by
  obtain ⟨holds,meaning,_⟩ := A.unique_meaning
  exact ⟨holds,meaning,A.program.observed_with_not X o prior _ meaning⟩

#print axioms checked_denials
#print axioms unique_meaning
#print axioms ordinary_meaning
#print axioms observations_with_not
#print axioms Program.CheckedDenials.denial_iff
#print axioms Program.refusal_of_circle

end Installation
end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
