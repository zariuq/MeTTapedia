module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedHeaderSorts

/-!
# Projecting a dependent header without a tuple

An empty source table still supplies its instantiated sorts. Recover
the coordinates visible there, check that they reconstruct the supplied
source header, and apply the partial substitution to the receiving
sorts. No argument is guessed. Projection succeeds precisely when
the target needs only source coordinates visible in the header.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion

variable {m n : Nat}

theorem defined (ps : List (Term m)) (ρ : PartialSub Tower.Head m n) :
    (ps.mapM (substPartial ρ)).isSome ↔ ∀ i ∈ used ps, (ρ i).isSome := by
  induction ps with
  | nil => simp [used]
  | cons p ps ih =>
    change _ ↔ ∀ i ∈ p.support ∪ used ps, (ρ i).isSome
    rw [List.mapM_cons]
    have aux (a : Option (Term n)) (b : Option (List (Term n))) :
        (do return (← a) :: (← b) : Option (List (Term n))).isSome ↔
          a.isSome ∧ b.isSome := by cases a <;> cases b <;> simp
    rw [aux,substPartial_defined,ih]
    simp only [Finset.mem_union,or_imp,forall_and]

theorem read_all (ps : List (Term m)) {ρ : PartialSub Tower.Head m n} {σ : Assignment m n}
    (seen : ∀ i ∈ used ps, ρ i = some (σ i)) :
    ps.mapM (substPartial ρ) = some (ps.map (subst σ)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change ∀ i ∈ p.support ∪ used ps, ρ i = some (σ i) at seen
    have head := substPartial_eq p (partialEnv := ρ) (environment := σ)
      (fun i h => seen i (Finset.mem_union.mpr (.inl h)))
    have tail := ih (fun i h => seen i (Finset.mem_union.mpr (.inr h)))
    rw [List.mapM_cons,head,tail];rfl

def recover (ps : List (Term m)) (supplied : List (Term n)) : PartialSub Tower.Head m n :=
  fun i => Slots.fields i ps supplied

def renamed (names : DeclName → DeclName) (ρ : PartialSub Tower.Head m n) :
    PartialSub Tower.Head m n := fun i => (ρ i).map (Tm.mapConst names)

def arguments (names : DeclName → DeclName) (σ : Assignment m n) : Assignment m n :=
  fun i => (σ i).mapConst names

def project (names : DeclName → DeclName) (ps ts : List (Term m)) (supplied : List (Term n)) :
    Option (List (Term n)) := do
  let ρ := recover ps supplied
  let source ← ps.mapM (substPartial ρ)
  guard (source = supplied)
  ts.mapM (substPartial (renamed names ρ))

theorem original (ps : List (Term m)) (σ : Assignment m n) :
    ps.mapM (substPartial (recover ps (ps.map (subst σ)))) = some (ps.map (subst σ)) :=
  read_all ps (fun i used => by rw [recover,fields,ite_eq_left used])

theorem image_iff (names : DeclName → DeclName) (ps ts : List (Term m))
    (σ : Assignment m n) (result : List (Term n)) :
    project names ps ts (ps.map (subst σ)) = some result ↔
      used ts ⊆ used ps ∧ result = ts.map (subst (arguments names σ)) := by
  have observed : project names ps ts (ps.map (subst σ)) =
      ts.mapM (substPartial (renamed names (recover ps (ps.map (subst σ))))) := by
    simp [project,original,guard]
  rw [observed]
  have ok (subset : used ts ⊆ used ps) :
      ts.mapM (substPartial (renamed names (recover ps (ps.map (subst σ))))) =
        some (ts.map (subst (arguments names σ))) := by
    apply read_all
    intro i hit
    rw [renamed,recover,fields,ite_eq_left (subset hit)]
    rfl
  constructor
  · intro yes
    have subset : used ts ⊆ used ps := by
      intro i hit
      have read := (defined ts (renamed names (recover ps (ps.map (subst σ))))).mp
        (by rw [yes];rfl) i hit
      rw [renamed,Option.isSome_map,recover,fields] at read
      split at read
      · assumption
      · contradiction
    exact ⟨subset,Option.some.inj (yes.symm.trans (ok subset))⟩
  · rintro ⟨subset,rfl⟩
    exact ok subset

def Possible (names : DeclName → DeclName) (ps ts : List (Term m))
    (supplied result : List (Term n)) := ∃ σ : Assignment m n,
  ps.map (subst σ) = supplied ∧ ts.map (subst (arguments names σ)) = result

theorem project_iff (names : DeclName → DeclName) (ps ts : List (Term m))
    (supplied result : List (Term n)) :
    project names ps ts supplied = some result ↔
      used ts ⊆ used ps ∧ Possible names ps ts supplied result := by
  constructor
  · intro ok
    have first : (ps.mapM (substPartial (recover ps supplied))).isSome := by
      unfold project at ok
      cases h : ps.mapM (substPartial (recover ps supplied)) with
      | none => simp [h] at ok
      | some => rfl
    let σ : Assignment m n := fun i => (recover ps supplied i).getD (.lam (.var 0))
    have decoded : ps.map (subst σ) = supplied := by
      have actual : ps.mapM (substPartial (recover ps supplied)) = some (ps.map (subst σ)) := by
        apply read_all
        intro i hit
        have h := (defined ..).mp first i hit
        unfold σ
        cases e : recover ps supplied i <;> simp_all only [Option.isSome_none,
          Bool.false_eq_true,Option.getD_some]
      by_contra no
      simp [project,actual,guard,no] at ok
    rw [← decoded,image_iff] at ok
    exact ⟨ok.1,σ,decoded,ok.2.symm⟩
  · rintro ⟨subset,σ,rfl,rfl⟩
    exact (image_iff ..).mpr ⟨subset,rfl⟩

#print axioms image_iff
#print axioms project_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers
