module

public import Mettapedia.GSLT.Compilation.Correctness.TelescopeCalls
public import Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch

/-!
# Searching finitary judgments

At a given bound each judgment receives a finite list of local
instances. The list may be empty, reordered or incomplete. Soundness
never depends on its coverage. If the lists eventually contain every
instance, every proof tree returned by Transform is discovered. The
weaker condition of covering the ordered premise lists suffices for
provability, even if assignments contain unobservable information.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentSearch

open Mettapedia.TypeTheory.JudgmentDerivation
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers)
open JudgmentCalls
open Control.FairOccurrenceEnumeration (Enumerates)
open OpenTypingSearch (Test)

abbrev Choices (S : Signature.{0}) := Nat → (j : S.Judgment) → List (S.Rule j)
abbrev Replies (S : Signature.{0}) := S.Judgment → List (Tree S)

variable {S : Signature.{0}} (L : Layout S) (choose : Choices S)

/-- Each request at depth n+1 uses the previous layer for its children. -/
def level : Nat → Replies S
  | 0 => fun _ => []
  | n+1 => fun j => (choose n j).flatMap fun r => bodyAnswers (level n) (body L r)

theorem read_sound {answers : Replies S} (good : ∀ j t, t ∈ answers j → Printed L j t)
    (b : Block S) (t : Tree S) (mem : t ∈ bodyAnswers answers b) :
    Runs (Printed L) b t := by
  induction b with
  | refuse | fresh => cases mem
  | check e => exact e.elim
  | yield v => exact (List.mem_singleton.mp mem).symm
  | invoke q next ih =>
    obtain ⟨r,h,more⟩ := List.mem_flatMap.mp mem
    exact ⟨r,good _ _ h,ih r more⟩

theorem printed (n : Nat) (j : S.Judgment) (t : Tree S) (mem : t ∈ level L choose n j) :
    Printed L j t := by
  induction n generalizing j t with
  | zero => cases mem
  | succ n ih =>
    obtain ⟨r,_,out⟩ := List.mem_flatMap.mp mem
    exact closed L j t ⟨_,_,⟨L.site r,⟨⟨j,r⟩,rfl⟩,rfl,rfl,rfl⟩,read_sound L ih _ t out⟩

theorem sound (n : Nat) (j : S.Judgment) (t : Tree S) (mem : t ∈ level L choose n j) :
    returns L j t := by
  obtain ⟨d,rfl⟩ := printed L choose n j t mem
  exact (returns_iff _ _ _).mpr ⟨d,rfl,fun _ h => emit_injective L h⟩

def Eventually (L : Layout S) (choose : Choices S) : Model S :=
  fun j t => ∃ n, ∀ b ≥ n, t ∈ level L choose b j

theorem read_complete (b : Block S) (t : Tree S) (good : Runs (Eventually L choose) b t) :
    ∃ n, ∀ k ≥ n, t ∈ bodyAnswers (level L choose k) b := by
  induction b with
  | refuse | fresh => exact False.elim good
  | check e => exact e.elim
  | yield v =>
    change v = t at good
    exact ⟨0,fun _ _ => List.mem_singleton.mpr good.symm⟩
  | invoke q next ih =>
    obtain ⟨r,⟨n,h⟩,tail⟩ := good
    obtain ⟨m,more⟩ := ih r tail
    exact ⟨max n m,fun k le => List.mem_flatMap.mpr ⟨r,h k (by omega),more k (by omega)⟩⟩

def Offers {j : S.Judgment} (r : S.Rule j) := ∃ n, ∀ b ≥ n, r ∈ choose b j

theorem combine {j : S.Judgment} {r : S.Rule j} (offered : Offers choose r)
    (children : Fin (L.count r) → Tree S)
    (seen : ∀ i, Eventually L choose (S.hypothesis r (L.port r i)) (children i)) :
    Eventually L choose j (.node j r (List.ofFn children)) := by
  obtain ⟨i,entry⟩ := offered
  have good : Runs (Eventually L choose) (body L r) (.node j r (List.ofFn children)) :=
    (ask_iff _ _ _ _).mpr ⟨children,seen,rfl⟩
  obtain ⟨m,more⟩ := read_complete L choose _ _ good
  refine ⟨max i m + 1,?_⟩
  rintro (_|k) le
  · omega
  exact List.mem_flatMap.mpr ⟨r,entry k (by omega),more k (by omega)⟩

def Covers (choose : Choices S) := ∀ j (r : S.Rule j), Offers choose r

theorem complete (all : Covers choose) {j : S.Judgment} (d : Derivation S j) :
    Eventually L choose j (emit L d) := by
  induction d with
  | @node j r ds ih =>
    exact combine L choose (all j r) (fun i => emit L (ds (L.port r i))) (fun i => ih _)

theorem enumerate (all : Covers choose) (j : S.Judgment) :
    Enumerates (fun n => level L choose n j) (returns L j) where
  sound n := sound L choose n j
  complete t h := by
    obtain ⟨d,rfl,_⟩ := (returns_iff L j t).mp h
    exact complete L choose all d

/-- Only the ordered list of subquestions is observable in an existence query. -/
def questions {j : S.Judgment} (r : S.Rule j) :=
  List.ofFn fun i => S.hypothesis r (L.port r i)

def CoversQuestions := ∀ j (r : S.Rule j), ∃ r' : S.Rule j,
  Offers choose r' ∧ questions L r' = questions L r

theorem sufficient (all : CoversQuestions L choose) {j : S.Judgment} (d : Derivation S j) :
    ∃ t, Eventually L choose j t := by
  induction d with
  | @node j r ds ih =>
    obtain ⟨r',offered,eq⟩ := all j r
    have children (i : Fin (L.count r')) :
        ∃ t, Eventually L choose (S.hypothesis r' (L.port r' i)) t := by
      have mem : S.hypothesis r' (L.port r' i) ∈ questions L r' := List.mem_ofFn.mpr ⟨i,rfl⟩
      rw [eq] at mem
      obtain ⟨k,same⟩ := List.mem_ofFn.mp mem
      exact same ▸ ih (L.port r k)
    choose f seen using children
    exact ⟨_,combine L choose offered f seen⟩

def provable (all : CoversQuestions L choose) (j : S.Judgment) :
    Test (Nonempty (Derivation S j)) where
  run n := !(level L choose n j).isEmpty
  sound n hit := by
    obtain ⟨t,mem⟩ := List.exists_mem_of_ne_nil _ (show level L choose n j ≠ [] by
      intro none; simp [none] at hit)
    exact (answers_iff L _).mp ⟨_,sound L choose n j t mem⟩
  complete := by
    rintro ⟨d⟩
    obtain ⟨t,n,seen⟩ := sufficient L choose all d
    refine ⟨n,fun b le => ?_⟩
    have nonempty : level L choose b j ≠ [] := List.ne_nil_of_mem (seen b le)
    simp [nonempty]

#print axioms sound
#print axioms enumerate
#print axioms provable

end Mettapedia.GSLT.Compilation.Correctness.JudgmentSearch
