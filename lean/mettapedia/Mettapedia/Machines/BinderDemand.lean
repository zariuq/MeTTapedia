module

public import Mettapedia.Machines.BinderPlans
public import Mettapedia.Machines.ReadOnlyQuerySupport

/-!
# Argument reads for a substitution image

For a fixed body, binder depth and argument count, read each distinct
referenced argument once. An argument beyond the count names a variable
in the surrounding context. No store lookup is needed there. The bound
counts reads of term values, assuming the body and arity are available.
It allows arbitrary open arguments. It gives no lower bound for a
coarser observation such as the type or evaluated value of the image.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Plans

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms (freeAt)
open Mettapedia.Machines.ReadOnlyQuery (Program ExactSupport)

variable {H : Type}

/-- Within the finite assignment, `i` counts out from the nearest
available argument. An unassigned index crosses all those binders. -/
def atWidth (width : Nat) (store : Nat → Term H) (i : Nat) :=
  if i < width then store i else Term.idx (i-width)

def keys (width : Nat) (p : Plan H) :=
  (requests p).filter (· < width)

def image (width : Nat) (p : Plan H) (store : Nat → Term H) :=
  run (atWidth width store) p

theorem precise (width : Nat) (p : Plan H) :
    ExactSupport (image width p) (keys width p) := by
  intro σ τ
  rw [image,image,equal]
  constructor
  · intro h i hit
    obtain ⟨there,lt⟩ := List.mem_filter.mp hit
    simpa [atWidth, of_decide_eq_true lt] using h i there
  · intro h i hit
    by_cases inside : i < width
    · simpa only [atWidth, ite_eq_left inside] using
        h i (List.mem_filter.mpr ⟨hit,decide_eq_true inside⟩)
    · simp [atWidth,inside]

theorem reads_slot (width depth i : Nat) (body : Term H) :
    i ∈ keys width (prepare depth body) ↔ i < width ∧ freeAt body (i+depth) = true := by
  rw [keys,List.mem_filter,support]
  simp [and_comm]

def query (width : Nat) (p : Plan H) :=
  ExactSupport.query (image width p) (keys width p) Term.idx

theorem query_answer (width : Nat) (p : Plan H) (σ : Nat → Term H) :
    (ReadOnlyQuery.run σ (query width p)).answer = image width p σ :=
  (precise width p).correct _ _

theorem reads (width : Nat) (p : Plan H) (σ : Nat → Term H) :
    (ReadOnlyQuery.run σ (query width p)).reads.map Prod.fst = (keys width p).dedup := by
  rw [query,ExactSupport.query,ReadOnlyQuery.gather_reads,ReadOnlyQuery.samples,List.map_map]
  exact List.map_id _

/-- A previously obtained image is reusable precisely on agreement
with this certificate. Changing the arity requires a new question. -/
theorem reuse (width : Nat) (p : Plan H) (old fresh : Nat → Term H) :
    ReadOnlyQuery.Agrees fresh (ReadOnlyQuery.run old (query width p)).reads ↔
      image width p fresh = image width p old :=
  (precise width p).reuse_iff old fresh _

theorem reads_minimal (width : Nat) (p : Plan H)
    (other : Program Nat (Term H) (Term H))
    (ok : ∀ σ, (ReadOnlyQuery.run σ other).answer = image width p σ) (store : Nat → Term H) :
    (ReadOnlyQuery.run store (query width p)).reads.length ≤
      (ReadOnlyQuery.run store other).reads.length := by
  let : Nontrivial (Term H) := ⟨.idx 0,.idx 1,by nofun⟩
  exact (precise width p).optimal other ok store _

theorem from_list (args : List (Term H)) (p : Plan H) :
    (ReadOnlyQuery.run (slots args) (query args.length p)).answer = run (slots args) p := by
  have within : atWidth args.length (slots args) = slots args := by
    funext i
    unfold atWidth
    split
    · rfl
    · next past => simp [slots, List.getElem?_eq_none (Nat.le_of_not_gt past)]
  rw [query_answer,image,within]

theorem from_body (args : List (Term H)) (depth : Nat) (body : Term H) :
    (ReadOnlyQuery.run (slots args) (query args.length (prepare depth body))).answer =
      fill args depth body :=
  (from_list args _).trans (correct _ _ _)

namespace Controls

/-- A single argument, read once, must still be lifted at both
occurrences. Reading the same argument twice does not authorize
sharing the two results. -/
def pair : Term Unit := .node () (.cons 1 (.idx 1) (.cons 3 (.idx 3) .nil))

theorem shared :
    requests (prepare 0 pair) = [0,0] ∧
    (ReadOnlyQuery.run (slots [.idx 0]) (query 1 (prepare 0 pair))).reads.map Prod.fst = [0] ∧
    fill [.idx 0] 0 pair = .node () (.cons 1 (.idx 1) (.cons 3 (.idx 3) .nil)) ∧
    fill [.idx 1] 0 pair = .node () (.cons 1 (.idx 2) (.cons 3 (.idx 4) .nil)) := by
  rw [reads,fill,fill,← correct,← correct]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem stale : ¬ ReadOnlyQuery.Agrees (slots [.idx 1])
    (ReadOnlyQuery.run (slots [.idx 0]) (query 1 (prepare 0 pair))).reads := by
  rw [reuse]
  intro eq
  have impossible : (.idx 1 : Term Unit) = .idx 0 :=
    (precise 1 (prepare 0 pair) _ _).mp eq 0 (by decide)
  cases impossible

theorem arity_matters :
    let p : Plan Unit := .argument 1 0
    keys 0 p = [] ∧ keys 1 p = [] ∧ image 0 p Term.idx ≠ image 1 p Term.idx := by
  exact ⟨rfl,rfl,by nofun⟩

end Controls

end Mettapedia.Machines.Delayed.BindingTrees.Plans
