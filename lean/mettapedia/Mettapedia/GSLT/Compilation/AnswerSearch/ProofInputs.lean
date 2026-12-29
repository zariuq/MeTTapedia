module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Multiplicity
public import Mettapedia.Logic.Derivation

/-!
# Proofs in the input ports

A proof-directed query is finite even when unassisted search has
infinitely many derivations. The program asks its children in order
and applies the rule test to the replies. The reference relation is
the least closure of the original rules. In particular a certificate
cannot add an axiom by naming a conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v
variable {Q : Type u} {V : Type v}

namespace Search

/-- A completed observation exists and every completed observation
has this list. This says nothing about prefixes being complete. -/
def Finishes (s : Search V) (xs : List V) : Prop :=
  ∀ ys, s (.done ys) ↔ ys = xs

theorem Finishes.gives {s : Search V} {xs : List V} (h : Finishes s xs) :
    s (.done xs) := (h xs).mpr rfl

theorem Finishes.start {s : Search V} {xs : List V} (h : Finishes s xs) :
    Finishes (Search.start s) xs := by
  intro ys
  simp [Search.start,h ys]

theorem Finishes.bind_nil {s : Search V} (h : Finishes s []) {k : V → Search V} :
    Finishes (bind s k) [] := by
  intro ys
  rw [bind_done]
  simp [h _,series,exactList]

theorem Finishes.bind_single {s : Search V} {x : V} (h : Finishes s [x]) {k : V → Search V}
    {ys : List V} (body : Finishes (k x) ys) : Finishes (bind s k) ys := by
  intro vs
  rw [bind_done]
  simp [h _,series,append,exactList,body _]

theorem Finishes.ends_iff {s : Search V} {xs : List V} (h : Finishes s xs) (b : Multiset V) :
    s.ends b ↔ (xs : Multiset V) = b := by
  simp [ends,h _]

end Search

namespace ProofInputs

open Mettapedia.Logic (Derivation RuleWitness)

variable {J : Type u} {rules : List J → J → Prop} (W : RuleWitness.{u,v} rules)

abbrev Request := Derivation J W.W

/-- The caller maintains a private lexical tuple of already checked
premises. No child is deduplicated and none is attempted after failure. -/
def askAll : List (Request W) → (List J → Clause (Request W) J) → Clause (Request W) J
  | [], k => k []
  | p :: ps, k => .use p fun x => askAll ps fun tail => k (x :: tail)

def page : Definition (Request W) J
  | .node result label _ children =>
      askAll W (List.ofFn children) fun replies =>
        if W.isInstance label replies result then .give result else .fail

theorem positive (q : Request W) : Positive (page W q) := by
  have pos : ∀ ps k, (∀ xs, Positive (k xs)) → Positive (askAll W ps k) := by
    intro ps
    induction ps with
    | nil => exact fun _ h => h []
    | cons p ps ih => exact fun _ h => .use fun x => ih _ fun ys => h (x :: ys)
  cases q
  exact pos _ _ fun _ => by split; exact .give; exact .fail

variable (o : Order)

private theorem askAll_finishes (ρ : Replies (Request W) J) (ps : List (Request W))
    (ok : ∀ p ∈ ps, Search.Finishes (ρ p) (if p.valid W then [p.concl] else []))
    (k : List J → Clause (Request W) J) (f : List J → List J)
    (endK : ∀ xs, Search.Finishes ((k xs).read o ρ) (f xs)) :
    Search.Finishes ((askAll W ps k).read o ρ)
      (if ps.all (Derivation.valid W) then f (ps.map Derivation.concl) else []) := by
  induction ps generalizing f k with
  | nil => exact endK []
  | cons p ps ih =>
    have here := ok p (.head _)
    have tail := ih (fun q m => ok q (.tail _ m))
      (fun ys => k (p.concl :: ys)) (fun ys => f (p.concl :: ys)) (fun ys => endK _)
    rw [askAll,Clause.read]
    cases test : p.valid W with
    | false =>
      simp only [test,Bool.false_eq_true,↓reduceIte] at here
      simp only [List.all_cons,test,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      exact here.start.bind_nil
    | true =>
      simp only [test,↓reduceIte] at here
      simp only [List.all_cons,test,Bool.true_and,List.map_cons]
      exact here.start.bind_single tail

/-- This is a total checker for *every* finite supplied proof, including
malformed witnesses and nodes of the wrong arity. -/
theorem finishes (q : Request W) :
    Search.Finishes (Reported (Definition.step (page W) o) q)
      (if q.valid W then [q.concl] else []) := by
  induction q with
  | node result label n children ih =>
    rw [Definition.unfold_at, page]
    have child : ∀ p ∈ List.ofFn children,
        Search.Finishes (Reported (Definition.step (page W) o) p)
          (if p.valid W then [p.concl] else []) := by
      intro p m
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
      exact ih i
    have result' := askAll_finishes W o _ _ child
      (fun ys => if W.isInstance label ys result then .give result else .fail)
      (fun ys => if W.isInstance label ys result then [result] else [])
      (by intro ys vs; split <;> simp [Clause.read, Search.start, Search.exactList])
    by_cases valid : ∀ i, (children i).valid W = true <;>
      simpa [Derivation.valid,Derivation.concl,List.all_eq_true,List.forall_mem_ofFn_iff,
        Function.comp_def, valid] using result'

theorem returns_iff (q : Request W) (b : Multiset J) :
    Equations.Returns (compile (page W)) o q b ↔
      (if q.valid W then ({q.concl} : Multiset J) else 0) = b := by
  rw [compile_iff, Definition.Ends, (finishes W o q).ends_iff]
  split <;> simp

/-- No spurious branch and no dependence on any particular enumeration
of the children of unrelated proofs. -/
theorem derives_iff (j : J) : Mettapedia.Logic.Derives rules j ↔
    ∃ p : Request W, Equations.Returns (compile (page W)) o p {j} := by
  constructor
  · intro h
    obtain ⟨p,hp,e⟩ := Mettapedia.Logic.Derives.exists_derivation W h
    exact ⟨p,(returns_iff W o p _).mpr (by simp [hp,e])⟩
  · rintro ⟨p,h⟩
    rw [returns_iff] at h
    split at h
    · rename_i valid
      have e : p.concl = j := by simpa using h
      exact e ▸ Derivation.valid_sound W p valid
    · simp at h

end ProofInputs

end Mettapedia.GSLT.Compilation.AnswerSearch
