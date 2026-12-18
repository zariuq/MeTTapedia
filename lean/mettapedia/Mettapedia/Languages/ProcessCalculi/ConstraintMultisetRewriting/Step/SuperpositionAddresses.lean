module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionGenerator

/-!
# Proof replay by addresses rather than by redoing discovery

Ground superposition enumerates contexts. A certificate can transmit
one path instead. The verifier descends only that path, independently
of enumeration. The first argument has address 1; the empty path refers
to the whole tree and can be excluded for predicate rewriting.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Address

open Mettapedia.Logic.LP

variable {sig : LPSignature}

def path : Ctx sig → List ℕ
  | .hole => []
  | .app _ _ i inner => (i.val + 1) :: path inner

def follow : List ℕ → GroundTerm sig → Option (Ctx sig × GroundTerm sig)
  | [], t => some (.hole, t)
  | 0 :: _, _ => none
  | (_ + 1) :: _, .const _ => none
  | (i + 1) :: ps, .app f args =>
      if h : i < sig.functionArity f then
        let j : Fin (sig.functionArity f) := ⟨i,h⟩
        (follow ps (args j)).map (fun p => (.app f args j p.1, p.2))
      else none

theorem decoded {ps : List ℕ} {t u : GroundTerm sig} {c : Ctx sig}
    (ok : follow ps t = some (c,u)) :
    path c = ps ∧ (c,u) ∈ positions t := by
  induction ps generalizing t c with
  | nil =>
    simp only [follow, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    cases t <;> simp [path, positions]
  | cons i ps ih =>
    cases i with
    | zero => simp [follow] at ok
    | succ i =>
      cases t with
      | const => simp [follow] at ok
      | app f args =>
        rw [follow] at ok
        split at ok
        · rename_i h
          simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at ok
          obtain ⟨d,w,earlier,rfl,rfl⟩ := ok
          obtain ⟨eq,member⟩ := ih earlier
          refine ⟨by simp [path,eq], ?_⟩
          apply List.mem_cons_of_mem
          exact List.mem_flatMap.mpr ⟨⟨i,h⟩, List.mem_finRange _,
            List.mem_map.mpr ⟨_,member,rfl⟩⟩
        · contradiction

theorem encoded (t : GroundTerm sig) {c : Ctx sig} {u : GroundTerm sig}
    (mem : (c,u) ∈ positions t) : follow (path c) t = some (c,u) := by
  induction t generalizing c with
  | const =>
    simp only [positions,List.mem_singleton,Prod.mk.injEq] at mem
    obtain ⟨rfl,rfl⟩ := mem
    rfl
  | app f args ih =>
    rw [positions, List.mem_cons] at mem
    rcases mem with e|mem
    · cases e
      rfl
    obtain ⟨i,_,elem⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨d,a⟩,h,e⟩ := List.mem_map.mp elem
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [path,follow,dite_eq_left i.isLt]
    simpa using congrArg (Option.map (fun p => (Ctx.app f args i p.1,p.2))) (ih i h)

theorem exact_at (ps : List ℕ) (t u : GroundTerm sig) (c : Ctx sig) :
    follow ps t = some (c,u) ↔ path c = ps ∧ (c,u) ∈ positions t :=
  ⟨decoded, by rintro ⟨rfl, mem⟩; exact encoded t mem⟩

theorem unambiguous (t : GroundTerm sig) {a b : Ctx sig} {l r : GroundTerm sig}
    (m : (a,l) ∈ positions t) (n : (b,r) ∈ positions t)
    (same : path a = path b) : a = b ∧ l = r := by
  have one := encoded t m
  rw [same, encoded t n] at one
  exact Prod.mk.inj (Option.some.inj one.symm)

theorem no_zero (t : GroundTerm sig) (tail : List ℕ) :
    follow (0 :: tail) t = none := rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Address
