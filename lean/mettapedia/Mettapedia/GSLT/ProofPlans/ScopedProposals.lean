module

public import Mettapedia.OSLF.Syntax.BindingSignature
public import Mathlib.Data.List.Basic

/-!
# Generating scoped candidates from an operation vocabulary

The caller supplies finite selections of operations at each result sort.
The signature determines every subgoal, including the scope of each field.
The selections can change with the round. A fixed depth bounds the height
of a tree, independently of its number of fields.

Eventual coverage of individual operations suffices for eventual coverage
of every well-sorted term. No enumeration of proofs is assumed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.ProofPlans.ScopedProposals

open Mettapedia.OSLF.Binding

variable {S : Signature}

/-- The indices in this context that have the requested sort. -/
def localsOf {T : Type} [DecidableEq T] (s : T) : (Γ : List T) → List (Var Γ s)
  | [] => []
  | t :: Γ =>
    let older := (localsOf s Γ).map (fun i => Var.succ (t := t) i)
    if h : t = s then (cast (congrArg (Var (t :: Γ)) h) .zero) :: older
    else older

theorem mem_localsOf {T : Type} [DecidableEq T] {Γ : List T} {s : T} (i : Var Γ s) :
    i ∈ localsOf s Γ := by
  induction i with
  | zero => simp [localsOf]
  | succ i ih =>
    simp only [localsOf]
    split
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, ih, rfl⟩)
    · exact List.mem_map.mpr ⟨i, ih, rfl⟩

abbrev Heads (S : Signature) := (s : S.Srt) → List (S.Op s)
abbrev Offers (S : Signature) := (Γ : Ctx S) → (s : S.Srt) → List (Term S Γ s)

/-- Even two fields of the same sort are independent occurrences. -/
def tuples (offer : Offers S) (Γ : Ctx S) :
    (fields : List (List S.Srt × S.Srt)) → List (Args S fields Γ)
  | [] => [.nil]
  | (bs, s) :: rest =>
    let tail := tuples offer Γ rest
    (offer (bs ++ Γ) s).flatMap fun t => tail.map fun ts => .cons t ts

variable [DecidableEq S.Srt]

def terms (ops : Heads S) : Nat → Offers S
  | 0, Γ, s => (localsOf s Γ).map Term.var
  | n + 1, Γ, s =>
    (localsOf s Γ).map Term.var ++ (ops s).flatMap fun op =>
      (tuples (terms ops n) Γ (S.arity op)).map (Term.op op)

variable {first second : Heads S} {Γ : Ctx S} {s : S.Srt}

omit [DecidableEq S.Srt] in
theorem tuples_subset {f g : Offers S} (le : ∀ Δ t, f Δ t ⊆ g Δ t)
    (fields : List (List S.Srt × S.Srt)) : tuples f Γ fields ⊆ tuples g Γ fields := by
  induction fields with
  | nil => exact List.Subset.refl _
  | cons field _ ih =>
    obtain ⟨bs,t⟩ := field
    simp only [tuples]
    intro x h
    obtain ⟨u,hu,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨us,hus,rfl⟩ := List.mem_map.mp rest
    exact List.mem_flatMap.mpr ⟨u,le _ _ hu,List.mem_map.mpr ⟨us, ih hus,rfl⟩⟩

theorem terms_subset (le : ∀ t, first t ⊆ second t) (n : Nat) :
    terms first n Γ s ⊆ terms second n Γ s := by
  induction n generalizing Γ s with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    simp only [terms]
    intro x h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    obtain ⟨o,ho,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨args,inside,rfl⟩ := List.mem_map.mp rest
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨o, le _ ho, List.mem_map.mpr
      ⟨args, tuples_subset (g := terms second n) (fun _ _ => ih) _ inside, rfl⟩⟩)

/-- Each operation is available from some round onwards. This does
not require any bound uniform in the sort or the operation. -/
def Covers (ops : Nat → Heads S) :=
  ∀ s (o : S.Op s), ∃ n, ∀ m ≥ n, o ∈ ops m s

variable {ops : Nat → Heads S}
mutual
theorem eventually (cover : Covers ops) : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s),
    ∃ n, ∀ m ≥ n, ∀ k ≥ n, t ∈ terms (ops m) k Γ s
  | Γ, s, .var i => by
    refine ⟨0, fun m _ k _ => ?_⟩
    cases k with
    | zero => exact List.mem_map.mpr ⟨i,mem_localsOf i,rfl⟩
    | succ k => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,mem_localsOf i,rfl⟩)
  | Γ, s, .op o args => by
    obtain ⟨i,head⟩ := cover s o
    obtain ⟨j,tail⟩ := eventually_args cover args
    refine ⟨max i j + 1, fun m hm k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      simp only [terms]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨o, head m (by omega),
        List.mem_map.mpr ⟨args, tail m (by omega) k (by omega),rfl⟩⟩)

theorem eventually_args (cover : Covers ops) : ∀ {Γ : Ctx S} {fields} (xs : Args S fields Γ),
    ∃ n, ∀ m ≥ n, ∀ k ≥ n, xs ∈ tuples (terms (ops m) k) Γ fields
  | _, _, .nil => ⟨0, fun _ _ _ _ => List.mem_cons_self⟩
  | _, _, .cons x xs => by
    obtain ⟨i,head⟩ := eventually cover x
    obtain ⟨j,tail⟩ := eventually_args cover xs
    refine ⟨max i j, fun m hm k hk => ?_⟩
    simp only [tuples]
    exact List.mem_flatMap.mpr ⟨x,head m (by omega) k (by omega),
      List.mem_map.mpr ⟨xs,tail m (by omega) k (by omega),rfl⟩⟩
end

/-- A fair sequence can expose an operation just once. Keeping the
finite prefixes makes those appearances available simultaneously. -/
def accumulated (supply : Nat → Heads S) (n : Nat) : Heads S :=
  fun s => (List.range (n+1)).flatMap fun i => supply i s

omit [DecidableEq S.Srt] in
theorem covers_accumulated (supply : Nat → Heads S)
    (fair : ∀ s (o : S.Op s), ∃ i, o ∈ supply i s) : Covers (accumulated supply) := by
  intro s o
  obtain ⟨i,h⟩ := fair s o
  exact ⟨i, fun m le => List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),h⟩⟩

end Mettapedia.GSLT.ProofPlans.ScopedProposals
