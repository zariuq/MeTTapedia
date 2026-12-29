module

public import Mettapedia.OSLF.Syntax.BindingSignature

/-!
# A finite telescope for independent, partially available inputs

A request determines its own sort. The context and its variables
depend only on which requests the expression makes. Supplying values
is a separate operation. It succeeds exactly when the requested
inputs are available and it recovers each of them by ordinary bind.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FiniteAssignment

variable {S : Signature} {ι : Type} {sort : ι → S.Srt} {Γ Δ : Ctx S}

abbrev Values (S : Signature) {ι : Type} (sort : ι → S.Srt) (Γ : Ctx S) :=
  (i : ι) → Option (Term S Γ (sort i))

def insert {s : S.Srt} (t : Term S Γ s) (σ : Sub S Δ Γ) : Sub S (s :: Δ) Γ
  | _, .zero => t
  | u, .succ v => σ u v

def supply (e : Values S sort Γ) : (ks : List ι) → Option (Sub S (ks.map sort) Γ)
  | [] => some (fun _ v => nomatch v)
  | k :: ks => do
    let x ← e k
    let σ ← supply e ks
    return insert x σ

theorem supply_iff (e : Values S sort Γ) (ks : List ι) :
    (supply e ks).isSome ↔ ∀ i ∈ ks, (e i).isSome := by
  induction ks with
  | nil => simp [supply]
  | cons k ks ih =>
    rw [supply,List.forall_mem_cons,← ih]
    cases e k <;> cases supply e ks <;> simp

variable [DecidableEq ι]

def position (S : Signature) (sort : ι → S.Srt) :
    (ks : List ι) → (i : ι) → Option (Var (ks.map sort) (sort i))
  | [],_ => none
  | k :: ks,i =>
    if h : i = k then some (h.symm ▸ (Var.zero : Var (sort k :: ks.map sort) (sort k)))
    else (position S sort ks i).map Var.succ

def formalInputs (S : Signature) (sort : ι → S.Srt) (ks : List ι) :
    Values S sort (ks.map sort) := fun i => (position S sort ks i).map Term.var

theorem recovers (e : Values S sort Γ) (ks : List ι) {σ : Sub S (ks.map sort) Γ}
    (given : supply e ks = some σ) (i : ι) :
    (formalInputs S sort ks i).map (bind σ) = if i ∈ ks then e i else none := by
  induction ks with
  | nil => simp [formalInputs,position]
  | cons k ks ih =>
    simp only [supply,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at given
    obtain ⟨x,yes,τ,tail,rfl⟩ := given
    by_cases same : i = k
    · subst k
      simp [formalInputs,position,bind,insert,yes]
    · simp only [List.mem_cons,same,false_or,← ih tail]
      simp only [formalInputs,position,dite_eq_right same]
      cases position S sort ks i <;> rfl

theorem present (S : Signature) (sort : ι → S.Srt) (ks : List ι) (i : ι) :
    (formalInputs S sort ks i).isSome ↔ i ∈ ks := by
  simp only [formalInputs,Option.isSome_map]
  induction ks with
  | nil => simp [position]
  | cons k ks ih =>
    by_cases same : i = k
    · subst k; simp [position]
    · simp [position,same,ih]

end Mettapedia.OSLF.Binding.FiniteAssignment
