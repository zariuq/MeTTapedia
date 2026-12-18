module

public import Mettapedia.GSLT.Core.InferenceQuotient

/-!
# Conservative translations of finitary inference theories

A closed set of judgments is a model of the inference rules. Restriction
along a translation preserves models. A translation reflects open
derivability exactly when every source model is such a restriction.
In particular, auxiliary judgments in the target need no syntactic
inverse. One can give their meaning by extending closed sets.

The criterion also applies to a change in the vocabulary for a family
of premises. Introducing a fresh judgment for each conjunction and
including both introduction and projections is conservative.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.InferenceTheory

universe u

variable {S T U : InferenceTheory.{u}}

/-- A model in the sense of closure under the inference rules. -/
def Closed (S : InferenceTheory.{u}) (M : S.Judgment → Prop) : Prop :=
  ∀ {x ps}, S.rule x ps → (∀ p ∈ ps, M p) → M x

theorem Closed.contains {M Γ : S.Judgment → Prop} (h : S.Closed M)
    (base : ∀ x, Γ x → M x) {x} (d : S.Derives Γ x) : M x := by
  induction d with
  | hyp h => exact base _ h
  | infer r _ ih => exact h r ih

theorem closed_derives (S : InferenceTheory.{u}) (Γ : S.Judgment → Prop) :
    S.Closed (S.Derives Γ) :=
  fun {_ _} r h => .infer r h

namespace Translation

variable (f : Translation S T) (g : Translation T U)

/-- Direct image of the available judgments. -/
def image (Γ : S.Judgment → Prop) : T.Judgment → Prop :=
  fun y => ∃ x, Γ x ∧ f.map x = y

theorem preserve {Γ : S.Judgment → Prop} {x} (d : S.Derives Γ x) :
    T.Derives (f.image Γ) (f.map x) :=
  f.derives (fun y h => .hyp ⟨y,h,rfl⟩) d

theorem restrict {N : T.Judgment → Prop} (closed : T.Closed N) :
    S.Closed (N ∘ f.map) := by
  intro x ps r h
  exact closed.contains (Γ := N) (fun _ p => p) (f.realize r (fun p hp => .hyp (h p hp)))

/-- Reflection with arbitrary hypotheses, including hypotheses not
derivable in the empty theory. -/
def Conservative : Prop :=
  ∀ (Γ : S.Judgment → Prop) x, T.Derives (f.image Γ) (f.map x) → S.Derives Γ x

theorem conservative_iff_extend :
    f.Conservative ↔ ∀ M, S.Closed M →
      ∃ N, T.Closed N ∧ ∀ x, N (f.map x) ↔ M x := by
  constructor
  · intro reflect M closed
    refine ⟨T.Derives (f.image M), T.closed_derives _, fun x => ⟨?_, ?_⟩⟩
    · exact fun d => closed.contains (fun _ h => h) (reflect M x d)
    · exact fun h => .hyp ⟨x,h,rfl⟩
  · intro extend Γ x d
    obtain ⟨N,closed,agree⟩ := extend _ (S.closed_derives Γ)
    apply (agree x).mp
    refine closed.contains ?_ d
    rintro _ ⟨p,hp,rfl⟩
    exact (agree p).mpr (.hyp hp)

theorem Conservative.comp {f : Translation S T} {g : Translation T U}
    (hf : f.Conservative) (hg : g.Conservative) :
    (f.comp g).Conservative := by
  apply (f.comp g).conservative_iff_extend.mpr
  intro M closed
  obtain ⟨N,hn,e⟩ := f.conservative_iff_extend.mp hf M closed
  obtain ⟨P,hp,r⟩ := g.conservative_iff_extend.mp hg N hn
  exact ⟨P,hp,fun x => (r (f.map x)).trans (e x)⟩

/-- A retraction by derivable rules is a sufficient certificate. -/
theorem conservative_of_retraction (r : Translation T S)
    (left : Function.LeftInverse r.map f.map) : f.Conservative := by
  refine f.conservative_iff_extend.mpr (fun M closed => ⟨M ∘ r.map, r.restrict closed, ?_⟩)
  intro x
  simp [left x]

/-- Reflection for all hypotheses implies the two statements in a fibre
are interderivable. Faithfulness of the statement encoding is stronger. -/
theorem Conservative.fibre {f : Translation S T} (hf : f.Conservative)
    {x y : S.Judgment} (same : f.map x = f.map y) :
    S.Derives (· = x) y :=
  hf _ _ (.hyp ⟨x,rfl,same⟩)

end Translation

section Conjunctions

variable (S : InferenceTheory.{u}) {I : Type u} (parts : I → List S.Judgment)

/-- The fresh symbols have a prescribed ordered family of conjuncts.
There can be zero, one, several, or repeated conjuncts. -/
inductive ConjunctionRule : S.Judgment ⊕ I → List (S.Judgment ⊕ I) → Prop
  | original {x ps} : S.rule x ps → ConjunctionRule (.inl x) (ps.map .inl)
  | intro (i : I) : ConjunctionRule (.inr i) ((parts i).map .inl)
  | project (i : I) (k : Fin (parts i).length) :
      ConjunctionRule (.inl ((parts i).get k)) [.inr i]

abbrev conjunctions : InferenceTheory.{u} :=
  ⟨S.Judgment ⊕ I, ConjunctionRule S parts⟩

def includeConjunctions : Translation S (S.conjunctions parts) :=
  Translation.ofInstances Sum.inl (fun _ _ h => .original h)

theorem conjunctions_conservative : (S.includeConjunctions parts).Conservative := by
  apply (S.includeConjunctions parts).conservative_iff_extend.mpr
  intro M closed
  refine ⟨Sum.elim M (fun i => ∀ p ∈ parts i, M p), ?_, fun _ => Iff.rfl⟩
  intro x ps r h
  cases r with
  | original old => exact closed old (fun p hp => h _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
  | intro i => exact fun p hp => h _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  | project i k => exact h _ List.mem_cons_self _ (List.get_mem _ k)

theorem conjunction_iff (Γ : S.Judgment → Prop) (i : I) :
    (S.conjunctions parts).Derives ((S.includeConjunctions parts).image Γ) (.inr i) ↔
      ∀ p ∈ parts i, S.Derives Γ p := by
  constructor
  · intro proof p hp
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hp
    apply S.conjunctions_conservative parts Γ
    refine .infer (.project i k) ?_
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact proof
  · intro all
    refine .infer (.intro i) ?_
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (S.includeConjunctions parts).preserve (all p hp)

end Conjunctions

end Mettapedia.GSLT.InferenceTheory
