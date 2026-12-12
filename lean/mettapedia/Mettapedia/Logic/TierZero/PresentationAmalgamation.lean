module

public import Mettapedia.Logic.TierZero.PresentationTransport

/-!
# Combining translated inference rules

Two source vocabularies map into one public language. The combined presentation
retains each source's side checks. Its closed theories are precisely the predicates
whose two restrictions are closed. Consequently, conservativity over a client
vocabulary requires a *common* expansion of every closed client theory.

The three-judgment control exhibits two separately conservative components with
a nonconservative union. The shared intermediate judgment explains the failure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.PresentationTransport

universe u

variable {P Q : Presentation.{u}} {J : Type u}

/-- Install the two rule families on the same judgment vocabulary. A premise discharged
by the left validator does not become a side condition of arbitrary right rules. -/
def combine (P Q : Presentation.{u}) {J : Type u} (left : P.J → J) (right : Q.J → J) :
    Presentation.{u} where
  J := J
  R := (P.R × P.A) ⊕ (Q.R × Q.A)
  A := PUnit.{u+1}
  side _ := false
  inst tag _ := match tag with
    | .inl (r,a) => (P.inst r a).map fun (ps,c) => ((obligations P ps).map left, left c)
    | .inr (r,a) => (Q.inst r a).map fun (ps,c) => ((obligations Q ps).map right, right c)

instance (left : P.J → J) (right : Q.J → J) [DecidableEq J] :
    DecidableEq (combine P Q left right).J := inferInstanceAs (DecidableEq J)

private theorem component_closed {A B : Presentation.{u}} (f : A.J → B.J)
    (install : ∀ r a ps c, A.inst r a = some (ps,c) →
      ∃ s b, B.inst s b = some ((obligations A ps).map f, f c))
    {T : Set B.J} (h : Closed B T) : Closed A (f ⁻¹' T) := by
  intro r a ps c hi premises
  obtain ⟨s,b,compiled⟩ := install r a ps c hi
  apply h _ _ _ _ compiled
  intro _ mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (mem_obligations.mp mem).1
  exact premises p hp

theorem combine_closed_iff (left : P.J → J) (right : Q.J → J) (T : Set J) :
    Closed (combine P Q left right) T ↔ Closed P (left ⁻¹' T) ∧ Closed Q (right ⁻¹' T) := by
  constructor
  · intro h
    exact ⟨component_closed (B := combine P Q left right) left (fun r a ps c hi =>
      ⟨Sum.inl (r,a), PUnit.unit, by simp [combine,hi]⟩) h,
      component_closed (B := combine P Q left right) right (fun r a ps c hi =>
      ⟨Sum.inr (r,a), PUnit.unit, by simp [combine,hi]⟩) h⟩
  · rintro ⟨hl,hr⟩ (⟨r,a⟩ | ⟨r,a⟩) _ _ _ hi allPremises
    · cases h : P.inst r a with
      | none => simp [combine,h] at hi
      | some pair =>
        obtain ⟨ps,c⟩ := pair
        simp only [combine,h,Option.map_some,Option.some.injEq] at hi
        obtain ⟨rfl,rfl⟩ := hi
        exact hl r a ps c h fun p hp => allPremises _ (mem_obligations.mpr ⟨List.mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩)
    · cases h : Q.inst r a with
      | none => simp [combine,h] at hi
      | some pair =>
        obtain ⟨ps,c⟩ := pair
        simp only [combine,h,Option.map_some,Option.some.injEq] at hi
        obtain ⟨rfl,rfl⟩ := hi
        exact hr r a ps c h fun p hp => allPremises _ (mem_obligations.mpr ⟨List.mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩)

/-- The semantics of translating out of the combined rules is determined by the two
components. This is a universal property with the judgment maps fixed in advance. -/
theorem combine_preserves_iff {D : Presentation.{u}} (left : P.J → J) (right : Q.J → J)
    (out : J → D.J) : Preserves (combine P Q left right) D out ↔
      Preserves P D (out ∘ left) ∧ Preserves Q D (out ∘ right) := by
  constructor
  · intro preserves
    have both (T : Set D.J) (closed : Closed D T) :=
      (combine_closed_iff left right (out ⁻¹' T)).mp
        ((preserves_iff_closed_preimage (P := combine P Q left right) (Q := D) out).mp
          preserves T closed)
    exact ⟨(preserves_iff_closed_preimage (P := P) (Q := D) _).mpr (fun T h => (both T h).1),
      (preserves_iff_closed_preimage (P := Q) (Q := D) _).mpr (fun T h => (both T h).2)⟩
  · rintro ⟨hl,hr⟩
    apply (preserves_iff_closed_preimage (P := combine P Q left right) (Q := D) out).mpr
    intro T ht
    exact (combine_closed_iff left right _).mpr
      ⟨(preserves_iff_closed_preimage (P := P) (Q := D) _).mp hl T ht,
       (preserves_iff_closed_preimage (P := Q) (Q := D) _).mp hr T ht⟩

/-- An exact criterion even when the translated vocabularies overlap. -/
theorem combine_reflects_iff {B : Presentation.{u}} (base : B.J → J)
    (left : P.J → J) (right : Q.J → J) :
    Reflects B (combine P Q left right) base ↔ ∀ S, Closed B S →
      ∃ T : Set J, Closed P (left ⁻¹' T) ∧ Closed Q (right ⁻¹' T) ∧ base ⁻¹' T = S := by
  rw [reflects_iff_theory_expansion (P := B) (Q := combine P Q left right) base]
  constructor
  · intro h S hs
    obtain ⟨T, ht, eq⟩ := h S hs
    obtain ⟨hl,hr⟩ := (combine_closed_iff left right T).mp ht
    exact ⟨T, hl, hr, eq⟩
  · intro h S hs
    obtain ⟨T, hl, hr, eq⟩ := h S hs
    exact ⟨T, (combine_closed_iff left right T).mpr ⟨hl,hr⟩, eq⟩

/-- With private vocabularies every source closed theory expands: on the other
component we can take all judgments. This is independent of the installed rules. -/
theorem separated_reflects (P Q : Presentation.{u}) :
    Reflects P (combine P Q Sum.inl Sum.inr) Sum.inl ∧
    Reflects Q (combine P Q Sum.inl Sum.inr) Sum.inr := by
  constructor
  · apply (combine_reflects_iff (B := P) (P := P) (Q := Q) Sum.inl Sum.inl Sum.inr).mpr
    intro S hs
    let T : Set (P.J ⊕ Q.J) := {x | x.elim (fun p => p ∈ S) (fun _ => True)}
    exact ⟨T, hs, fun _ _ _ _ _ _ => trivial, Set.ext fun _ => Iff.rfl⟩
  · apply (combine_reflects_iff (B := Q) (P := P) (Q := Q) Sum.inr Sum.inl Sum.inr).mpr
    intro S hs
    let T : Set (P.J ⊕ Q.J) := {x | x.elim (fun _ => True) (fun q => q ∈ S)}
    exact ⟨T, fun _ _ _ _ _ _ => trivial, hs, Set.ext fun _ => Iff.rfl⟩

private theorem cite_hypotheses {K : Presentation} [DecidableEq K.J]
    (ordinary : ∀ p, K.side p = false) (Γ ps : List K.J) (included : ∀ p ∈ ps, p ∈ Γ) :
    ∃ kids, discharge (P := K) (lookup Γ []) ps kids = true := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons p rest ih =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (included p (List.mem_cons_self ..))
    obtain ⟨kids, ok⟩ := ih (fun q h => included q (List.mem_cons_of_mem _ h))
    exact ⟨Kid.hyp i :: kids, by simp [discharge,ordinary,lookup,hi,ok]⟩

/-- Duplicating an installed family leaves its old consequences unchanged. Retaining
the two rule origins nevertheless gives two different accepted one-node certificates
for every applicable primitive, even with the same child addresses. -/
theorem duplicated_rule_proofs (P : Presentation.{u}) [DecidableEq P.J]
    {r : P.R} {a : P.A} {ps : List P.J} {c : P.J} (inst : P.inst r a = some (ps,c)) :
    let K := combine P P id id
    let Γ := obligations P ps
    ∃ kids, let l : Node K := (Sum.inl (r,a),PUnit.unit,kids)
            let h : Node K := (Sum.inr (r,a),PUnit.unit,kids)
            l ≠ h ∧ check (P := K) Γ [l] (.node 0) c = true ∧ check (P := K) Γ [h] (.node 0) c = true := by
  let K := combine P P id id
  let Γ := obligations P ps
  obtain ⟨kids, dis⟩ := cite_hypotheses (K := K) (fun _ => rfl) Γ Γ (fun _ h => h)
  have accepted (tag : K.R) (hi : K.inst tag PUnit.unit = some (Γ,c)) :
      check (P := K) Γ [(tag,PUnit.unit,kids)] (.node 0) c = true := by
    simp only [check,run,hi,dis,ite_true]
    exact decide_eq_true rfl
  refine ⟨kids, ?_, accepted (Sum.inl (r,a)) ?_, accepted (Sum.inr (r,a)) ?_⟩
  · intro equality
    have same := congrArg (fun x : Node K => x.1) equality
    cases same
  · simp [K,Γ,combine,inst]
  · simp [K,Γ,combine,inst]

theorem duplicated_consequences (P : Presentation.{u}) (Γ : List P.J) (j : P.J) :
    Derivable (combine P P id id) Γ j ↔ Derivable P Γ j := by
  have same (T : Set P.J) : Closed (combine P P id id) T ↔ Closed P T := by
    exact (combine_closed_iff (P := P) (Q := P) id id T).trans and_self_iff
  exact ⟨fun d => ((same _).mpr (derived_closed P Γ)).contains (fun _ h => Derivable.hyp h) d,
    fun d => ((same _).mp (derived_closed (combine P P id id) Γ)).contains (fun _ h => Derivable.hyp h) d⟩

namespace Overlap

inductive Signal where | request | relay | answer
  deriving DecidableEq

def publicName : Bool → Signal
  | false => .request
  | true => .answer

def client : Presentation where
  J := Bool
  R := Empty
  A := Unit
  inst tag := nomatch tag
  side _ := false

def edge (a b : Signal) : Presentation where
  J := Signal
  R := Unit
  A := Unit
  inst _ _ := some ([a],b)
  side _ := false

private theorem edge_closed (a b : Signal) (T : Set Signal) :
    Closed (edge a b) T ↔ (a ∈ T → b ∈ T) := by
  constructor
  · intro h k
    apply h () () [a] b rfl
    intro x hx
    have same := List.mem_singleton.mp (mem_obligations.mp hx).1
    exact same ▸ k
  · rintro h _ _ _ _ hi children
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hi)
    exact h (children a (mem_obligations.mpr ⟨List.mem_cons_self, rfl⟩))

theorem client_preserves {Q : Presentation} (f : client.J → Q.J) : Preserves client Q f :=
  (implements_iff_preserves (P := client) (Q := Q) f).mp fun r => nomatch r

/-- The left component can expand any client theory by including the relay. -/
theorem left_reflects : Reflects client (edge .request .relay) publicName := by
  apply (reflects_iff_theory_expansion _).mpr
  intro S _
  let T : Set Signal := {x | match x with
    | .relay => True | .request => false ∈ S | .answer => true ∈ S}
  exact ⟨T, (edge_closed _ _ _).mpr (fun _ => trivial), Set.ext fun b => by cases b <;> rfl⟩

/-- The right component can expand any client theory by omitting the relay. -/
theorem right_reflects : Reflects client (edge .relay .answer) publicName := by
  apply (reflects_iff_theory_expansion _).mpr
  intro S _
  let T : Set Signal := {x | match x with
    | .relay => False | .request => false ∈ S | .answer => true ∈ S}
  exact ⟨T, (edge_closed _ _ _).mpr (fun h => h.elim), Set.ext fun b => by cases b <;> rfl⟩

/-- The same relay occurs in both components. Request alone now suffices for answer. -/
theorem combined_does_not_reflect :
    ¬ Reflects client (combine (edge .request .relay) (edge .relay .answer) id id) publicName := by
  intro h
  have closed : Closed client {b | b = false} := fun r => nomatch r
  obtain ⟨T, hl, hr, exactBase⟩ := (combine_reflects_iff (B := client) (P := edge .request .relay) (Q := edge .relay .answer) publicName id id).mp h _ closed
  have restrictAt (b : Bool) : publicName b ∈ T ↔ b = false := Set.ext_iff.mp exactBase b
  have request := (restrictAt false).mpr rfl
  have relay := (edge_closed _ _ T).mp hl request
  have answer := (edge_closed _ _ T).mp hr relay
  exact Bool.noConfusion ((restrictAt true).mp answer)

end Overlap
end Mettapedia.Logic.TierZero.PresentationTransport
