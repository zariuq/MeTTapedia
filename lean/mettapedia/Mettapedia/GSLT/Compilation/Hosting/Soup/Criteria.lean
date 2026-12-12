module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Correctness

/-!
# Criteria for the class

Sufficient conditions for `Presentation.Admissible`, on the similarity and on the reactions.

* **The similarity respects the bag former** (`Presentation.RespectsBag`): a term similar to the unit, to the empty
  bag or to a bag with a first member has the same form, with similar parts. Then similar terms have the same
  members and the same weight, and heating is determined (`Presentation.RespectsBag.heats_alike`,
  `Presentation.RespectsBag.heat_determined`).
* **A syntactic similarity** (`Similarity.Syntactic`: similar observations are equal) respects the bag former
  (`Presentation.respectsBag_of_syntactic`).
* **A member headed by a former other than the bag and the unit** (`BagFormer.Headed`) has only members as
  instances (`BagFormer.Headed.isMember`).
* **Rigid occurrences** (`rigidUnknowns`): the unknowns with no parameters that stand outside every binder and
  outside the arguments of every unknown. An instance of a term fixes them (`instantiate_rigid`), and the instance
  of a term depends only on the unknowns it mentions (`instantiate_congr`). So under a syntactic similarity a
  reaction is determined when every unknown its made members mention is rigid in a member it takes
  (`Presentation.determines_of_rigid`).
* **The class, for a syntactic similarity** (`Presentation.admissible_of_syntactic`): every sort has a closed term,
  every taken member is headed by a former other than the bag and the unit, and every unknown of a made member is
  rigid in a taken member.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)

variable {S : Signature}

/-! ## The unknowns of a term -/

section Unknowns

variable {V W : Type} {D : V → MetaArity S} {D' : W → MetaArity S}

mutual
/-- **The unknowns a term mentions.** -/
def mentioned : {Γ : Ctx S} → {s : S.Srt} → Term (signature S D) Γ s → List V
  | _, _, .var _ => []
  | _, _, .op (.inl _) args => mentionedArgs args
  | _, _, .op (.inr (.mk i)) args => i :: mentionedArgs args

/-- The unknowns a list of arguments mentions. -/
def mentionedArgs : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args (signature S D) as Γ → List V
  | _, _, .nil => []
  | _, _, .cons head tail => mentioned head ++ mentionedArgs tail
end

mutual
/-- **The rigid unknowns of a term**: the unknowns with no parameters that stand outside every binder and outside
the arguments of every unknown. -/
def rigidUnknowns : {Γ : Ctx S} → {s : S.Srt} → Term (signature S D) Γ s → List V
  | _, _, .var _ => []
  | _, _, .op (.inl _) args => rigidUnknownsArgs args
  | Γ, _, .op (.inr (.mk i)) _ => if Γ.isEmpty && (D i).1.isEmpty then [i] else []

/-- The rigid unknowns of a list of arguments. -/
def rigidUnknownsArgs : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args (signature S D) as Γ → List V
  | _, _, .nil => []
  | _, _, .cons head tail => rigidUnknowns head ++ rigidUnknownsArgs tail
end

mutual
/-- **The instance of a term depends only on the unknowns it mentions.** -/
theorem instantiate_congr (h h' : Assignment D D') :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S D) Γ s), (∀ i ∈ mentioned t, h i = h' i) →
      instantiate h t = instantiate h' t
  | _, _, .var _, _ => rfl
  | _, _, .op (.inl o) args, agree => by
      simp only [instantiate]
      rw [instantiateArgs_congr h h' args agree]
  | _, _, .op (.inr (.mk i)) args, agree => by
      simp only [instantiate]
      rw [instantiateArgs_congr h h' args fun j inside => agree j (List.mem_cons_of_mem _ inside),
        agree i List.mem_cons_self]

theorem instantiateArgs_congr (h h' : Assignment D D') :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S D) as Γ),
      (∀ i ∈ mentionedArgs args, h i = h' i) → instantiateArgs h args = instantiateArgs h' args
  | _, _, .nil, _ => rfl
  | _, _, .cons head tail, agree => by
      simp only [instantiateArgs]
      rw [instantiate_congr h h' head fun i inside => agree i (List.mem_append_left _ inside),
        instantiateArgs_congr h h' tail fun i inside => agree i (List.mem_append_right _ inside)]
end

/-- A substitution of a closed term into the empty context changes nothing. -/
theorem bind_closed_injective {T : Signature} {Δ Γ : Ctx T} {s : T.Srt} (emptyΔ : Δ = []) (emptyΓ : Γ = [])
    (σ σ' : Sub T Δ Γ) (u u' : Term T Δ s) (same : bind σ u = bind σ' u') : u = u' := by
  subst emptyΔ
  subst emptyΓ
  have identity : ∀ τ : Sub T [] [], τ = fun _ v => Term.var v := fun τ =>
    funext fun _ => funext fun v => nomatch v
  rw [identity σ, identity σ', bind_id, bind_id] at same
  exact same

mutual
/-- **An instance of a term fixes its rigid unknowns.** -/
theorem instantiate_rigid (h h' : Assignment D D') :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S D) Γ s), instantiate h t = instantiate h' t →
      ∀ i ∈ rigidUnknowns t, h i = h' i
  | _, _, .var _, _, _, inside => nomatch inside
  | _, _, .op (.inl o) args, same, i, inside => by
      simp only [instantiate] at same
      exact instantiateArgs_rigid h h' args (eq_of_heq (Term.op.inj same).2) i inside
  | Γ, _, .op (.inr (.mk j)) args, same, i, inside => by
      by_cases closed : (Γ.isEmpty && (D j).1.isEmpty) = true
      · have here : i ∈ [j] := by simpa [rigidUnknowns, closed] using inside
        have both : Γ.isEmpty = true ∧ (D j).1.isEmpty = true := by simpa using closed
        rw [List.mem_singleton.mp here]
        simp only [instantiate] at same
        exact bind_closed_injective (T := signature S D') (List.isEmpty_iff.mp both.2)
          (List.isEmpty_iff.mp both.1) _ _ _ _ same
      · simp [rigidUnknowns, closed] at inside

theorem instantiateArgs_rigid (h h' : Assignment D D') :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S D) as Γ),
      instantiateArgs h args = instantiateArgs h' args → ∀ i ∈ rigidUnknownsArgs args, h i = h' i
  | _, _, .nil, _, _, inside => nomatch inside
  | _, _, .cons head tail, same, i, inside => by
      simp only [instantiateArgs] at same
      obtain ⟨headSame, tailSame⟩ := Args.cons.inj same
      rcases List.mem_append.mp inside with inHead | inTail
      · exact instantiate_rigid h h' head headSame i inHead
      · exact instantiateArgs_rigid h h' tail tailSame i inTail
end

end Unknowns

/-! ## Members headed by a former -/

namespace BagFormer

variable (B : BagFormer S) {V : Type} {D : V → MetaArity S}

/-- **A term headed by a former other than the bag and the unit.** -/
def Headed (t : Term (signature S D) [] B.proc) : Prop :=
  ∃ (o : S.Op B.proc) (args : Args (signature S D) (S.arity o) []),
    t = Term.op (S := signature S D) (Sum.inl o) args ∧ o ≠ B.bag ∧ o ≠ B.unit

variable {B}

/-- **Every instance of a term headed by a former other than the bag and the unit is a member.** -/
theorem Headed.isMember {t : Term (signature S D) [] B.proc} (headed : B.Headed t)
    (h : Assignment D (noUnknowns S)) : B.IsMember (instantiate h t) := by
  obtain ⟨o, args, rfl, notBag, notUnit⟩ := headed
  have shape : instantiate h (Term.op (S := signature S D) (Sum.inl o) args) =
      Term.op (S := signature S (noUnknowns S)) (Sum.inl o) (instantiateArgs h args) := by
    simp only [instantiate]
  rw [shape]
  refine ⟨fun same => ?_, fun same => ?_, fun p l same => ?_⟩
  · unfold BagFormer.unitT at same
    exact notUnit (Sum.inl.inj (Term.op.inj same).1)
  · unfold BagFormer.bagT at same
    exact notBag (Sum.inl.inj (Term.op.inj same).1)
  · unfold BagFormer.bagT at same
    exact notBag (Sum.inl.inj (Term.op.inj same).1)

variable (B)

/-- Observations of the soup sort are equal only at equal terms. -/
theorem obs_injective {t t' : Term (signature S D) [] B.proc} (same : B.obs t = B.obs t') : t = t' := by
  have inner := eq_of_heq (Sigma.mk.inj same).2
  exact eq_of_heq (Sigma.mk.inj inner).2

end BagFormer

/-! ## Similarities -/

/-- **A similarity is syntactic** when similar observations are equal. -/
def Similarity.Syntactic (K : Similarity S) : Prop :=
  ∀ o o' : Observation S (noUnknowns S), K.similar o o' → o = o'

namespace Presentation

variable (P : Presentation S)

/-- Under a syntactic similarity, similar terms are equal. -/
theorem similar_eq (syntactic : P.similarity.Syntactic) {u v : ClosedTerm S P.former.proc}
    (similar : P.Similar u v) : u = v :=
  P.former.obs_injective (syntactic _ _ similar)

/-- **The similarity respects the bag former**: a term similar to the unit, to the empty bag or to a bag with a
first member has the same form, with similar parts. -/
structure RespectsBag : Prop where
  unit_inv : ∀ {u : ClosedTerm S P.former.proc}, P.Similar u P.former.unitT → u = P.former.unitT
  nil_inv : ∀ {u : ClosedTerm S P.former.proc}, P.Similar u (P.former.bagT P.former.nilT) →
    u = P.former.bagT P.former.nilT
  cons_inv : ∀ {u a : ClosedTerm S P.former.proc} {l : ClosedTerm S P.former.list},
    P.Similar u (P.former.bagT (P.former.consT a l)) →
      ∃ (a' : ClosedTerm S P.former.proc) (l' : ClosedTerm S P.former.list),
        u = P.former.bagT (P.former.consT a' l') ∧ P.Similar a' a ∧
          P.Similar (P.former.bagT l') (P.former.bagT l)

/-- **A syntactic similarity respects the bag former.** -/
theorem respectsBag_of_syntactic (syntactic : P.similarity.Syntactic) : P.RespectsBag where
  unit_inv similar := P.similar_eq syntactic similar
  nil_inv similar := P.similar_eq syntactic similar
  cons_inv {_ a l} similar := ⟨a, l, P.similar_eq syntactic similar, P.similar_refl _, P.similar_refl _⟩

/-- **Under a syntactic similarity, a reaction is determined** when every unknown its made members mention is
rigid in a member it takes. -/
theorem determines_of_rigid (syntactic : P.similarity.Syntactic) (x : Reaction S P.former.proc)
    (bound : ∀ u ∈ x.make, ∀ i ∈ mentioned u, ∃ t ∈ x.take, i ∈ rigidUnknowns t) : P.Determines x := by
  intro h h' alike u inside
  have agree : ∀ i ∈ mentioned u, h i = h' i := fun i mentionedIn => by
    obtain ⟨t, inTake, rigid⟩ := bound u inside i mentionedIn
    exact instantiate_rigid h h' t (P.similar_eq syntactic (alike t inTake)) i rigid
  rw [instantiate_congr h h' u agree]
  exact P.similar_refl _

namespace RespectsBag

variable {P}
variable (respects : P.RespectsBag)

include respects

/-- **Similar terms heat alike**: they have the same members and the same weight. -/
theorem heats_alike : ∀ (n : ℕ) {u v : ClosedTerm S P.former.proc}, P.former.weight v < n → P.Similar u v →
    P.soup u = P.soup v ∧ P.former.weight u = P.former.weight v
  | 0, _, _, below, _ => absurd below (Nat.not_lt_zero _)
  | n + 1, u, v, below, similar => by
      rcases P.former.shape v with rfl | rfl | ⟨a, l, rfl⟩ | isMember
      · rw [respects.unit_inv similar]
        exact ⟨rfl, rfl⟩
      · rw [respects.nil_inv similar]
        exact ⟨rfl, rfl⟩
      · obtain ⟨a', l', rfl, onFirst, onRest⟩ := respects.cons_inv similar
        rw [P.former.weight_bagT_consT] at below
        obtain ⟨soupFirst, weightFirst⟩ := heats_alike n (by omega) onFirst
        obtain ⟨soupRest, weightRest⟩ := heats_alike n (by omega) onRest
        rw [P.soup_bagT_consT, P.soup_bagT_consT, P.former.weight_bagT_consT, P.former.weight_bagT_consT,
          soupFirst, soupRest, weightFirst, weightRest]
        exact ⟨rfl, rfl⟩
      · have uMember : P.former.IsMember u := by
          rcases P.former.shape u with rfl | rfl | ⟨a, l, rfl⟩ | uMember
          · exact absurd (respects.unit_inv similar.symm) isMember.1
          · exact absurd (respects.nil_inv similar.symm) isMember.2.1
          · obtain ⟨a', l', same, -, -⟩ := respects.cons_inv similar.symm
            exact absurd same (isMember.2.2 a' l')
          · exact uMember
        rw [P.soup_of_isMember uMember, P.soup_of_isMember isMember, uMember.weight_eq, isMember.weight_eq,
          P.classOf_eq_iff.mpr similar]
        exact ⟨rfl, rfl⟩

theorem members_alike {u v : ClosedTerm S P.former.proc} (similar : P.Similar u v) : P.soup u = P.soup v :=
  (respects.heats_alike _ (Nat.lt_succ_self _) similar).1

theorem weight_alike {u v : ClosedTerm S P.former.proc} (similar : P.Similar u v) :
    P.former.weight u = P.former.weight v :=
  (respects.heats_alike _ (Nat.lt_succ_self _) similar).2

/-- **Heating is determined.** -/
theorem heat_determined : P.Determines P.former.heat := by
  intro h h' alike u inside
  obtain ⟨a, l, take, make⟩ := P.former.heat_instance h
  obtain ⟨a', l', take', make'⟩ := P.former.heat_instance h'
  have onBag : P.Similar (P.former.bagT (P.former.consT a l)) (P.former.bagT (P.former.consT a' l')) :=
    (congrArg₂ P.Similar (List.cons.inj take).1 (List.cons.inj take').1).mp
      (alike P.former.heatTake List.mem_cons_self)
  obtain ⟨a'', l'', same, onFirst, onRest⟩ := respects.cons_inv onBag
  obtain ⟨rfl, rfl⟩ := P.former.consT_injective (P.former.bagT_injective same)
  rcases List.mem_cons.mp inside with rfl | inside
  · exact (congrArg₂ P.Similar (List.cons.inj make).1 (List.cons.inj make').1).mpr onFirst
  · rw [List.mem_singleton.mp inside]
    exact (congrArg₂ P.Similar (List.cons.inj (List.cons.inj make).2).1
      (List.cons.inj (List.cons.inj make').2).1).mpr onRest

/-- **The class, for a similarity that respects the bag former.** -/
theorem admissible (inhabited : ∀ s : S.Srt, Nonempty (ClosedTerm S s))
    (takes_members : ∀ x ∈ P.reactions, ∀ (h : Grounding S x.frame), ∀ t ∈ x.take,
      P.former.IsMember (instantiate h t))
    (determined : ∀ x ∈ P.reactions, P.Determines x) : P.Admissible :=
  ⟨inhabited, respects.members_alike, respects.weight_alike, respects.heat_determined, takes_members,
    determined⟩

end RespectsBag

/-- **The class, for a syntactic similarity**: every sort has a closed term, every taken member is headed by a
former other than the bag and the unit, and every unknown of a made member is rigid in a taken member. -/
theorem admissible_of_syntactic (syntactic : P.similarity.Syntactic)
    (inhabited : ∀ s : S.Srt, Nonempty (ClosedTerm S s))
    (headed : ∀ x ∈ P.reactions, ∀ t ∈ x.take, P.former.Headed t)
    (bound : ∀ x ∈ P.reactions, ∀ u ∈ x.make, ∀ i ∈ mentioned u, ∃ t ∈ x.take, i ∈ rigidUnknowns t) :
    P.Admissible :=
  (P.respectsBag_of_syntactic syntactic).admissible inhabited
    (fun x member h t inside => (headed x member t inside).isMember h)
    (fun x member => P.determines_of_rigid syntactic x (bound x member))

end Presentation

#print axioms instantiate_congr
#print axioms instantiate_rigid
#print axioms BagFormer.Headed.isMember
#print axioms Presentation.RespectsBag.heats_alike
#print axioms Presentation.RespectsBag.heat_determined
#print axioms Presentation.admissible_of_syntactic

end Mettapedia.GSLT.Compilation.Hosting.Soup
