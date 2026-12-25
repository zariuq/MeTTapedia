module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseReading

/-!
# Clauses up to renaming, literal order and orientation

`covers D C` searches a renaming of the variables of `D` and then checks that the renamed clause is
`C` up to the order of its literals and the orientation of its equations. Only the final check
matters for correctness. `sameClauses` compares two clause lists in both directions; such lists have
the same models (`valid_iff_of_sameClauses`) and the same ground instances
(`groundSet_eq_of_sameClauses`). `coversFirst` in addition matches the first literals, which is where
a run marks its selection (`out_of_coversFirst`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses (T)

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

/-! ## Equality of terms -/

mutual
def same : Tm → Tm → Bool
  | .var x, .var y => x == y
  | .app f as, .app g bs => f == g && sames as bs
  | _, _ => false
def sames : List Tm → List Tm → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sames as bs
  | _, _ => false
end

mutual
theorem same_sound : ∀ {a b : Tm}, same a b = true → a = b
  | .var x, .var y, h => by rw [show x = y by simpa [same] using h]
  | .app f as, .app g bs, h => by
      simp only [same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, sames_sound h.2]
  | .var _, .app _ _, h => by simp [same] at h
  | .app _ _, .var _, h => by simp [same] at h
theorem sames_sound : ∀ {as bs : List Tm}, sames as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [sames, Bool.and_eq_true] at h
      rw [same_sound h.1, sames_sound h.2]
  | [], _ :: _, h => by simp [sames] at h
  | _ :: _, [], h => by simp [sames] at h
end

def flip : Literal → Literal
  | .eq q a b => .eq q b a
  | l => l

def sameLiteral : Literal → Literal → Bool
  | .eq q a b, .eq q' a' b' => q == q' && same a a' && same b b'
  | .rel q p as, .rel q' p' as' => q == q' && p == p' && sames as as'
  | _, _ => false

theorem sameLiteral_sound {l k : Literal} (h : sameLiteral l k = true) : l = k := by
  cases l <;> cases k <;> simp only [sameLiteral, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  · rw [h.1.1, same_sound h.1.2, same_sound h.2]
  · rw [h.1.1, h.1.2, sames_sound h.2]

/-- Equal up to orientation. -/
def alike (l k : Literal) : Bool := sameLiteral l k || sameLiteral (flip l) k

/-! ## Renaming -/

mutual
def rename (σ : Name → Name) : Tm → Tm
  | .var x => .var (σ x)
  | .app f args => .app f (renames σ args)
def renames (σ : Name → Name) : List Tm → List Tm
  | [] => []
  | t :: ts => rename σ t :: renames σ ts
end

def renameLiteral (σ : Name → Name) : Literal → Literal
  | .eq q a b => .eq q (rename σ a) (rename σ b)
  | .rel q p args => .rel q p (renames σ args)

section Semantics

variable (M : Interp) (σ : Name → Name) (ρ : Name → M.D)

mutual
theorem eval_rename : ∀ t : Tm, eval M ρ (rename σ t) = eval M (fun x => ρ (σ x)) t
  | .var x => by simp [rename, eval]
  | .app f args => by simp only [rename, eval, evals_renames args]
theorem evals_renames : ∀ ts : List Tm, evals M ρ (renames σ ts) = evals M (fun x => ρ (σ x)) ts
  | [] => rfl
  | t :: ts => by simp only [renames, evals, eval_rename t, evals_renames ts]
end

theorem holds_rename (l : Literal) :
    holds M ρ (renameLiteral σ l) ↔ holds M (fun x => ρ (σ x)) l := by
  cases l with
  | eq q a b => cases q <;> simp only [renameLiteral, holds, eval_rename]
  | rel q p args => cases q <;> simp only [renameLiteral, holds, evals_renames]

theorem holds_alike {l k : Literal} (h : alike l k = true) : holds M ρ l ↔ holds M ρ k := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [sameLiteral_sound h]
  · rw [← sameLiteral_sound h]
    cases l with
    | eq q a b =>
      cases q
      · exact ⟨Ne.symm, Ne.symm⟩
      · exact ⟨Eq.symm, Eq.symm⟩
    | rel q p args => rfl

end Semantics

theorem ground_rename (σ : Name → Name) (θ : Name → T) (l : Literal) :
    groundLiteral θ (renameLiteral σ l) = groundLiteral (fun x => θ (σ x)) l := by
  cases l with
  | eq q a b =>
    show Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Lit.make _ _ _ = _
    rw [eval_rename termInterp σ θ a, eval_rename termInterp σ θ b]; rfl
  | rel q p args =>
    simp only [renameLiteral, groundLiteral]
    rw [evals_renames termInterp σ θ args]

theorem ground_alike {l k : Literal} (θ : Name → T) (h : alike l k = true) :
    groundLiteral θ l = groundLiteral θ k := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [sameLiteral_sound h]
  · rw [← sameLiteral_sound h]
    cases l with
    | eq q a b =>
      exact Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Lit.ext
        (max_comm _ _) rfl (min_comm _ _)
    | rel q p args => rfl

/-! ## Clauses as multisets of literals -/

/-- Remove one literal alike `l`. -/
def removeAlike (l : Literal) : List Literal → Option (List Literal)
  | [] => none
  | k :: ks => if alike l k then some ks else (removeAlike l ks).map (k :: ·)

def sameUpTo : List Literal → List Literal → Bool
  | [], C => C.isEmpty
  | l :: ls, C => match removeAlike l C with
      | some C' => sameUpTo ls C'
      | none => false

theorem removeAlike_sound {l : Literal} : ∀ {C C' : List Literal}, removeAlike l C = some C' →
    ∃ k, alike l k = true ∧ C.Perm (k :: C')
  | [], _, h => by cases h
  | k :: ks, C', h => by
      unfold removeAlike at h
      split at h
      · next hk => cases h; exact ⟨k, hk, .refl _⟩
      · cases hr : removeAlike l ks with
        | none => rw [hr] at h; cases h
        | some r =>
          rw [hr] at h
          cases h
          obtain ⟨k', h1, h2⟩ := removeAlike_sound hr
          exact ⟨k', h1, (h2.cons k).trans (.swap k' k r)⟩

theorem sameUpTo_holds (M : Interp) (ρ : Name → M.D) : ∀ {C D : List Literal},
    sameUpTo C D = true → ((∃ l ∈ C, holds M ρ l) ↔ ∃ l ∈ D, holds M ρ l)
  | [], D, h => by
      have : D = [] := by simpa [sameUpTo] using h
      rw [this]
  | l :: ls, D, h => by
      unfold sameUpTo at h
      split at h
      · next C' hr =>
        obtain ⟨k, hk, hp⟩ := removeAlike_sound hr
        have ih := sameUpTo_holds M ρ h
        have perm : (∃ l ∈ D, holds M ρ l) ↔ ∃ l ∈ k :: C', holds M ρ l :=
          ⟨fun ⟨l, hl, hh⟩ => ⟨l, hp.subset hl, hh⟩, fun ⟨l, hl, hh⟩ => ⟨l, hp.symm.subset hl, hh⟩⟩
        rw [perm]
        simp only [List.exists_mem_cons_iff, holds_alike M ρ hk, ih]
      · cases h

theorem sameUpTo_ground (θ : Name → T) : ∀ {C D : List Literal}, sameUpTo C D = true →
    groundBody θ C = groundBody θ D
  | [], D, h => by
      have : D = [] := by simpa [sameUpTo] using h
      rw [this]
  | l :: ls, D, h => by
      unfold sameUpTo at h
      split at h
      · next C' hr =>
        obtain ⟨k, hk, hp⟩ := removeAlike_sound hr
        have ih := sameUpTo_ground θ h
        have perm : groundBody θ D = groundBody θ (k :: C') := Multiset.coe_eq_coe.mpr (hp.map _)
        rw [perm]
        show groundLiteral θ l ::ₘ groundBody θ ls = groundLiteral θ k ::ₘ groundBody θ C'
        rw [ground_alike θ hk, ih]
      · cases h

/-! ## Searching the renaming -/

abbrev Ren := List (Name × Name)

def look (σ : Ren) (x : Name) : Name :=
  match σ.find? fun p => p.1 == x with
  | some p => p.2
  | none => x

mutual
def matchTm : Tm → Tm → Ren → Option Ren
  | .var x, .var y, σ => match σ.find? fun p => p.1 == x with
      | some p => if p.2 = y then some σ else none
      | none => some ((x, y) :: σ)
  | .app f as, .app g bs, σ => if f = g then matchTms as bs σ else none
  | _, _, _ => none
def matchTms : List Tm → List Tm → Ren → Option Ren
  | [], [], σ => some σ
  | a :: as, b :: bs, σ => (matchTm a b σ).bind (matchTms as bs)
  | _, _, _ => none
end

def matchLiteral : Literal → Literal → Ren → Option Ren
  | .eq q a b, .eq q' a' b', σ => if q = q' then (matchTm a a' σ).bind (matchTm b b') else none
  | .rel q p as, .rel q' p' as', σ => if q = q' ∧ p = p' then matchTms as as' σ else none
  | _, _, _ => none

/-- Each element with the remaining ones. -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: as => (a, as) :: (picks as).map fun p => (p.1, a :: p.2)

def matchBody : List Literal → List Literal → Ren → List Ren
  | [], [], σ => [σ]
  | l :: ls, C, σ => (picks C).flatMap fun p =>
      ((matchLiteral l p.1 σ).toList ++ (matchLiteral (flip l) p.1 σ).toList).flatMap
        (matchBody ls p.2)
  | _, _, _ => []

/-- `C` is a renamed form of `D`, up to order and orientation. -/
def covers (D C : List Literal) : Bool :=
  (matchBody D C []).any fun σ => sameUpTo (D.map (renameLiteral (look σ))) C

/-- As `covers`, with corresponding first literals. -/
def coversFirst : List Literal → List Literal → Bool
  | d :: D, c :: C =>
      ((matchLiteral d c []).toList ++ (matchLiteral (flip d) c []).toList).any fun σ₀ =>
        (matchBody D C σ₀).any fun σ => alike (renameLiteral (look σ) d) c &&
          sameUpTo (D.map (renameLiteral (look σ))) C
  | _, _ => false

theorem covers_sound {D C : List Literal} (h : covers D C = true) :
    ∃ σ : Name → Name, sameUpTo (D.map (renameLiteral σ)) C = true := by
  obtain ⟨σ, _, hσ⟩ := List.any_eq_true.mp h
  exact ⟨look σ, hσ⟩

theorem valid_of_covers (M : Interp) {D C : List Literal} (h : covers D C = true) (hD : valid M D) :
    valid M C := by
  obtain ⟨σ, hσ⟩ := covers_sound h
  intro ρ
  obtain ⟨l, hl, hh⟩ := hD fun x => ρ (σ x)
  exact (sameUpTo_holds M ρ hσ).mp ⟨_, List.mem_map_of_mem hl, (holds_rename M σ ρ l).mpr hh⟩

theorem ground_map_rename (σ : Name → Name) (θ : Name → T) (D : List Literal) :
    groundBody θ (D.map (renameLiteral σ)) = groundBody (fun x => θ (σ x)) D := by
  simp only [groundBody, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => ground_rename σ θ l

theorem ground_of_covers {D C : List Literal} (h : covers D C = true) (θ : Name → T) :
    ∃ σ : Name → Name, groundBody θ C = groundBody (fun x => θ (σ x)) D := by
  obtain ⟨σ, hσ⟩ := covers_sound h
  exact ⟨σ, (sameUpTo_ground θ hσ).symm.trans (ground_map_rename σ θ D)⟩

/-- The two lists contain the same clauses up to renaming, order and orientation. -/
def sameClauses (Ds Cs : List (List Literal)) : Bool :=
  Cs.all (fun C => Ds.any fun D => covers D C) && Ds.all fun D => Cs.any fun C => covers C D

theorem valid_iff_of_sameClauses (M : Interp) {Ds Cs : List (List Literal)}
    (h : sameClauses Ds Cs = true) : (∀ D ∈ Ds, valid M D) ↔ ∀ C ∈ Cs, valid M C := by
  simp only [sameClauses, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  constructor
  · intro hD C hC
    obtain ⟨D, hDm, hc⟩ := h.1 C hC
    exact valid_of_covers M hc (hD D hDm)
  · intro hC D hD
    obtain ⟨C, hCm, hc⟩ := h.2 D hD
    exact valid_of_covers M hc (hC C hCm)

theorem groundSet_eq_of_sameClauses {Ds Cs : List (List Literal)} (h : sameClauses Ds Cs = true) :
    groundSet Ds = groundSet Cs := by
  simp only [sameClauses, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  ext G
  constructor
  · rintro ⟨D, hD, θ, hθ, rfl⟩
    obtain ⟨C, hCm, hc⟩ := h.2 D hD
    obtain ⟨σ, hσ⟩ := ground_of_covers hc θ
    exact ⟨C, hCm, _, fun x => hθ (σ x), hσ⟩
  · rintro ⟨C, hC, θ, hθ, rfl⟩
    obtain ⟨D, hDm, hc⟩ := h.1 C hC
    obtain ⟨σ, hσ⟩ := ground_of_covers hc θ
    exact ⟨D, hDm, _, fun x => hθ (σ x), hσ⟩

theorem selectedFirst_alike (θ : Name → T) {l k : Literal} (C D : List Literal)
    (h : alike l k = true) : selectedFirst θ (l :: C) = selectedFirst θ (k :: D) := by
  have g := ground_alike θ h
  rcases Bool.or_eq_true_iff.mp h with h | h <;> have e := sameLiteral_sound h <;> subst e
  · cases l with
    | eq q _ _ => cases q <;> rfl
    | rel q _ _ => cases q <;> rfl
  · cases l with
    | eq q a b => cases q <;> first | rfl | exact congrArg some g
    | rel q _ _ => cases q <;> rfl

theorem selectedFirst_rename (σ : Name → Name) (θ : Name → T) (l : Literal) (C D : List Literal) :
    selectedFirst θ (renameLiteral σ l :: C) = selectedFirst (fun x => θ (σ x)) (l :: D) := by
  have g := ground_rename σ θ l
  cases l with
  | eq q a b => cases q <;> first | rfl | exact congrArg some g
  | rel q p args => cases q <;> first | rfl | exact congrArg some g

/-- **A marked first literal has the role assumed in the saturation proof**: every data instance of
the clause is in the saturated set, with that literal selected if it is negative. -/
theorem out_of_coversFirst {S : System} {C : List Literal}
    (h : ((outBodies S).any fun D => coversFirst D C) = true) {θ : Name → T}
    (hθ : ∀ x, Clauses.Data (θ x)) : Clauses.Out S (groundBody θ C) (selectedFirst θ C) := by
  obtain ⟨D, hD, h⟩ := List.any_eq_true.mp h
  cases D with
  | nil => simp [coversFirst] at h
  | cons d D =>
    cases C with
    | nil => simp [coversFirst] at h
    | cons c C =>
      obtain ⟨σ₀, _, h⟩ := List.any_eq_true.mp h
      obtain ⟨σ, _, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at h
      have out := out_of_schema S hD fun x => hθ (look σ x)
      have e1 : groundBody θ (c :: C) = groundBody (fun x => θ (look σ x)) (d :: D) := by
        show groundLiteral θ c ::ₘ groundBody θ C = groundLiteral _ d ::ₘ groundBody _ D
        rw [← ground_alike θ h.1, ground_rename, ← sameUpTo_ground θ h.2, ground_map_rename]
      have e2 : selectedFirst θ (c :: C) = selectedFirst (fun x => θ (look σ x)) (d :: D) := by
        rw [← selectedFirst_alike θ (D.map (renameLiteral (look σ))) C h.1, selectedFirst_rename _ _ d _ D]
      rw [e1, e2]
      exact out

#print axioms valid_iff_of_sameClauses
#print axioms groundSet_eq_of_sameClauses
#print axioms out_of_coversFirst

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading
