module

public import Mettapedia.OSLF.Syntax.ScopedPartTransfer
public import Mettapedia.OSLF.Syntax.BindingScopeEqualizerFinite

/-!
# The smallest parameter context for a disagreement

The positions occurring on either side are the equalizer of two
computable renamings into a doubled context. This yields a selected
spine with an actual partial inverse, not just a count of the slots
that a shared parameter will need.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DisagreementScope

variable {S : Signature} {Γ Δ : Ctx S} {s : S.Srt} (x y : Term S Γ s)

def first (Γ : Ctx S) : Ren S Γ (Γ ++ Γ) := fun _ v => injPrefix Γ v

def second : Ren S Γ (Γ ++ Γ) :=
  fun _ v => if countVar v x + countVar v y = 0 then weakenVar Γ v else injPrefix Γ v

theorem unused (c : S.Srt) (v : Var Γ c) :
    first (S := S) Γ c v ≠ second x y c v ↔ countVar v x = 0 ∧ countVar v y = 0 := by
  unfold first second
  split
  · rename_i h
    exact iff_of_true (injPrefix_ne_weakenVar _ _ _) (by omega)
  · rename_i h
    simp [show ¬(countVar v x = 0 ∧ countVar v y = 0) by omega]

def picked := ScopeEqualizer.Finite.build (first (S := S) Γ) (second x y)

theorem omitted (c : S.Srt) (v : Var Γ c) :
    (picked x y).strengthener.un c v = none ↔ countVar v x = 0 ∧ countVar v y = 0 := by
  rw [← unused]
  change (picked x y).recognize c v = none ↔ _
  unfold ScopeEqualizer.recognize
  split <;> simp_all

def Stores {rho : Ren S Δ Γ} (i : Strengthener rho) : Prop :=
  (∃ a, strengthenT i x = some a) ∧ (∃ b, strengthenT i y = some b)

theorem stores_iff {rho : Ren S Δ Γ} (i : Strengthener rho) :
    Stores x y i ↔ ∀ c v, i.un c v = none → (picked x y).strengthener.un c v = none := by
  rw [Stores, PartTransfer.recovers_iff_covered, PartTransfer.recovers_iff_covered]
  constructor
  · exact fun ⟨l,r⟩ c v h => (omitted x y c v).mpr ⟨l c v h, r c v h⟩
  · intro h
    exact ⟨fun c v absent => ((omitted x y c v).mp (h c v absent)).1,
           fun c v absent => ((omitted x y c v).mp (h c v absent)).2⟩

theorem gets_both : Stores x y (picked x y).strengthener :=
  (stores_iff x y _).mpr fun _ _ h => h

theorem reconstructed :
    ∃! pair : Term S (picked x y).context s × Term S (picked x y).context s,
      rename (picked x y).inclusion pair.1 = x ∧ rename (picked x y).inclusion pair.2 = y := by
  let i := (picked x y).strengthener
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := gets_both x y
  have ea := rename_strengthenT i x a ha
  have eb := rename_strengthenT i y b hb
  refine ⟨(a,b), ⟨ea,eb⟩, ?_⟩
  rintro ⟨u,v⟩ ⟨left,right⟩
  exact Prod.ext (rename_injective i (left.trans ea.symm))
    (rename_injective i (right.trans eb.symm))

/-- Every sufficient interface contains the selected spine, uniquely
and slot by slot. Extra positions need not be dropped globally. -/
theorem least {rho : Ren S Δ Γ} (i : Strengthener rho) (holds : Stores x y i) :
    ∃! inject : Ren S (picked x y).context Δ,
      ∀ c v, rho c (inject c v) = (picked x y).inclusion c v := by
  have required : ∀ c v, (i.un c ((picked x y).inclusion c v)).isSome := by
    intro c v
    cases e : i.un c ((picked x y).inclusion c v) with
    | none =>
      have bad := (stores_iff x y i).mp holds c _ e
      rw [(picked x y).strengthener.un_rho] at bad
      contradiction
    | some => rfl
  let f : Ren S (picked x y).context Δ :=
    fun c v => (i.un c ((picked x y).inclusion c v)).get (required c v)
  have project : ∀ c v, rho c (f c v) = (picked x y).inclusion c v :=
    fun c v => i.rho_un _ _ _ (Option.some_get (required c v)).symm
  refine ⟨f, project, ?_⟩
  intro g same
  funext c v
  have eq := congrArg (i.un c) ((same c v).trans (project c v).symm)
  rw [i.un_rho, i.un_rho] at eq
  exact Option.some.inj eq

end Mettapedia.OSLF.Binding.DisagreementScope
