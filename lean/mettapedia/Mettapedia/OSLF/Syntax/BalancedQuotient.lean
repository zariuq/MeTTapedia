module

public import Mettapedia.OSLF.Syntax.BalancedEquations
public import Mettapedia.OSLF.Syntax.ContextualLinearSubstitution

/-!
# Multiplicities and one-hole contexts modulo balanced equations

Balance exactly characterizes descent of the numeric hole count in all
scopes. Structural linear contexts identified by the equations on their
representations are equivalent to the classes with hole count one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Occurrences

variable {S : Signature} {M : List (MetaArity S)} {E : List (EqAxiom S M)}
  {Γ Δ : Ctx S} {c s : S.Srt} (h : Balanced E)

def profileQ : TermQ E Γ s → Weights Γ :=
  Quotient.lift profile (fun _ _ eq => balanced_iff.mp h eq)

def countVarQ (x : Var Γ c) (t : TermQ E Γ s) : ℕ := profileQ h t c x

def holeCountQ (K : TermQ E (c :: Γ) s) : ℕ := countVarQ h .zero K

@[simp] theorem countVarQ_mk (x : Var Γ c) (t : Term S Γ s) :
    countVarQ h x (Quotient.mk _ t) = countVar x t := rfl

@[simp] theorem holeCountQ_mk (K : Term S (c :: Γ) s) :
    holeCountQ h (Quotient.mk _ K) = holeCount K := rfl

theorem descends_iff : Balanced E ↔
    ∃ uses : ∀ (Γ : Ctx S) (c s : S.Srt), TermQ E (c :: Γ) s → ℕ,
      ∀ Γ c s (K : Term S (c :: Γ) s), uses Γ c s (Quotient.mk _ K) = holeCount K := by
  constructor
  · exact fun balance => ⟨fun _ _ _ => holeCountQ balance,fun _ _ _ _ => rfl⟩
  · rintro ⟨uses,spec⟩
    apply balanced_iff_holes.mpr
    intro Γ c s K L eq
    rw [← spec Γ c s K,← spec Γ c s L]
    exact congrArg (uses Γ c s) (Quotient.sound eq)

theorem countVarQ_bindQ (σ : Sub S Γ Δ) (x : Var Δ c) (t : TermQ E Γ s) :
    countVarQ h x (bindQ σ t) = dot (profileQ h t) (column σ x) := by
  induction t using Quotient.inductionOn with
  | _ t => exact count_bind σ x t

theorem countVarQ_instQ (x : Var Γ c) {d : S.Srt} (K : TermQ E (d :: Γ) s) (r : TermQ E Γ d) :
    countVarQ h x (instQ K r) = countVarQ h (.succ x) K + holeCountQ h K * countVarQ h x r := by
  induction K using Quotient.inductionOn with
  | _ K =>
    induction r using Quotient.inductionOn with
    | _ r => exact count_inst x K r

theorem holeCountQ_lift (σ : Sub S Γ Δ) (K : TermQ E (c :: Γ) s) :
    holeCountQ h (bindQ (liftSub σ [c]) K) = holeCountQ h K := by
  induction K using Quotient.inductionOn with
  | _ K => exact holeCount_lift σ K

/-- A class is linear exactly when it has a structural representative. -/
theorem one_iff (K : TermQ E (c :: Γ) s) :
    holeCountQ h K = 1 ↔ ∃ L : LinCtx S c Γ s, Quotient.mk _ L.toTerm = K := by
  constructor
  · induction K using Quotient.inductionOn with
    | _ t =>
      intro one
      obtain ⟨L,eq⟩ := LinCtx.exists_linCtx_of_holeCount t one
      exact ⟨L,congrArg (Quotient.mk _) eq⟩
  · rintro ⟨L,rfl⟩
    exact LinCtx.holeCount_toTerm L

def contextSetoid (E : List (EqAxiom S M)) (Γ : Ctx S) (c s : S.Srt) : Setoid (LinCtx S c Γ s) :=
  Setoid.comap LinCtx.toTerm (eqSetoid E (c :: Γ) s)

abbrev OneHole (Γ : Ctx S) (c s : S.Srt) := {K : TermQ E (c :: Γ) s // holeCountQ h K = 1}

/-- Forget the chosen structural representation while retaining its unique use. -/
def classOf : Quotient (contextSetoid E Γ c s) → OneHole h Γ c s :=
  Quotient.lift (fun L => ⟨Quotient.mk _ L.toTerm,LinCtx.holeCount_toTerm L⟩)
    (fun _ _ eq => Subtype.ext (Quotient.sound eq))

theorem classOf_bijective : Function.Bijective (classOf (Γ := Γ) (c := c) (s := s) h) := by
  constructor
  · intro K L
    induction K using Quotient.inductionOn with
    | _ K =>
      induction L using Quotient.inductionOn with
      | _ L =>
        intro eq
        have same : (Quotient.mk (eqSetoid E _ _) K.toTerm) = Quotient.mk _ L.toTerm :=
          congrArg Subtype.val eq
        have related := Quotient.exact same
        exact Quotient.sound related
  · rintro ⟨K,one⟩
    obtain ⟨L,eq⟩ := (one_iff h K).mp one
    exact ⟨Quotient.mk _ L,Subtype.ext eq⟩

noncomputable def linearEquiv : Quotient (contextSetoid E Γ c s) ≃ OneHole h Γ c s :=
  Equiv.ofBijective _ (classOf_bijective h)

namespace OneHole

def substitute (σ : Sub S Γ Δ) (K : OneHole h Γ c s) : OneHole h Δ c s :=
  ⟨bindQ (liftSub σ [c]) K.val,(holeCountQ_lift h σ K.val).trans K.property⟩

def plug (K : OneHole h Γ c s) (r : TermQ E Γ c) : TermQ E Γ s := instQ K.val r

theorem plug_substitute (K : OneHole h Γ c s) (r : TermQ E Γ c) (σ : Sub S Γ Δ) :
    bindQ σ (plug h K r) = plug h (substitute h σ K) (bindQ σ r) := by
  obtain ⟨K,one⟩ := K
  induction K using Quotient.inductionOn with
  | _ K =>
    induction r using Quotient.inductionOn with
    | _ r => exact congrArg (Quotient.mk _) (ContextualLinearSubstitution.bind_inst σ K r)

theorem count_plug {a : S.Srt} (x : Var Γ a) (K : OneHole h Γ c s) (r : TermQ E Γ c) :
    countVarQ h x (plug h K r) = countVarQ h (.succ x) K.val + countVarQ h x r := by
  rw [plug,countVarQ_instQ,K.property,one_mul]

end OneHole

end Mettapedia.OSLF.Binding.Occurrences
