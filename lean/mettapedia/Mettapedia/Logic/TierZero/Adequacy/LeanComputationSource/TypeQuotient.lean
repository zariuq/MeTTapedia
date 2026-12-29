module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeFormation

/-!
# Universe formation of the four quotient signatures

The type former and constructor use the quotient sort of the
current revision. The lift uses the declared equality on the
target, in the second universe. Induction uses the motive on the
quotient itself. None of the four checks uses the computation law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives)
open RevisionProducts (Formed)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)

namespace TypeFormation

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {u : VLevel}

theorem bind {A B : Expr} (dom : Formed t s U Γ A) (range : Formed t s U (.cdecl A :: Γ) B) :
    Formed t s U Γ (.forallE A B) := by
  obtain ⟨_,a⟩ := dom
  obtain ⟨_,b⟩ := range
  exact ⟨_,.forallEDF a b⟩

theorem formed_sort (wf : u.WF U) : Formed t s U Γ (.sort u) := ⟨_,.sortDF wf wf rfl⟩

namespace Quotient

abbrev relation := Expr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))

theorem relation_type : Formed t s U (.cdecl (.sort u) :: Γ) relation :=
  ⟨_,.forallEDF (.bvar .zeroC) (.forallEDF (.bvar (.succ .zeroC)) (.sortDF trivial trivial rfl))⟩

theorem former (v : Revision) : Formed t s 1 [] v.quotientType := by
  refine bind (formed_sort (by decide)) (bind relation_type (formed_sort ?_))
  cases v <;> decide

variable (q : t.visible.lookup quotName = some (.quotInfo quotName 1 t.revision.quotientType .type))

include q

theorem head (wf : u.WF U) :
    Derives t U s Γ (.const quotName [u]) (.const quotName [u])
      (.forallE (.sort u) (.forallE relation (.sort (t.revision.quotSort u)))) := by
  have scope : t.revision.quotientType.LevelWF 1 := by
    cases t.revision <;> simp [Revision.quotientType,Revision.quotSort,Expr.LevelWF,VLevel.WF]
  have atLevel : ∀ l ∈ [u], l.WF U := List.forall_mem_singleton.mpr wf
  have form := Derives.constDF (t := t) (Γ := Γ) (safety := s) q
    (by simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]) scope atLevel atLevel rfl
    (.cons (by rfl) .nil)
  cases v : t.revision <;> simp only [ConstInfo.type,v] at form <;> exact form

theorem constructor : Formed t s 1 [] canonicalQuotMkType := by
  refine bind (formed_sort (by decide)) (bind relation_type (bind ⟨_,.bvar (.succ .zeroC)⟩ ?_))
  have wf : VLevel.WF 1 (.param 0) := by decide
  exact ⟨_,.appDF (.appDF (head q wf) (.bvar (.succ (.succ .zeroC)))) (.bvar (.succ .zeroC))⟩

theorem induction
    (mk : t.visible.lookup quotMkName = some (.quotInfo quotMkName 1 canonicalQuotMkType .ctor)) :
    Formed t s 1 [] canonicalQuotIndType := by
  have wf : VLevel.WF 1 (.param 0) := by decide
  have introQ (Δ : List LocalDecl) : Derives t 1 s Δ (.const quotMkName [.param 0])
      (.const quotMkName [.param 0]) canonicalQuotMkType := by
    have scope : canonicalQuotMkType.LevelWF 1 := by simp [canonicalQuotMkType,Expr.LevelWF,VLevel.WF]
    have use : ∀ l ∈ [VLevel.param 0], l.WF 1 := List.forall_mem_singleton.mpr wf
    exact .constDF mk (by simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]) scope use use rfl
      (.cons (by rfl) .nil)
  refine bind (formed_sort wf) (bind relation_type (bind (bind ?_ (formed_sort trivial))
    (bind (bind ⟨_,.bvar (.succ (.succ .zeroC))⟩ ?_) (bind ?_ ?_))))
  · exact ⟨_,.appDF (.appDF (head q wf) (.bvar (.succ .zeroC))) (.bvar .zeroC)⟩
  · exact ⟨.zero,.appDF (B := .sort .zero) (.bvar (.succ .zeroC))
      (.appDF (.appDF (.appDF (introQ _) (.bvar (.succ (.succ (.succ .zeroC)))))
        (.bvar (.succ (.succ .zeroC)))) (.bvar .zeroC))⟩
  · exact ⟨_,.appDF (.appDF (head q wf) (.bvar (.succ (.succ (.succ .zeroC)))))
      (.bvar (.succ (.succ .zeroC)))⟩
  · exact ⟨.zero,.appDF (B := .sort .zero) (.bvar (.succ (.succ .zeroC))) (.bvar .zeroC)⟩

theorem lift
    (installed : EqInstalled t.visible) (allowed : ∀ c, t.visible.lookup eqName = some c → constAllowed s c) :
    Formed t s 2 [] canonicalQuotLiftType := by
  have wu : VLevel.WF 2 (.param 0) := by decide
  have wv : VLevel.WF 2 (.param 1) := by decide
  obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := installed
  have equality (Δ : List LocalDecl) : Derives t 2 s Δ (.const eqName [.param 1])
      (.const eqName [.param 1]) (canonicalEqType.instL [.param 1]) := by
    have scope : canonicalEqType.LevelWF 1 := by simp [canonicalEqType,Expr.LevelWF,VLevel.WF]
    have use : ∀ l ∈ [VLevel.param 1], l.WF 2 := List.forall_mem_singleton.mpr wv
    exact .constDF eq (allowed _ eq) scope use use rfl (.cons (by rfl) .nil)
  refine bind (formed_sort wu) (bind relation_type (bind (formed_sort wv)
    (bind ⟨_,.forallEDF (.bvar (.succ (.succ .zeroC))) (.bvar (.succ .zeroC))⟩
      (bind ?_ (bind ?_ ⟨_,.bvar (.succ (.succ (.succ .zeroC)))⟩)))))
  · refine bind ⟨_,.bvar (.succ (.succ (.succ .zeroC)))⟩
      (bind ⟨_,.bvar (.succ (.succ (.succ (.succ .zeroC))))⟩ (bind ?_ ?_))
    · exact ⟨.zero,.appDF (B := .sort .zero)
        (.appDF (A := .bvar 5) (B := .forallE (.bvar 6) (.sort .zero))
          (.bvar (.succ (.succ (.succ (.succ .zeroC))))) (.bvar (.succ .zeroC)))
        (.bvar .zeroC)⟩
    · exact ⟨.zero,.appDF
        (.appDF (.appDF (equality _) (.bvar (.succ (.succ (.succ (.succ .zeroC))))))
          (.appDF (A := .bvar 6) (B := .bvar 5) (.bvar (.succ (.succ (.succ .zeroC)))) (.bvar (.succ (.succ .zeroC)))))
        (.appDF (A := .bvar 6) (B := .bvar 5) (.bvar (.succ (.succ (.succ .zeroC)))) (.bvar (.succ .zeroC)))⟩
  · exact ⟨_,.appDF (.appDF (head q wu) (.bvar (.succ (.succ (.succ (.succ .zeroC))))))
      (.bvar (.succ (.succ (.succ .zeroC))))⟩

end Quotient
end TypeFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
