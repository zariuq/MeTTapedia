module

public import Mettapedia.GSLT.Compilation.IndexedDataFormationSource
public import Mettapedia.GSLT.LanguageDef.IndexedInductiveAppendSelectedTyping

@[expose] public section

/-! # Guest typing of accepted Nat/Vec data

The constructor judgment embeds into the existing checked dependent guest
signature. It uses formation and introduction of Nat and Vec and universe
cumulativity for Nat as a vector element type. A positive result needs no
proof search or conversion witness supplied with its input.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.IndexedDataFormation

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open NativeNaturalVectorFamilies Declaration.IndexedFamily
open LanguageDef.IndexedInductive.Guest.AppendTyping
open Mettapedia.GSLT.LanguageDef
open LanguageDef.ModuleSource hiding Expr

/-- Interpret the source roles as the guest's qualified declarations.
Only a structural application or a listed source symbol denotes a term. -/
def denote : Expr → Option (Tower.Tm 0)
  | .sym 0 => some (sortTm elementLevel)
  | .sym 1 => some natTm
  | .sym 2 => some zeroTm
  | .sym 3 => some (.const succName)
  | .sym 4 => some (.const vecName)
  | .sym 5 => some (.const vnilName)
  | .sym 6 => some (.const vconsName)
  | .app f a => return .app (← denote f) (← denote a)
  | _ => none

def GuestJudgment (t a : Expr) : Prop :=
  ∃ x type, denote t = some x ∧ denote a = some type ∧ Selected.Typed .nil x type

private theorem field {t a : Expr} {type : Tower.Tm 0} (ok : GuestJudgment t a) (read : denote a = some type) :
    ∃ x, denote t = some x ∧ Selected.Typed .nil x type := by
  obtain ⟨x,other,hx,ht,typed⟩ := ok
  cases Option.some.inj (ht.symm.trans read)
  exact ⟨x,hx,typed⟩

private theorem vector_read {a n : Expr} {A v : Tower.Tm 0} (ha : denote a = some A) (hn : denote n = some v) :
    denote (vector a n) = some (vecApp A v) := by
  simp [vector,Row.app,Row.tag,denote,ha,hn,vecApp]

theorem guest_of_forms {t a : Expr} (typed : Forms t a) : GuestJudgment t a := by
  induction typed with
  | natural =>
    refine ⟨natTm,sortTm elementLevel,rfl,rfl,?_⟩
    apply FormationSensitive.Typing.cumul (Selected.constructors.nat_formed .nil)
    change ∀ v : Nat → Nat, 0 ≤ v 0
    exact fun _ => Nat.zero_le _
  | zero => exact ⟨zeroTm,natTm,rfl,rfl,Selected.constructors.zero_typed .nil⟩
  | @successor n hn ih =>
    obtain ⟨v,hv,ht⟩ := field ih (show denote natural = some natTm from rfl)
    exact ⟨succApp v,natTm,by simp [successor,Row.app,Row.tag,denote,hv,succApp],rfl,
      Selected.constructors.succ_typed ht⟩
  | @vector a n ha hn ia inn =>
    obtain ⟨A,hA,hAt⟩ := field ia (show denote universeRow = some (sortTm elementLevel) from rfl)
    obtain ⟨v,hv,hvt⟩ := field inn (show denote natural = some natTm from rfl)
    exact ⟨vecApp A v,sortTm elementLevel,vector_read hA hv,rfl,Selected.constructors.vector_formed hAt hvt⟩
  | @nilVector a ha ih =>
    obtain ⟨A,hA,hAt⟩ := field ih (show denote universeRow = some (sortTm elementLevel) from rfl)
    exact ⟨vnilApp A,vecApp A zeroTm,by simp [nilVector,Row.app,Row.tag,denote,hA,vnilApp],
      vector_read hA rfl,Selected.constructors.nil_typed hAt⟩
  | @consVector a n x xs _ _ _ _ ia inn ix ixs =>
    obtain ⟨A,hA,hAt⟩ := field ia (show denote universeRow = some (sortTm elementLevel) from rfl)
    obtain ⟨v,hv,hvt⟩ := field inn (show denote natural = some natTm from rfl)
    obtain ⟨h,hh,hht⟩ := field ix hA
    obtain ⟨tail,ht,htt⟩ := field ixs (vector_read hA hv)
    have hs : denote (successor n) = some (succApp v) := by simp [successor,Row.app,Row.tag,denote,hv,succApp]
    exact ⟨vconsApp A v h tail,vecApp A (succApp v),
      by simp [consVector,Row.app,Row.tag,denote,hA,hv,hh,ht,vconsApp],
      vector_read hA hs,Selected.constructors.cons_typed hAt hvt hht htt⟩

theorem answer_guest {p : Program} {source : ModuleSource.Module} (installed : install source = some p)
    {t a : InductiveSyntax.Term} (yes : p.answer? t a = some true) :
    ∃ term type, (p.labels.read t).bind denote = some term ∧ (p.labels.read a).bind denote = some type ∧
      Selected.Typed .nil term type := by
  obtain ⟨x,A,rx,rA,formed⟩ := (answer_iff installed t a).mp yes
  obtain ⟨v,T,hv,hT,typed⟩ := guest_of_forms formed
  exact ⟨v,T,by simp [rx,hv],by simp [rA,hT],typed⟩

end Mettapedia.GSLT.Compilation.IndexedDataFormation

end
