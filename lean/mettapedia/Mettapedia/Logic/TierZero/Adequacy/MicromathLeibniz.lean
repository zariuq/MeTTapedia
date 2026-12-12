module

public import Mettapedia.Logic.TierZero.Adequacy.MicromathTransport

/-! Interpretation of Micromath equations in the predicate encoding used by
`MmEquality.dk`. The challenge contributes explicit grants. Ordinary proof
instructions and conservative symbol definitions can then extend that theory. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.Adequacy.MicromathLeibniz

open Mettapedia.Languages.Micromath
open ModelExtension MicromathTransport
universe u

def Equal {D : Type u} (a b : D) : Prop := ∀ p : D → Prop, p a → p b

theorem equal_iff {D : Type u} {a b : D} : Equal a b ↔ a = b :=
  ⟨fun h => h (fun x => a = x) rfl, fun h _ hp => h ▸ hp⟩

inductive Expr where
  | left
  | right
  | call (f : Symbol) (x y : Expr)
  deriving DecidableEq

def Expr.eval {D : Type u} (m : Assignment D) (a b : D) : Expr → D
  | .left => a
  | .right => b
  | .call f x y => m f (x.eval m a b) (y.eval m a b)

def translate (c : Claim) : Expr × Expr :=
  ( .call c.out .left .right,
    .call c.f (.call c.x .left .right) (.call c.y .left .right) )

def Valid {D : Type u} (m : Assignment D) (q : Expr × Expr) : Prop :=
  ∀ a b, Equal (q.1.eval m a b) (q.2.eval m a b)

theorem translate_iff {D : Type u} (m : Assignment D) (c : Claim) :
    Valid m (translate c) ↔ Holds m c := by
  simp only [Valid, translate, Expr.eval, equal_iff, Holds]

private theorem grant_or_core {H : DeclHistory} {gs ps : List Claim} {c : Claim}
    (h : Rule H gs ps c) : c ∈ gs ∨ Rule H [] ps c := by
  obtain ⟨req,inst⟩ := h
  obtain ⟨parents,out⟩ := (RuleRequest.isInstance_eq_true_iff H gs req ps c).mp inst
  cases req with
  | assumption q =>
    by_cases mem : q ∈ gs
    · simp [RuleRequest.output?,mem] at out
      exact .inl (out ▸ mem)
    · simp [RuleRequest.output?,mem] at out
  | _ =>
    right
    exact ⟨_,(RuleRequest.isInstance_eq_true_iff _ _ _ _ _).mpr ⟨parents,out⟩⟩

private theorem prefix_forces {D : Type u} {m : Assignment D} {n : Nat} {q : Claim}
    (bounded : Bounded n q) (holds : Holds m q) : Forces n m q := by
  intro candidate agrees a b
  obtain ⟨o,f,x,y⟩ := bounded
  simpa only [agrees _ o,agrees _ f,agrees _ x,agrees _ y] using holds a b

/-- A checked graph yields the translated equation in every model of the
starting challenge, also after further opaque allocations or fresh definitions.
The scope condition applies to the imported grants, not to the arguments of
projection or reflexivity. -/
theorem checked_from_challenge {D : Type u} (choices : Symbol → BinaryOperation D)
    {start added : DeclHistory} {grants : List Claim} {m : Assignment D} (proj : Projects m)
    (licensed : ∀ q ∈ grants, Bounded start.frontier q ∧ Valid (start.extend choices m) (translate q))
    {c : Claim} {cert : Certificate} (checked : checkCertificate (start ++ added) grants c cert = true)
    (finalModel : Assignment D)
    (agrees : AgreesThrough (start ++ added).frontier ((start ++ added).extend choices m) finalModel) :
    Valid finalModel (translate c) := by
  obtain ⟨_,replayed,root⟩ := (checkCertificate_eq_true_iff _ _ _ _).mp checked
  have derives := DerivationGraph.root_sound (ruleWitness _ _) replayed root
  have forced : Forces (start ++ added).frontier ((start ++ added).extend choices m) c := by
    apply Derives.least _ _ derives
    intro ps target step kids
    rcases grant_or_core step with granted | core
    · obtain ⟨bounded,valid⟩ := licensed target granted
      have atStart := prefix_forces bounded ((translate_iff ..).mp valid)
      have later := DeclHistory.extendFrom_preserves_forces choices start.frontier added
        (start.extend choices m) target atStart
      simpa only [DeclHistory.frontier, List.length_append, DeclHistory.extend,
        DeclHistory.extendFrom_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using later
    · exact rule_forces choices proj core kids
  exact (translate_iff ..).mpr (forced finalModel agrees)

/-- These three kinds of incoming equations can be supplied by proof terms
instead of import assumptions, regardless of how the snapshot names them. -/
def primitive? (c : Claim) : Option RuleRequest :=
  if c = projectionFirst c.x c.y then some (.proj1 c.x c.y)
  else if c = projectionSecond c.x c.y then some (.proj2 c.x c.y)
  else if c = reflexivity c.out then some (.refl c.out)
  else none

theorem primitive_licensed (c : Claim) {r : RuleRequest} (h : primitive? c = some r)
    (H : DeclHistory) : r.isInstance H [] [] c = true := by
  unfold primitive? at h
  split at h
  · rename_i eq
    cases h
    exact (RuleRequest.isInstance_eq_true_iff ..).mpr ⟨rfl, congrArg some eq.symm⟩
  split at h
  · rename_i eq
    cases h
    exact (RuleRequest.isInstance_eq_true_iff ..).mpr ⟨rfl, congrArg some eq.symm⟩
  split at h
  · rename_i eq
    cases h
    exact (RuleRequest.isInstance_eq_true_iff ..).mpr ⟨rfl, congrArg some eq.symm⟩
  · contradiction

example : (primitive? ⟨0,0,0,0⟩).isSome := by decide
example : (primitive? ⟨5,2,0,1⟩).isNone := by decide

#print axioms translate_iff
#print axioms checked_from_challenge
#print axioms primitive_licensed
end Mettapedia.Logic.TierZero.Adequacy.MicromathLeibniz
