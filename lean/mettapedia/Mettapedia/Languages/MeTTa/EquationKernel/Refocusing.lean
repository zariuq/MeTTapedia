module

public import Mettapedia.Languages.MeTTa.EquationKernel.Judgment
public import Mettapedia.Languages.MeTTa.ContextualTransform.OperandPositions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocus
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CataloguePublication

/-! # A strategy-selected user equation: plugging versus one addressed edit

Use the source kernel's own one-hole context and substitution. The syntax
codec exposes *expression fields*, including an operator at field zero.
An application engine whose operand paths omit the head must translate
those ports; the two coordinate systems are not silently identified here.
Selection and the comparison of the RHS are distinct: a strategy may
choose one redex without choosing among its matching equations. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.EquationKernel
open OSLFCore (Atom)
open SubstitutionAlgebra (Subst subst)
open ContextualTransform.OperandPositions (value values read_value)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open RuleDomains.ClosedValues (ground)

def shell : Context → Shell
  | .hole => .hole
  | .arg left c right => .underLink [true] (values left) (shell c) (values right)

private theorem fields (xs : List Atom) : values xs = xs.map value := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [values,ih]

theorem shell_fill (c : Context) (a : Atom) : (shell c).fill (value a) = value (c.fill a) := by
  induction c with
  | hole => rfl
  | arg l c r ih => simp [shell,Shell.fill,Context.fill,value,fields,ih]

theorem shell_path (c : Context) : (shell c).path = c.path := by
  induction c with
  | hole => rfl
  | arg _ _ _ ih => simp [shell,Shell.path,Context.path,fields,ih]

/-- Snapshot-local IDs for equal equation occurrences are distinct. The
data subject is a different occurrence, even if it equals a stored atom. -/
def heap (program : List Atom) (subject : Atom) : Store Nat :=
  ⟨Finset.range (program.length+1),fun i => (program[i]?.map value).getD (value subject)⟩

private theorem syntax_injective : Function.Injective value := by
  intro a b h; exact Option.some.inj ((read_value a).symm.trans ((congrArg _ h).trans (read_value b)))

/-- For a concrete candidate equation and its substitution at the unique
address chosen by innermost search, the physical firing produces exactly
the source kernel's filled RHS and obeys the declared write authority.
No hypothesis says that the proposed target is a known evaluator answer. -/
theorem refocus_exact (program : List Atom) (i : Nat) (left right target : Atom) (σ : Subst) (c : Context)
    (m : RulePositions.Policy) (ready : Tree → Bool) (can : Write Nat → Bool)
    (stored : program[i]? = some (Atom.equality left right))
    (chosen : (EquationRefocus.seek m ready (value (c.fill (subst σ left)))).found = some c.path) :
    let subject := program.length
    let src : Address Nat := (i,[])
    let dst : Address Nat := (subject,c.path)
    let s := heap program (c.fill (subst σ left))
    let out := {s with label := Function.update s.label subject (value target)}
    let decl := value (Atom.equality left right)
    let old := value (subst σ left)
    let result := value (subst σ right)
    ((ScopedTransferFiring.receipt src dst decl old result).Admits ground (expose m (Interchange.state () [] s)) ∧
      ∃ k', Fires (E := Extensions.identity.{0,0,0,0} ground)
        (.parts m (ScopedTransferFiring.code decl old result)) ground (Interchange.state () [] s)
        (Interchange.state () k' out) (CataloguePublication.onlyAt dst can)) ↔
      (Step (spaceOf program) (c.fill (subst σ left)) target ∧
        replaceAt? (c.fill (subst σ left)) c.path (subst σ right) = some target ∧ can (.put dst result) = true) := by
  intro subject src dst s out decl old result
  have lt : i<subject := (List.getElem?_eq_some_iff.mp stored).1
  have held : src.1 ∈ s.live := Finset.mem_range.mpr (Nat.lt_succ_of_lt lt)
  have live : dst.1 ∈ s.live := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have distinct : src ≠ dst := fun eq => (Nat.ne_of_lt lt) (congrArg Prod.fst eq)
  have readAt : RulePositions.probe m (s.label src.1) src.2 = some decl := by
    simp [heap,s,src,decl,RulePositions.probe,stored]
  have clean := EquationRefocus.clean_of_selected m ready (shell c) old []
      (by simpa [shell_fill,shell_path,old] using chosen)
  have oldAt : RulePositions.probe m (s.label dst.1) dst.2 = some old := by
    simpa [heap,s,dst,subject,shell_fill,shell_path,old] using EquationRefocus.accessible m ready _ _ clean
  have put : Edit (s.label dst.1) dst.2 result (value (c.fill (subst σ right))) := by
    simpa [s,heap,dst,subject,shell_fill,shell_path,old,result] using (shell c).put old result
  have consistent : ground.Models (a := ()) (b := ()) () [] := fun _ h => nomatch h
  constructor
  · rintro ⟨_,_,fire⟩
    obtain ⟨where_,updated,_,allowed,moved,equal⟩ :=
      CataloguePublication.invert (decl := [decl]) (old := old) (next := result) fire
    obtain ⟨rfl,grant⟩ : where_=dst ∧ can (.put where_ result)=true := by
      simpa [CataloguePublication.onlyAt] using allowed
    have same := Option.some.inj (((replace_exact ..).mpr moved).symm.trans ((replace_exact ..).mpr put))
    have output := congrArg (fun st : Store Nat => st.label subject) equal
    have answer : target = c.fill (subst σ right) := syntax_injective (by simpa [out,dst,same] using output)
    subst target
    exact ⟨.rewrite c σ (by simpa [spaceOf] using List.mem_of_getElem? stored),replaceAt?_fill ..,grant⟩
  · rintro ⟨_,edit,grant⟩
    have answer := Option.some.inj ((replaceAt?_fill c (subst σ left) (subst σ right)).symm.trans edit)
    subst target
    exact ⟨(ScopedTransferFiring.receipt_admitted s src dst decl old result m [] consistent held live distinct readAt oldAt).1,
      _,ScopedTransferFiring.publish s src dst decl old result _ m [] _ consistent held live distinct readAt oldAt put
        (by simp [CataloguePublication.onlyAt,grant])⟩

end Mettapedia.Languages.MeTTa.EquationKernel
