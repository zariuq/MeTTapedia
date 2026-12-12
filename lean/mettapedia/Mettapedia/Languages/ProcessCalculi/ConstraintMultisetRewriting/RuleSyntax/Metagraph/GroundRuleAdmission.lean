module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckInterchange
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.CheckAccepts

/-! # Checking a proposed firing on the closed structural frame
Occurrences, not equal labels, are counted and collected. Questions are
asked after adding the selected matches and tells; inconsistent information
does not make the checks vacuously true. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundRuleAdmission
open RuleDomains RuleDomains.ClosedValues Interface
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
local instance : DecidableEq Tree := Interchange.Ground.structuralEq
variable {O : Type} [DecidableEq O]
def hits (live : Finset O) (label : O → Tree) (p : Tree) := live.filter (fun o => p = label o)

omit [DecidableEq O] in
theorem hits_exact (live : Finset O) (label : O → Tree) (p : Tree) :
    hits live label p = matchesAt (a := ()) (b := ()) ground () label live p := by
  ext o; simp [hits,mem_matchesAt,ground]

def guardWith (probe : Tree → Finset O) : Check Tree → Bool
  | .equal l r => decide (l = r)
  | .predicate .any p => decide (probe p).Nonempty
  | .predicate .none p => decide (probe p = ∅)
  | .count p n => (probe p).card == n

def guard (live : Finset O) (label : O → Tree) := guardWith (hits live label)

theorem guard_exact (live : Finset O) (label : O → Tree) (c : Check Tree) :
    guard live label c = true ↔ checkHolds (a := ()) (b := ()) ground () label live c := by
  cases c with
  | equal a b => exact decide_eq_true_iff
  | count p n => simp [guard,guardWith,checkHolds,hits_exact]
  | predicate q p =>
    rw [checkHolds_predicate_iff]; cases q <;> simp [guard,guardWith,hits_exact,Quantifier.Accepts]

variable {P : Program T}
abbrev Ext := Extensions.identity.{0,0,0,0} ground
def shape (s : State T O) (f : Firing O Ext P s.frame) : Bool :=
  decide (f.selection.taken.Nodup ∧ f.selection.made.Nodup ∧
    f.rule.body.take.length = f.selection.taken.length ∧ f.rule.body.read.length = f.selection.read.length ∧
    f.rule.body.produce.length = f.selection.made.length ∧ f.rule.collect.length = f.seen.length)

theorem shape_exact (s : State T O) (f : Firing O Ext P s.frame) : shape s f = true ↔ f.Shapes ground s := by
  have fresh : f.Fresh ground s := fun _ _ _ => ⟨(),fun _ _ => rfl,fun _ _ => rfl⟩
  simp only [shape,Firing.Shapes,decide_eq_true_eq,fresh,true_and]

def holdsWith (probe : Tree → Finset O) {a} (f : Firing O Ext P a) :=
  (f.opened ground).checks.all (guardWith probe) &&
    ((f.collectOpened ground).zip f.seen).all (fun (p,seen) => decide (probe p = seen))

def holds (s : State T O) (f : Firing O Ext P s.frame) := holdsWith (hits s.present (f.row ground s)) f

theorem holds_exact (s : State T O) (f : Firing O Ext P s.frame) : holds s f = true ↔ f.Holds (b := ()) ground s () := by
  have read (q : Check Tree) : guardWith (hits s.present (f.row ground s)) q = true ↔
      checkHolds (a := ()) (b := ()) ground () (f.row ground s) s.present q := guard_exact ..
  simp only [holds,holdsWith,Firing.Holds,Bool.and_eq_true,List.all_eq_true,read,decide_eq_true_eq,hits_exact]

def acceptsWith (probe : Tree → Finset O) (s : State T O) (f : Firing O Ext P s.frame) :=
  shape s f && RootCommit.validate s.present f.selection && Interchange.Ground.consistent (f.information ground s) && holdsWith probe f

def accepts (s : State T O) (f : Firing O Ext P s.frame) := acceptsWith (hits s.present (f.row ground s)) s f

theorem accepts_exact (s : State T O) (f : Firing O Ext P s.frame) : accepts s f = true ↔ f.Admits ground s := by
  change (shape s f && RootCommit.validate s.present f.selection && Interchange.Ground.consistent (f.information ground s) && holds s f) = true ↔ _
  simp only [Bool.and_eq_true,shape_exact,RootCommit.validate_iff,Interchange.Ground.consistent_exact,holds_exact]
  constructor
  · rintro ⟨⟨⟨sh,live⟩,sol⟩,all_⟩
    exact ⟨sh,live,sol,fun b σ _ => by cases b; cases σ; exact all_⟩
  · rintro ⟨sh,live,sol,all_⟩
    obtain ⟨b,σ,model⟩ := sol; cases b; cases σ
    exact ⟨⟨⟨sh,live⟩,⟨(),(),model⟩⟩,all_ () () model⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundRuleAdmission
