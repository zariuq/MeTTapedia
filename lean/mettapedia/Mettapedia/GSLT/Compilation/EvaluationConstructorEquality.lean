module

public import Mettapedia.GSLT.Compilation.EvaluationLinearRootPatterns

/-! # Structural equality at a repeated variable in a constructor rule

The comparison machine carries a list of typed pairs and two continuations.
Distinct heads select the negative continuation. Equal heads replace one
pair by its pairs of fields. Exhausting the list selects the positive
continuation. Each comparison inspects one pair of heads.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ConstructorEquality
open Mettapedia.OSLF.MeTTaIL Syntax
open CoreReduction (nodeCount nodeCountList)
abbrev Signature := String → Option (String × List String)

namespace Wire

def ordinarySort : TermParam → Option String
  | .simple _ (.base s) => some s
  | _ => none

def declarations (l : LanguageDef.Source) : List (String × (String × List String)) :=
  l.terms.filterMap fun g => do return (g.label,g.category,← g.params.mapM ordinarySort)

def signature (l : LanguageDef.Source) : Signature := fun h => ((declarations l).find? fun e => e.1 == h).map Prod.snd

end Wire

namespace Probe

def sortOf (r : RewriteRule) (x : String) : String :=
  match r.typeContext.lookup x with | some (.base s) => s | _ => ""

end Probe

mutual
/-- Sort each metavariable occurrence at its authored position. -/
def sortedPattern (sig : Signature) (sort : String → String) (s : String) : Pattern → Bool
  | .fvar x => sort x == s
  | .apply h ps => (sig h).any fun (owner,ss) => owner == s && sortedArgs sig sort ss ps
  | _ => false
def sortedArgs (sig : Signature) (sort : String → String) : List String → List Pattern → Bool
  | [],[] => true
  | s::ss,p::ps => sortedPattern sig sort s p && sortedArgs sig sort ss ps
  | _,_ => false
end

mutual
inductive Object (sig : Signature) : String → Pattern → Prop where
  | app {h s ss xs} (decl : sig h = some (s,ss)) (fields : Objects sig ss xs) :
    Object sig s (.apply h xs)
inductive Objects (sig : Signature) : List String → List Pattern → Prop where
  | nil : Objects sig [] []
  | cons {s ss x xs} (head : Object sig s x) (tail : Objects sig ss xs) : Objects sig (s::ss) (x::xs)
end

mutual
/-- Membership of the closed constructor input domain is decidable. -/
def objectAt (sig : Signature) (s : String) : Pattern → Bool
  | .apply h xs => (sig h).any fun (owner,ss) => owner == s && objectsAt sig ss xs
  | _ => false
def objectsAt (sig : Signature) : List String → List Pattern → Bool
  | [],[] => true
  | s::ss,x::xs => objectAt sig s x && objectsAt sig ss xs
  | _,_ => false
end

mutual
theorem objectAt_iff (sig : Signature) (s : String) : ∀ t, objectAt sig s t = true ↔ Object sig s t
  | .apply h xs => by
    constructor
    · intro ok
      cases d : sig h with
      | none => simp [objectAt,d] at ok
      | some pair =>
        obtain ⟨owner,ss⟩ := pair
        simp only [objectAt,d,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
        exact .app (ok.1 ▸ d) ((objectsAt_iff sig ss xs).mp ok.2)
    · intro typed
      cases typed with
      | app d children => simp [objectAt,d,(objectsAt_iff sig _ _).mpr children]
  | .fvar _ | .bvar _ | .lambda .. | .multiLambda .. | .subst .. | .collection .. => by
    constructor <;> intro h <;> cases h
theorem objectsAt_iff (sig : Signature) : ∀ ss xs, objectsAt sig ss xs = true ↔ Objects sig ss xs
  | [],[] => ⟨fun _ => .nil,fun _ => rfl⟩
  | [],_::_ | _::_,[] => by constructor <;> intro h <;> cases h
  | s::ss,x::xs => by
    simp only [objectsAt,Bool.and_eq_true,objectAt_iff,objectsAt_iff]
    exact ⟨fun ⟨a,b⟩ => .cons a b,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩
end

structure Pair where
  sort : String
  left : Pattern
  right : Pattern
  deriving Repr, DecidableEq

abbrev Work := List Pair
def Well (sig : Signature) (w : Work) := ∀ p ∈ w, Object sig p.sort p.left ∧ Object sig p.sort p.right
def agrees (w : Work) := w.all fun p => p.left == p.right
def weight : Work → Nat
  | [] => 0
  | p :: ps => nodeCount p.left + weight ps

def fields : List String → List Pattern → List Pattern → Work
  | s::ss,x::xs,y::ys => ⟨s,x,y⟩ :: fields ss xs ys
  | _,_,_ => []

private theorem fields_spec {sig : Signature} {ss xs} (left : Objects sig ss xs) {ys}
    (right : Objects sig ss ys) : Well sig (fields ss xs ys) ∧
    weight (fields ss xs ys) = nodeCountList xs ∧ agrees (fields ss xs ys) = decide (xs = ys) := by
  induction ss generalizing xs ys with
  | nil => cases left; cases right; simp [Well,fields,agrees,weight,nodeCountList]
  | cons s ss ih =>
    cases left with
    | @cons _ _ x xs hx tx =>
      cases right with
      | @cons _ _ y ys hy ty =>
        obtain ⟨w,m,a⟩ := ih tx ty
        refine ⟨?_,by simp [fields,weight,nodeCountList,m],?_⟩
        · intro p mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact ⟨hx,hy⟩
          · exact w p later
        · simp only [fields,agrees,List.all_cons] at a ⊢
          rw [a]
          by_cases eq : x = y <;> simp [eq]

inductive Next where
  | finish (value : Bool)
  | more (work : Work)
  deriving Repr, DecidableEq

def step (sig : Signature) : Work → Option Next
  | [] => some (.finish true)
  | ⟨s,.apply c xs,.apply d ys⟩ :: tail => do
    let (a,ss) ← sig c
    let (b,ts) ← sig d
    guard (s == a && s == b && xs.length == ss.length && ys.length == ts.length)
    return if c == d then .more (fields ss xs ys ++ tail) else .finish false
  | _ => none

theorem Objects.length {sig ss xs} (typed : Objects sig ss xs) : xs.length = ss.length := by
  induction ss generalizing xs with
  | nil => cases typed; rfl
  | cons s ss ih => cases typed with | cons _ rest => simpa using ih rest

private theorem weight_append (x y : Work) : weight (x ++ y) = weight x + weight y := by
  induction x <;> simp_all [weight,Nat.add_assoc]

/-- Every checked pair produces one decision. A nonterminal decision strictly
decreases the number of uninspected nodes of the left operands. -/
theorem step_spec (sig : Signature) (w : Work) (well : Well sig w) :
    step sig w = some (.finish (agrees w)) ∨
      ∃ next, step sig w = some (.more next) ∧ Well sig next ∧
        weight w = weight next + 1 ∧ agrees next = agrees w := by
  cases w with
  | nil => exact .inl rfl
  | cons p tail =>
    obtain ⟨a,b⟩ := well p List.mem_cons_self
    have wt : Well sig tail := fun e he => well e (List.mem_cons_of_mem _ he)
    obtain ⟨s,x,y⟩ := p
    cases a with
    | @app c _ ss xs decl typed =>
      cases b with
      | @app d _ ts ys other typed' =>
        by_cases same : c = d
        · subst d
          obtain rfl : ts = ss := (Prod.mk.inj (Option.some.inj (other.symm.trans decl))).2
          obtain ⟨closed,size,test⟩ := fields_spec typed typed'
          refine .inr ⟨fields ts xs ys ++ tail,?_,?_,?_,?_⟩
          · simp [step,decl,typed.length,typed'.length,pure]
          · intro e mem
            rcases List.mem_append.mp mem with here | later
            · exact closed e here
            · exact wt e later
          · simp [weight,weight_append,size,nodeCount]; omega
          · simp [agrees,List.all_append] at test ⊢
            rw [test]
            by_cases eq : xs = ys <;> simp [eq]
        · left
          simp [step,decl,other,typed.length,typed'.length,same,agrees,pure]

def run (sig : Signature) : Nat → Work → Option Bool
  | 0,_ => none
  | n+1,w => do
    match ← step sig w with
    | .finish b => return b
    | .more ps => run sig n ps

theorem run_exact (sig : Signature) (n : Nat) (w : Work) (well : Well sig w) (budget : weight w < n) :
    run sig n w = some (agrees w) := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    rcases step_spec sig w well with done_ | ⟨next,more,ok,smaller,same⟩
    · simp [run,done_,pure]
    · have h : weight next < n := by omega
      simpa [run,more] using (ih next ok h).trans (congrArg some same)

theorem run_sound (sig : Signature) (n : Nat) (w : Work) (well : Well sig w) {b}
    (done_ : run sig n w = some b) : b = agrees w := by
  induction n generalizing w with
  | zero => contradiction
  | succ n ih =>
    rcases step_spec sig w well with hit | ⟨next,more,ok,_,same⟩
    · simpa [run,hit,pure,eq_comm] using done_
    · exact (ih next ok (by simpa [run,more] using done_)).trans same

end Mettapedia.GSLT.Compilation.ConstructorEquality
