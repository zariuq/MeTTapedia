module

public import Mettapedia.GSLT.Compilation.Correctness.IncomingNames
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsMeaning
public import Mettapedia.OSLF.MeTTaIL.NamedResolution

/-!
# Scoped interpretation of formation premises
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource

namespace Patterns

open Judgments.Meaning (Model Assign liftK liftK_add liftK_lt liftK_liftK)
open ContextSubstitution (substitute substitute_comp substitute_id lift single
  substitute_single_eq_instantiateBVar)
open Substitution (instantiateBVar liftBVars)
open IncomingNames (abstractOver applyTo)

def ren (f : Nat → Nat) := substitute (fun i => .bvar (f i))

theorem lifted (k : Nat) (f : Nat → Nat) :
    lift k (fun i => .bvar (f i)) = fun i => Pattern.bvar (liftK k f i) := by
  funext i
  by_cases h : i < k <;> simp [lift,liftK,liftBVars,h]

theorem ren_id (p : Pattern) : ren (fun i => i) p = p := substitute_id p

theorem ren_comp (f g : Nat → Nat) (p : Pattern) :
    ren (fun i => g (f i)) p = ren g (ren f p) := by
  unfold ren
  rw [substitute_comp]
  rfl

theorem closed {p : Pattern} (scope : p.isWellScopedAt 0) (f : Nat → Nat) :
    ren f p = p :=
  (ContextSubstitution.substitute_congr_of_isWellScopedAt
    (fun i (h : i < 0) => by omega) scope).trans (substitute_id p)

theorem ren_abs (f : Nat → Nat) (n : Nat) (p : Pattern) :
    ren f (abstractOver n p) = abstractOver n (ren (liftK n f) p) := by
  unfold ren
  rw [IncomingNames.abstract_subst,lifted]

theorem ren_open (f : Nat → Nat) (b v : Pattern) :
    ren f (instantiateBVar v b) =
      instantiateBVar (ren f v) (ren (liftK 1 f) b) := by
  simp only [← substitute_single_eq_instantiateBVar,ren,substitute_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [single,liftK,substitute]

theorem ren_apply (f : Nat → Nat) (p : Pattern) (args : List Pattern) :
    applyTo (ren f p) (args.map (ren f)) = (applyTo p args).map (ren f) := by
  induction args generalizing p with
  | nil => rfl
  | cons v vs ih =>
    cases p <;> try rfl
    rename_i name body
    have e : ren f (.lambda name body) = .lambda name (ren (liftK 1 f) body) := by
      simp only [ren,substitute,lifted]
    rw [e,List.map_cons,applyTo,applyTo,← ren_open,ih]

/-- Explicit applications consume the abstraction supplied for a formal,
outer argument first. Ordinary constructor labels are disjoint from the
reserved operation names. -/
def build (op : String) (ps : List Pattern) : Option Pattern :=
  if op = Pattern.evalHead then
    match ps with
    | [] => none
    | p :: args => applyTo p args
  else if op = Pattern.zipHead ∨ op = Pattern.mapHead then none
  else some (.apply op ps)

theorem ren_build (f : Nat → Nat) (op : String) (ps : List Pattern) :
    build op (ps.map (ren f)) = (build op ps).map (ren f) := by
  unfold build
  split
  · cases ps with
    | nil => rfl
    | cons p ps => exact ren_apply f p ps
  · split
    · rfl
    · simp [ren,substitute]

def use (d : Nat) (a : Assign Pattern) (name : String) : Option Pattern :=
  (a name).map fun kv => ren (· + d) (abstractOver kv.1 kv.2)

theorem ren_use (d : Nat) (a : Assign Pattern) (name : String) (f : Nat → Nat) :
    use d (a.ren ren f) name = (use d a name).map (ren (liftK d f)) := by
  unfold use Assign.ren
  cases a name with
  | none => rfl
  | some kv =>
    simp only [Option.map_some,← ren_abs,← ren_comp,liftK_add]

mutual
/-- The locally introduced variables take precedence over a rule's
formals. Application and explicit substitution both use capture-avoiding
context substitution. Surface binder names have already been resolved. -/
def term (d : Nat) (a : Assign Pattern) : Pattern → Option Pattern
  | .bvar i => if i < d then some (.bvar i) else none
  | .fvar name => use d a name
  | .apply op ps => (terms d a ps).bind (build op)
  | .lambda _ b => (term (1+d) a b).map (.lambda none)
  | .multiLambda k _ b => (term (k+d) a b).map (abstractOver k)
  | .subst b v =>
    (term (1+d) a b).bind fun body => (term d a v).map fun arg => instantiateBVar arg body
  | .collection k xs none => (terms d a xs).map fun ys => .collection k ys none
  | .collection _ _ (some _) => none
termination_by structural p => p

def terms (d : Nat) (a : Assign Pattern) : List Pattern → Option (List Pattern)
  | [] => some []
  | p :: ps => (term d a p).bind fun t => (terms d a ps).map (t :: ·)
termination_by structural ps => ps
end

mutual
theorem term_ren (d : Nat) (a : Assign Pattern) (f : Nat → Nat) (p : Pattern) :
    term d (a.ren ren f) p = (term d a p).map (ren (liftK d f)) := by
  cases p with
  | bvar i =>
    by_cases h : i < d
    · simp only [term,h,↓reduceIte,Option.map_some,ren,substitute,liftK_lt h]
    · simp [term,h]
  | fvar name => exact ren_use d a name f
  | apply op ps =>
    rw [term,term,terms_ren d a f ps]
    cases terms d a ps with
    | none => rfl
    | some xs => exact ren_build _ _ _
  | lambda n b =>
    rw [term,term,term_ren (1+d) a f b]
    cases term (1+d) a b <;> simp only [Option.map_none,Option.map_some,ren,substitute,lifted,liftK_liftK]
  | multiLambda k ns b =>
    rw [term,term,term_ren (k+d) a f b]
    cases term (k+d) a b <;> simp only [Option.map_none,Option.map_some,ren_abs,liftK_liftK]
  | subst b v =>
    rw [term,term,term_ren (1+d) a f b,term_ren d a f v]
    cases term (1+d) a b <;> cases term d a v <;>
      simp only [Option.map_none,Option.map_some,Option.bind_none,Option.bind_some,ren_open,liftK_liftK]
  | collection k xs tail =>
    cases tail with
    | none =>
      rw [term,term,terms_ren d a f xs]
      cases terms d a xs <;> simp [ren,substitute]
    | some x => rfl
termination_by sizeOf p

theorem terms_ren (d : Nat) (a : Assign Pattern) (f : Nat → Nat) (ps : List Pattern) :
    terms d (a.ren ren f) ps = (terms d a ps).map (List.map (ren (liftK d f))) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    rw [terms,terms,term_ren d a f p,terms_ren d a f ps]
    cases term d a p <;> cases terms d a ps <;> rfl
termination_by sizeOf ps
end

def read (_A : TypeExpr) (scope : List String) (a : Assign Pattern) (p : Pattern) :=
  term scope.length a (CoreReduction.bindNames (scope.map some) p)

structure Guards where
  holds : Judgments.Relation → TypeExpr → TypeExpr → Pattern → Pattern → Prop
  stable : ∀ r A B v w f, holds r A B v w → holds r A B (ren f v) (ren f w)

def model (g : Guards) : Model where
  Val := Pattern
  ren := ren
  ren_id := ren_id
  ren_comp := ren_comp
  read := read
  read_ren := fun _ _ _ _ _ => term_ren ..
  holds := g.holds
  holds_ren := g.stable

#print axioms ren_open
#print axioms ren_apply
#print axioms term_ren
#print axioms model

end Patterns

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
