module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualDiagram

/-!
# Comparing interpretations of finite contextual signatures

Only the source needs finitely many sorts, operators, judgment heads
and caller variables. Compare the target declarations, then use a
fresh generator of the appropriate binding arity at every input slot.
No enumeration of target terms or proof trees is required. In particular
the target need not admit any closed inhabitant of a slot's sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding (Signature MetaArity DerivedSigMor)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Operator)
open Mettapedia.OSLF.Binding.DerivedSigMor (probe probeArgs probe_injective probeArgs_injective)
open TheoryMaps (JudgmentMap)

section Syntax

variable {S T : Signature} {X Y : Type}
  [Fintype S.Srt] [∀ s, Fintype (S.Op s)]
  [DecidableEq T.Srt] [∀ s, DecidableEq (T.Op s)]

@[instance_reducible] def opEq {V : Type} [DecidableEq V] (d : V → MetaArity T) :
    ∀ s, DecidableEq ((signature T d).Op s) := fun s =>
  inferInstanceAs (DecidableEq (T.Op s ⊕ Operator d s))

def compareObjects (S T : Signature)
    [Fintype S.Srt] [∀ s, Fintype (S.Op s)]
    [DecidableEq T.Srt] [∀ s, DecidableEq (T.Op s)] :
    DecidableEq (DerivedSigMor S T)
  | ⟨f,x⟩,⟨g,y⟩ =>
    if sorts : f = g then by
      subst g
      letI : ∀ M : List (MetaArity T), ∀ s, DecidableEq ((signature T M.get).Op s) :=
        fun M => opEq M.get
      exact decidable_of_iff (∀ s (op : S.Op s), probe (x op) = probe (y op)) (by
        constructor
        · intro ok
          have same : @x = @y := by
            funext s op
            exact probe_injective (ok s op)
          cases same
          rfl
        · intro same
          cases same
          exact fun _ _ => rfl)
    else isFalse (fun eq => sorts (congrArg DerivedSigMor.sortMap eq))

variable [Fintype X] [DecidableEq Y]

def compareForms (a : X → List (MetaArity S)) (b : Y → List (MetaArity T)) :
    DecidableEq (JudgmentMap a b)
  | ⟨F,u,p⟩,⟨G,v,q⟩ => by
    letI := compareObjects S T
    exact if ops : F = G then by
      subst G
      exact if heads : u = v then by
        subst v
        letI : ∀ M : List (MetaArity T), ∀ s, DecidableEq ((signature T M.get).Op s) :=
          fun M => opEq M.get
        exact decidable_of_iff (∀ i, probeArgs (p i) = probeArgs (q i)) (by
          constructor
          · intro ok
            have same : p = q := funext (fun i => probeArgs_injective (ok i))
            cases same
            rfl
          · intro same
            cases same
            exact fun _ => rfl)
      else isFalse (fun eq => heads (congrArg JudgmentMap.head eq))
    else isFalse (fun eq => ops (congrArg JudgmentMap.morphism eq))

end Syntax

/-- The domain's generators can be listed. The rule sites can still
be infinite. -/
structure FiniteGenerators (G : ContextualPresentation) where
  sorts : Fintype G.binding.Srt
  operations : ∀ s, Fintype (G.binding.Op s)
  heads : Fintype G.Head
  names : Fintype G.frame.Names

structure DecidableNames (H : ContextualPresentation) where
  sorts : DecidableEq H.binding.Srt
  operations : ∀ s, DecidableEq (H.binding.Op s)
  heads : DecidableEq H.Head
  names : DecidableEq H.frame.Names

def compare (G H : ContextualPresentation) (source : FiniteGenerators G)
    (target : DecidableNames H) :
    DecidableEq (Interpretation G H)
  | ⟨f,_,p⟩,⟨g,_,q⟩ => by
    letI := source.sorts
    letI := source.operations
    letI := source.heads
    letI := source.names
    letI := target.sorts
    letI := target.operations
    letI := target.heads
    letI := target.names
    letI := compareForms G.arity H.arity
    exact if forms : f = g then by
      subst g
      letI := opEq H.frame.arity
      exact decidable_of_iff (∀ i, p i = q i) (by
        constructor
        · intro ok
          have same := funext ok
          cases same
          rfl
        · intro same
          cases same
          exact fun _ => rfl)
    else isFalse (fun eq => forms (congrArg Interpretation.forms eq))

#print axioms compareObjects
#print axioms compareForms
#print axioms compare

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
