module

public import Mettapedia.OSLF.MeTTaIL.PatternTokens
public import Mettapedia.Algorithms.Compression.FramedTree

/-! # Ordered graph values for the evaluator's term view

An application has one child port per operand. Other patterns, including
binders, are reversible opaque leaves for this evaluation strategy. The
payload uses the existing token representation of locally nameless syntax.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
open Mettapedia.OSLF.MeTTaIL.PatternTokens (encode decode)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Algorithms.Compression
open FramedTree (Tree)
open KolmogorovComplexity (BinString)

def bits (n : Nat) : BinString := (Nat.digits 2 n).map (fun d => decide (d = 1))
def natural (b : BinString) := Nat.ofDigits 2 (b.map Bool.toNat)

private theorem natural_bits (n : Nat) : natural (bits n) = n := by
  have digits : ((bits n).map Bool.toNat) = Nat.digits 2 n := by
    rw [bits,List.map_map]
    trans (Nat.digits 2 n).map id
    · apply List.map_congr_left
      intro x h
      have small : x < 2 := Nat.digits_lt_base (by decide) h
      interval_cases x <;> rfl
    · simp
  simp [natural,digits,Nat.ofDigits_digits]

def tag (s : String) : BinString := Framing.encodePadded (s.toList.map (fun c => bits c.toNat))
def name (b : BinString) : Option String :=
  (Framing.decodePadded b).map (fun cs => String.ofList (cs.map (fun n => Char.ofNat (natural n))))

@[simp] theorem name_tag (s : String) : name (tag s) = some s := by
  simp [name,tag,Framing.decodePadded_encode,List.map_map,Function.comp_def,natural_bits]

def payload (p : Pattern) := Framing.encodePadded ((encode p).map tag)
def unpack (b : BinString) := do
  let words ← Framing.decodePadded b
  decode (← words.mapM name)

private theorem unpack_payload (p : Pattern) : unpack (payload p) = some p := by
  have readTags : ∀ ss : List String, (ss.map tag).mapM name = some ss := by
    intro ss; induction ss <;> simp_all [List.mapM_cons,pure]
  simp [unpack,payload,Framing.decodePadded_encode,readTags,Mettapedia.OSLF.MeTTaIL.PatternTokens.decode_encode]

mutual
  def tree : Pattern → Tree
    | .apply op args => .node (tag op) (trees args)
    | p => .leaf (payload p)
  def trees : List Pattern → List Tree
    | [] => []
    | p :: ps => tree p :: trees ps
end
theorem trees_eq (xs : List Pattern) : trees xs = xs.map tree := by induction xs <;> simp_all [trees]

mutual
  def term? : Tree → Option Pattern
    | .leaf b => unpack b
    | .node c args => do return .apply (← name c) (← terms? args)
  def terms? : List Tree → Option (List Pattern)
    | [] => some []
    | t :: ts => do return (← term? t) :: (← terms? ts)
end
mutual
  theorem term_tree : ∀ p : Pattern, term? (tree p) = some p
    | .apply c ps => by simp [term?,tree,terms_trees]
    | .bvar _ | .fvar _ | .lambda _ _ | .multiLambda _ _ _ | .subst _ _ | .collection _ _ _ => unpack_payload _
  theorem terms_trees : ∀ xs : List Pattern, terms? (trees xs) = some xs
    | [] => rfl
    | x::xs => by simp [terms?,trees,term_tree,terms_trees]
end

theorem tree_injective : Function.Injective tree := by
  intro x y h
  exact Option.some.inj (by simpa only [term_tree] using congrArg term? h)
end Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
