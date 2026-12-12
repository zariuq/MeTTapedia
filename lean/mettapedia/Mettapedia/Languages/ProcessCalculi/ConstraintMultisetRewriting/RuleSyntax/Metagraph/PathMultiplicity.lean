module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PersistentParts

/-! # Counting focus positions without enumerating them
In a chronological graph each child port contributes its child's path count,
including repeated ports to the same address. Roots are a separate observer.
The reference produces the actual part paths; the count fold builds none.
The bound counts graph items, not constant-time arithmetic on arbitrary naturals.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PathMultiplicity
open Mettapedia.Algorithms.Compression.CompactDag
open KolmogorovComplexity (BinString)

def alternatives : Nat → List (List Path) → List Path
  | _,[] => []
  | k,ps :: rest => ps.map (k :: ·) ++ alternatives (k+1) rest

theorem alternatives_length (k : Nat) (parts : List (List Path)) :
    (alternatives k parts).length = (parts.map List.length).sum := by
  induction parts generalizing k with
  | nil => rfl
  | cons _ _ ih => simp [alternatives,ih]

/-- At the focus itself the empty path is a hit. For well-formed acyclic
graphs no proper descendant can lead back to it. -/
def values {A : Type} (focus : Nat) (hit miss : A) (join : List A → A) :
    Heap → List A → Option (List A)
  | [],vs => some vs
  | r :: rs,vs => do
    let a ← if vs.length = focus then some hit else interpret (fun _ => miss) (fun _ => join) vs r
    values focus hit miss join rs (vs ++ [a])

def paths (h : Heap) (focus : Nat) := values focus ([[]] : List Path) [] (alternatives 0) h []
def counts (h : Heap) (focus : Nat) := values focus 1 0 List.sum h []

private theorem count_step (r : Record) (ps : List (List Path)) :
    interpret (fun _ => 0) (fun _ => List.sum) (ps.map List.length) r =
      (interpret (fun _ => ([] : List Path)) (fun _ => alternatives 0) ps r).map List.length := by
  cases r with
  | leaf => rfl
  | node tag kids =>
    rw [interpret,interpret,gather_map]
    cases gather ps kids <;> simp [alternatives_length]

theorem exact_from (h : Heap) (focus : Nat) (ps : List (List Path)) :
    values focus 1 0 List.sum h (ps.map List.length) =
      (values focus ([[]] : List Path) [] (alternatives 0) h ps).map (List.map List.length) := by
  induction h generalizing ps with
  | nil => rfl
  | cons r rs ih =>
    rw [values,values,List.length_map]
    by_cases atFocus : ps.length = focus
    · rw [ite_eq_left atFocus,ite_eq_left atFocus]
      have step := ih (ps ++ [[[]]])
      rw [List.map_append] at step
      exact step
    · rw [ite_eq_right atFocus,ite_eq_right atFocus,count_step]
      cases test : interpret (fun _ => ([] : List Path)) (fun _ => alternatives 0) ps r with
      | none => rfl
      | some found => simpa using ih (ps++[found])

theorem counts_equal_paths (h : Heap) (focus : Nat) :
    counts h focus = (paths h focus).map (List.map List.length) := exact_from h focus []

private theorem values_append {A : Type} (focus : Nat) (hit miss : A) (join : List A → A)
    (pre suff : Heap) (vs : List A) :
    values focus hit miss join (pre++suff) vs =
      (values focus hit miss join pre vs).bind (values focus hit miss join suff) := by
  induction pre generalizing vs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append,values]
    split <;> simp [ih,Option.bind_assoc]

def doubled : Nat → Heap
  | 0 => [.leaf []]
  | n+1 => doubled n ++ [.node [] [n,n]]

theorem diamond_counts (n : Nat) : ∃ cs, counts (doubled n) 0 = some cs ∧
    cs.length = n+1 ∧ cs[n]? = some (2^n) := by
  induction n with
  | zero => exact ⟨[1],rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨cs,ok,len,atN⟩ := ih
    refine ⟨cs ++ [2^n + 2^n],?_,by simp [len],?_⟩
    · unfold counts at *
      rw [doubled,values_append,ok]
      have nonempty : cs ≠ [] := by intro nil; simp [nil] at len
      simp [values,nonempty,interpret,gather,atN]
    · have h : (cs ++ [2^n + 2^n])[cs.length]? = some (2^n + 2^n) := by simp
      rw [len] at h
      simpa only [pow_succ,Nat.mul_two] using h

#print axioms counts_equal_paths
#print axioms diamond_counts
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PathMultiplicity
