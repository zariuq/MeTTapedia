module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Paths
public import Mettapedia.Machines.TIsa.EquationCompiler.Bindings
public import Mettapedia.Machines.TIsa.Scalar
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Where a non-tail value returns

The lexical environment at a call site has one entry for each live
name in its scope. The body waiting for the result has exactly one more
binder. The source holds this continuation as code. A return address
lets a machine recover the same code from the original function.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

abbrev Env (n : Nat) := Fin n → Word

/-- After classifying producers that use the function, an ordinary
binding evaluates locally. A waiting binding can suspend in its producer.
The port determines which arguments a transfer can supply.
Both continuations are under one lexical binder. -/
inductive Tree (Port : Nat → Type) : Nat → Type 1 where
  | answer {d : Nat} (e : Expr (Fin d) Word) : Tree Port d
  | other {d : Nat} : Tree Port d
  | choose {d : Nat} (t : Expr (Fin d) Word) (truth : Word → Bool)
      (yes no : Tree Port d) : Tree Port d
  | assign {d : Nat} (a : Value Word (Fin d)) (b : Tree Port (d+1)) : Tree Port d
  | again {d : Nat} (args : Port d) : Tree Port d
  | wait {d : Nat} (a : Tree Port d) (b : Tree Port (d+1)) : Tree Port d

structure ReturnSite (Port : Nat → Type) where
  depth : Nat
  body : Tree Port (depth+1)

variable {m d : Nat} {J : Nat → Type}

/-- A single function needs only the new arguments at a back edge.
A group can instantiate the very same syntax with named destinations. -/
abbrev BackEdge (m d : Nat) := Fin m → Expr (Fin d) Word
abbrev Phrase (m : Nat) := Tree (BackEdge m)
abbrev Site (m : Nat) := ReturnSite (BackEdge m)
abbrev FunctionBody (m : Nat) := Phrase m m

/-- Lookup consumes the root-to-site direction sequence. -/
def lookup : {d : Nat} → Tree J d → Path → Option (ReturnSite J)
  | _, .choose _ _ a _, false :: p => lookup a p
  | _, .choose _ _ _ b, true :: p => lookup b p
  | _, .assign _ b, true :: p => lookup b p
  | d, .wait _ b, [] => some ⟨d,b⟩
  | _, .wait a _, false :: p => lookup a p
  | _, .wait _ b, true :: p => lookup b p
  | _, _, _ => none

def sites : {d : Nat} → Tree J d → List Path
  | _, .choose _ _ a b => (sites a).map (false :: ·) ++ (sites b).map (true :: ·)
  | _, .assign _ b => (sites b).map (true :: ·)
  | _, .wait a b => [] :: ((sites a).map (false :: ·) ++ (sites b).map (true :: ·))
  | _, _ => []

/-- Room for saved variables excluding the return address. -/
def capacity : {d : Nat} → Tree J d → Nat
  | _, .choose _ _ a b => max (capacity a) (capacity b)
  | _, .assign _ b => capacity b
  | d, .wait a b => max d (max (capacity a) (capacity b))
  | _, _ => 0

theorem listed {b : Tree J d} {p : Path} {k : ReturnSite J} (atSite : lookup b p = some k) :
    p ∈ sites b ∧ k.depth ≤ capacity b := by
  induction b generalizing p with
  | answer | other | again => cases p <;> simp [lookup] at atSite
  | assign a b ih =>
    rcases p with _|⟨_|_,p⟩ <;> simp only [lookup,reduceCtorEq] at atSite
    obtain ⟨mem,le⟩ := ih atSite
    exact ⟨List.mem_map.mpr ⟨p,mem,rfl⟩,le⟩
  | choose _ _ a b ha hb =>
    rcases p with _|⟨_|_,p⟩ <;> simp only [lookup,reduceCtorEq] at atSite
    · obtain ⟨mem,le⟩ := ha atSite
      exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩), le_max_of_le_left le⟩
    · obtain ⟨mem,le⟩ := hb atSite
      exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨p,mem,rfl⟩), le_max_of_le_right le⟩
  | wait a b ha hb =>
    rcases p with _|⟨_|_,p⟩ <;> simp only [lookup] at atSite
    · cases atSite
      exact ⟨List.mem_cons_self,le_max_left ..⟩
    · obtain ⟨mem,le⟩ := ha atSite
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩)),
        le_max_of_le_right (le_max_of_le_left le)⟩
    · obtain ⟨mem,le⟩ := hb atSite
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨p,mem,rfl⟩)),
        le_max_of_le_right (le_max_of_le_right le)⟩

/-- Preserve the whole subtree at a place, not merely its outermost
instruction. Paths are extended in constant time by cons. -/
def Located (f : Tree J m) (p : Path) (b : Tree J d) :=
  ∀ r, lookup f (p.reverse ++ r) = lookup b r

variable {f : Tree J m} {p : Path}

theorem root (f : Tree J m) : Located f [] f := fun _ => rfl

theorem Located.left {test : Expr (Fin d) Word} {truth : Word → Bool} {a b : Tree J d}
    (loc : Located f p (.choose test truth a b)) : Located f (false :: p) a := by
  intro r
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,lookup] using
    loc (false :: r)

theorem Located.right {test : Expr (Fin d) Word} {truth : Word → Bool} {a b : Tree J d}
    (loc : Located f p (.choose test truth a b)) : Located f (true :: p) b := by
  intro r
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,lookup] using
    loc (true :: r)

theorem Located.body {a : Value Word (Fin d)} {b : Tree J (d+1)}
    (loc : Located f p (.assign a b)) : Located f (true :: p) b := by
  intro r
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,lookup] using
    loc (true :: r)

theorem Located.producer {a : Tree J d} {b : Tree J (d+1)}
    (loc : Located f p (.wait a b)) : Located f (false :: p) a := by
  intro r
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,lookup] using
    loc (false :: r)

theorem Located.waiting {a : Tree J d} {b : Tree J (d+1)}
    (loc : Located f p (.wait a b)) :
    lookup f p.reverse = some ⟨d,b⟩ ∧ Located f (true :: p) b := by
  refine ⟨by simpa only [List.append_nil,lookup] using loc [],?_⟩
  intro r
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,lookup] using
    loc (true :: r)

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
