module

public import Mettapedia.GSLT.Parsing.ScopedGrammarTranslation

/-!
# Keyed stacks and reference counts

An update pushes a value or increments a count, and records only
the affected key. Undo pops the stack or decrements the count.
Repeated writes to one key contribute repeatedly, including when
several aliases in the same declaration name the same key.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar.Cells

variable {K A V : Type} [DecidableEq K]

def change (t : K → A) (key : K) (f : A → A) (k : K) :=
  if k = key then f (t key) else t k

def write (push : V → A → A) (t : K → A) (edits : List (K × V)) :=
  edits.foldl (fun u entry => change u entry.1 (push entry.2)) t

def install (push : V → A → A) : List (K × V) → (K → A) → List K → (K → A) × List K
  | [], t, log => (t,log)
  | (key,value) :: entries, t, log =>
    install push entries (change t key (push value)) (key :: log)

def rewind (drop : A → A) : List K → (K → A) → (K → A) × Nat
  | [], t => (t,0)
  | key :: log, t =>
    let (previous,n) := rewind drop log (change t key drop)
    (previous,n+1)

variable (push : V → A → A) (drop : A → A) (t : K → A) (old : List K) (edits : List (K × V))

theorem cancel (undo : ∀ v x, drop (push v x) = x) (k : K) (v : V) :
    change (change t k (push v)) k drop = t := by
  funext i
  by_cases h : i = k <;> simp [change,h,undo]

theorem current : (install push edits t old).1 = write push t edits := by
  induction edits generalizing old t with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨k,v⟩ := pair
    rw [install,ih]
    rfl

theorem keys : (install push edits t old).2 = (edits.map Prod.fst).reverse ++ old := by
  induction edits generalizing old t with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨k,v⟩ := pair
    rw [install,ih]
    simp

theorem log_length : (install push edits t old).2.length = edits.length + old.length := by
  simp [keys]

theorem restore_count : (rewind drop old t).2 = old.length := by
  induction old generalizing t with
  | nil => rfl
  | cons k rest ih => simp only [rewind,ih,List.length_cons]

theorem restore (undo : ∀ v x, drop (push v x) = x) :
    (rewind drop (install push edits t old).2 (install push edits t old).1).1 =
      (rewind drop old t).1 := by
  induction edits generalizing old t with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨k,v⟩ := pair
    rw [install,ih,rewind,cancel push drop _ undo]

theorem untouched (i : K) (absent : i ∉ old) : (rewind drop old t).1 i = t i := by
  induction old generalizing t with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.mem_cons,not_or] at absent
    rw [rewind]
    exact (ih (change t k drop) absent.2).trans (ite_eq_right absent.1)

theorem latest (u : K → List V) (names : List K) (value : V) (k : K) :
    (write List.cons u (names.map (fun x => (x,value))) k).head? =
      if k ∈ names then some value else (u k).head? := by
  induction names generalizing u with
  | nil => simp [write]
  | cons x names ih =>
    change (write List.cons (change u x (List.cons value)) (names.map _) k).head? = _
    rw [ih]
    by_cases h : k ∈ names <;> by_cases same : k = x <;> simp [change,h,same]

theorem height (u : K → List V) (names : List K) (value : V) (k : K) :
    (write List.cons u (names.map (fun x => (x,value))) k).length =
      (u k).length + names.count k := by
  induction names generalizing u with
  | nil => simp [write]
  | cons x names ih =>
    change (write List.cons (change u x (List.cons value)) (names.map _) k).length = _
    rw [ih]
    by_cases same : k = x
    · simp [change,same]
      omega
    · simp [change,same,Ne.symm same]

end Mettapedia.GSLT.Parsing.ScopedGrammar.Cells
