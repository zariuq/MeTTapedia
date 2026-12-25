module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Terms
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Pi

/-!
# Magma tables as lists of numbers

A magma on `Fin N` is written as a list of `N` rows of `N` entries below `N`, and an assignment as a
list of entries below `N`.

* `allOver A m` lists all words of length `m` over `A` (`mem_allOver`), and is primitive recursive
  (`allOver_primrec`). It gives the list `tablesN N` of all tables.
* `evalT` evaluates a term on a table and an assignment, and agrees with the evaluation in the magma
  (`evalT_eq`). For a fixed term it is primitive recursive in the table and the assignment
  (`evalT_primrec`); `Magma.Enumeration` adds the term as an argument.
* `allPairs` checks a list of equations on a table and an assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Tables

/-! ## 1. Enumerating lists -/

def stepLists {β : Type} (A : List β) (L : List (List β)) : List (List β) :=
  L.flatMap fun l => A.map fun a => a :: l

/-- All lists of length `m` over the alphabet `A`. -/
def allOver {β : Type} (A : List β) (m : ℕ) : List (List β) := (stepLists A)^[m] [[]]

theorem mem_allOver {β : Type} (A : List β) :
    ∀ (m : ℕ) (l : List β), l ∈ allOver A m ↔ l.length = m ∧ ∀ a ∈ l, a ∈ A
  | 0, l => by
      simp only [allOver, Function.iterate_zero, id_eq, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | m + 1, l => by
      rw [allOver, Function.iterate_succ_apply', ← allOver]
      simp only [stepLists, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨l', hl', a, ha, rfl⟩
        obtain ⟨h1, h2⟩ := (mem_allOver A m l').mp hl'
        refine ⟨by simp [h1], ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        exacts [ha, h2 x hx]
      · rintro ⟨h1, h2⟩
        cases l with
        | nil => simp at h1
        | cons a l' =>
            exact ⟨l', (mem_allOver A m l').mpr ⟨by simpa using h1,
              fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩, a, h2 a List.mem_cons_self, rfl⟩

theorem allOver_primrec {β : Type} [Primcodable β] : Primrec₂ (allOver (β := β)) := by
  have hstep : Primrec₂ (stepLists (β := β)) :=
    Primrec.list_flatMap Primrec.snd
      (Primrec.list_map (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  exact Primrec.nat_iterate Primrec.snd (Primrec.const [[]])
    (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

/-! ## 2. Evaluation on list tables -/

def evalT (T : List (List ℕ)) (γ : List ℕ) : MagmaTerm → ℕ
  | .var i => γ.getD i 0
  | .ap a b => (T.getD (evalT T γ a) []).getD (evalT T γ b) 0

theorem evalT_primrec : ∀ t : MagmaTerm, Primrec (fun p : List (List ℕ) × List ℕ => evalT p.1 p.2 t)
  | .var i => (Primrec.list_getD 0).comp Primrec.snd (Primrec.const i)
  | .ap a b => (Primrec.list_getD 0).comp
      ((Primrec.list_getD []).comp Primrec.fst (evalT_primrec a)) (evalT_primrec b)

/-- Agreement with the semantics, for a table whose lookups give the operation. -/
theorem evalT_eq {N : ℕ} (op : Fin N → Fin N → Fin N) (T : List (List ℕ))
    (hT : ∀ i j : Fin N, (T.getD i []).getD j 0 = (op i j).val) (γ : ℕ → Fin N) (γl : List ℕ) :
    ∀ t : MagmaTerm, (∀ i, t.occurs i = true → γl.getD i 0 = (γ i).val) → evalT T γl t = (t.eval op γ).val
  | .var i, h => h i (by simp [MagmaTerm.occurs])
  | .ap a b, h => by
      simp only [evalT, MagmaTerm.eval]
      rw [evalT_eq op T hT γ γl a (fun i hi => h i (by simp [MagmaTerm.occurs, hi])),
        evalT_eq op T hT γ γl b (fun i hi => h i (by simp [MagmaTerm.occurs, hi]))]
      exact hT _ _

/-! ## 3. Tables and assignments -/

def rowsN (N : ℕ) : List (List ℕ) := allOver (List.range N) N

def tablesN (N : ℕ) : List (List (List ℕ)) := allOver (rowsN N) N

theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

def tableList {N : ℕ} (op : Fin N → Fin N → Fin N) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn fun j => (op i j).val

theorem tableList_lookup {N : ℕ} (op : Fin N → Fin N → Fin N) (i j : Fin N) :
    ((tableList op).getD i []).getD j 0 = (op i j).val := by
  simp only [tableList]
  rw [getD_ofFn _ _ _ i.2, getD_ofFn _ _ _ j.2]

theorem tableList_mem {N : ℕ} (op : Fin N → Fin N → Fin N) : tableList op ∈ tablesN N := by
  refine (mem_allOver _ _ _).mpr ⟨by simp [tableList], ?_⟩
  intro row hrow
  simp only [tableList, List.mem_ofFn] at hrow
  obtain ⟨i, rfl⟩ := hrow
  refine (mem_allOver _ _ _).mpr ⟨by simp, ?_⟩
  intro a ha
  simp only [List.mem_ofFn] at ha
  obtain ⟨j, rfl⟩ := ha
  exact List.mem_range.mpr (op i j).2

/-- The operation of an enumerated table. -/
def opOf (n : ℕ) (T : List (List ℕ)) : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) :=
  fun i j => ⟨(T.getD i []).getD j 0 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem lookup_lt {n : ℕ} {T : List (List ℕ)} (hT : T ∈ tablesN (n + 1)) (i j : Fin (n + 1)) :
    (T.getD i []).getD j 0 < n + 1 := by
  obtain ⟨hlen, hrows⟩ := (mem_allOver _ _ _).mp hT
  have hi : (i : ℕ) < T.length := by rw [hlen]; exact i.2
  have hrow : T.getD i [] = T[(i : ℕ)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  obtain ⟨hlen', hents⟩ := (mem_allOver _ _ _).mp (hrows _ (List.getElem_mem hi))
  have hj : (j : ℕ) < T[(i : ℕ)].length := by rw [hlen']; exact j.2
  have hent : T[(i : ℕ)].getD j 0 = T[(i : ℕ)][(j : ℕ)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hrow, hent]
  exact List.mem_range.mp (hents _ (List.getElem_mem hj))

theorem opOf_lookup {n : ℕ} {T : List (List ℕ)} (hT : T ∈ tablesN (n + 1)) (i j : Fin (n + 1)) :
    (T.getD i []).getD j 0 = (opOf n T i j).val := by
  simp only [opOf]
  exact (Nat.mod_eq_of_lt (lookup_lt hT i j)).symm

def asgOf (n : ℕ) (γl : List ℕ) : ℕ → Fin (n + 1) :=
  fun i => ⟨γl.getD i 0 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-! ## 4. The laws -/

def allPairs (T : List (List ℕ)) (γl : List ℕ) (L : List (MagmaTerm × MagmaTerm)) : Bool :=
  L.all fun r => evalT T γl r.1 == evalT T γl r.2

theorem allPairs_primrec :
    ∀ L : List (MagmaTerm × MagmaTerm), Primrec (fun p : List (List ℕ) × List ℕ => allPairs p.1 p.2 L)
  | [] => Primrec.const true
  | r :: L => by
      have h1 : Primrec (fun p : List (List ℕ) × List ℕ => evalT p.1 p.2 r.1 == evalT p.1 p.2 r.2) :=
        Primrec.beq.comp (evalT_primrec r.1) (evalT_primrec r.2)
      exact (Primrec.and.comp h1 (allPairs_primrec L)).of_eq fun p => by simp [allPairs]

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Tables
