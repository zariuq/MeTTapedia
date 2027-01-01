module

public import Mettapedia.GSLT.Compilation.BottomUp.VariadicEmbedding
public import Mettapedia.GSLT.Compilation.BottomUp.DiscoveryPaths
public import Mathlib.Basic.Finite.Prod

/-!
# Termination with a computed head and a variadic argument spine

The head of a form is itself a term. It must compare to the head,
with descent allowed *inside* that comparison. Only arguments may be
skipped as siblings. At the top, two calls must have the same judgment
and the same number of inputs, compared position by position.

Labels distinguish tokens, the hole marking a formal, and expression
nodes. A finite projection is needed only for stopping. A shared
definition is still found by its complete memo key.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Application

open Ranked Variadic Set.PartiallyWellOrderedOn

universe u v w
variable {L : Type u}

/-- The first child of a nonempty form has a distinguished role. -/
inductive Inside : Form L → Form L → Prop where
  | descend {x : Form L} {op : L} {n} {g : Fin n → Form L} (i) :
      Inside x (g i) → Inside x (.node (op,n) g)
  | leaf {op : L} {f g : Fin 0 → Form L} : Inside (.node (op,0) f) (.node (op,0) g)
  | spine {op : L} {m n} {f : Fin (m+1) → Form L} {g : Fin (n+1) → Form L}
      (e : Fin m → Fin n) (mono : StrictMono e) :
      Inside (f 0) (g 0) → (∀ i, Inside (f i.succ) (g (e i).succ)) →
      Inside (.node (op,m+1) f) (.node (op,n+1) g)

theorem Inside.self (x : Form L) : Inside x x := by
  induction x with
  | node op f ih =>
    obtain ⟨l, n⟩ := op
    cases n with
    | zero => exact .leaf
    | succ n => exact .spine id strictMono_id (ih 0) (fun i => ih i.succ)

theorem Inside.chain {x y z : Form L} (xy : Inside x y) (yz : Inside y z) : Inside x z := by
  induction yz generalizing x with
  | descend i _ ih => exact .descend i (ih xy)
  | leaf =>
    cases xy with
    | descend i => exact Fin.elim0 i
    | leaf => exact .leaf
  | @spine op m n u v g mg _ _ head tail =>
    cases xy with
    | descend i part =>
      refine Fin.cases (motive := fun i => Inside x (u i) → Inside x (.node (op,n+1) v)) ?_ ?_ i part
      · exact fun sub => .descend 0 (head sub)
      · exact fun j sub => .descend (g j).succ (tail j sub)
    | spine f mf a b => exact .spine (g ∘ f) (mg.comp mf) (head a) fun i => tail _ (b i)

instance : IsPreorder (Form L) Inside where
  refl := Inside.self
  trans _ _ _ := Inside.chain

/-- Keeping the head fixed is stricter than ordinary ordered embedding.
The same small-size rejection is therefore sound. -/
theorem Inside.embeds {x y : Form L} (h : Inside x y) : Embedded x y := by
  induction h with
  | descend i _ ih => exact .dive i ih
  | leaf => exact .couple id strictMono_id (fun i => Fin.elim0 i)
  | @spine op m n f g e mono _ _ head tail =>
    let extend : Fin (m+1) → Fin (n+1) := Fin.cons 0 fun i => (e i).succ
    have order : StrictMono extend := by
      intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · simp
      · simp [extend]
      · simp
      · simpa [extend] using (fun h => mono h : a < b → e a < e b)
    refine .couple extend order ?_
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [extend] using head
    · simpa [extend] using tail j

/-- A coupled application tests one head and runs the greedy list
comparison on the remaining fields. -/
theorem coupled {op : L} {m n : ℕ} (a : Fin (m+1) → Form L) (b : Fin (n+1) → Form L)
    (head : Inside (a 0) (b 0))
    (fields : List.SublistForall₂ Inside (List.ofFn fun i : Fin m => a i.succ)
      (List.ofFn fun i : Fin n => b i.succ)) :
    Inside (.node (op,m+1) a) (.node (op,n+1) b) := by
  obtain ⟨e, mono, all⟩ := Fields.positions fields
  exact .spine e mono head all

/-- Choose a recurring root with the same status, leaf or application.
For applications first thin the heads to a monotone subsequence and
only then apply Higman's lemma to the remaining arguments. -/
theorem ordered [Finite L] : WellQuasiOrdered (@Inside L) := by
  rw [← Set.partiallyWellOrderedOn_univ_iff, iff_not_exists_isMinBadSeq Tree.nodes]
  rintro ⟨f, bad, minimal⟩
  have below : (Tree.childrenOf f).PartiallyWellOrderedOn Inside := by
    apply children_ordered bad minimal
    rintro _ ⟨i, ⟨l,n⟩, args, j, h, rfl⟩
    refine ⟨i, ?_⟩
    rw [h]
    exact ⟨Tree.child_lt args j, fun _ => .descend j⟩
  let tag (x : Form L) := (x.root.1, decide (x.root.2 = 0))
  obtain ⟨g, hg⟩ := (Finite.wellQuasiOrdered (@Eq (L × Bool))).exists_monotone_subseq
    (tag ∘ f)
  let op := (f (g 0)).root.1
  have expose (i : ℕ) : ∃ n, ∃ args : Fin n → Form L,
      f (g i) = .node (op,n) args ∧ (n = 0 ↔ (f (g 0)).root.2 = 0) := by
    have eq : tag (f (g 0)) = tag (f (g i)) := hg 0 i (Nat.zero_le _)
    generalize f (g i) = t at eq ⊢
    cases t with
    | node a args =>
      obtain ⟨l,n⟩ := a
      have sym : op = l := congrArg Prod.fst eq
      subst l
      exact ⟨n, args, rfl, decide_eq_decide.mp (congrArg Prod.snd eq.symm)⟩
  have nodeAt := expose
  choose n args shape using expose
  by_cases zero : (f (g 0)).root.2 = 0
  · apply bad.2 _ _ (g.strictMono Nat.zero_lt_one)
    rw [(shape 0).1, (shape 1).1]
    have h {m k : ℕ} (em : m = 0) (ek : k = 0) (x : Fin m → Form L) (y : Fin k → Form L) :
        Inside (.node (op,m) x) (.node (op,k) y) := by
      subst m k
      exact .leaf
    exact h ((shape 0).2.mpr zero) ((shape 1).2.mpr zero) _ _
  have split (i : ℕ) : ∃ k, ∃ xs : Fin (k+1) → Form L, f (g i) = .node (op,k+1) xs := by
    obtain ⟨m, xs, same, iff⟩ := nodeAt i
    cases m with
    | zero => exact (zero (iff.mp rfl)).elim
    | succ k => exact ⟨k, xs, same⟩
  choose k xs eq using split
  obtain ⟨s, orderedHeads⟩ := below.exists_monotone_subseq (f := fun i => xs i 0)
    (fun i => ⟨g i, (op,k i + 1), xs i, 0, eq i, rfl⟩)
  have lists := partiallyWellOrderedOn_sublistForall₂ _ below
  obtain ⟨i, j, lt, part⟩ := lists.exists_lt
    (f := fun m => List.ofFn fun a : Fin (k (s m)) => xs (s m) a.succ) (by
      intro m x hx
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨g (s m), (op,k (s m) + 1), xs (s m), a.succ, eq (s m), rfl⟩)
  apply bad.2 _ _ (g.strictMono (s.strictMono lt))
  rw [eq, eq]
  exact coupled _ _ (orderedHeads _ _ lt.le) part

end Mettapedia.GSLT.Compilation.BottomUp.Application
