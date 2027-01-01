module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Equations
public import Mettapedia.GSLT.Compilation.BottomUp.Discovery

/-!
# When no answer can have a given shape

A question is summarized by its key. An edge follows a call that
can supply an output, including through a continuation or a choice.
A terminal can answer directly with a value of the desired shape.
An unknown result may always be classified as a possible direct hit.

Every concrete clause represented by the same key must be covered.
Choosing keys by function alone is fine when using the union of
the clauses of that function. Selecting clauses by an input
constructor but remembering only a function name can lose answers.

This is an output analysis. The absence of a possible result does
not imply termination or permission to omit an effect.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Shapes

open AnswerSearch

universe u v w
variable {Q : Type u} {V : Type v} {K : Type w}

structure Summary (Q : Type u) (V : Type v) (K : Type w) where
  key : Q → K
  accepts : V → Prop
  hit : K → Prop
  calls : K → List K

variable (s : Summary Q V K)

/-- The producer of a let or collapse can govern whether the body
runs. Only the body can supply an answer of the enclosing expression. -/
inductive Accounts (k : K) : Code Q V → Prop where
  | unknown {t} : s.hit k → Accounts k t
  | empty : Accounts k .empty
  | value {v} : (s.accepts v → s.hit k) → Accounts k (.quote v)
  | ask {q} : s.key q ∈ s.calls k → Accounts k (.call q)
  | choices {a b} : Accounts k a → Accounts k b → Accounts k (.superpose a b)
  | through {e f} : (∀ x, Accounts k (f x)) → Accounts k (.letE e f)
  | first {e} : Accounts k e → Accounts k (.once e)
  | collected {e f} : (∀ bag, Accounts k (f bag)) → Accounts k (.collapse e f)

/-- A finite path to a hit. Unproductive cycles alone do not suffice. -/
inductive May : K → Prop where
  | now {k} : s.hit k → May k
  | via {k other} : other ∈ s.calls k → May other → May k

def Restricts (k : K) (p : Search V) : Prop :=
  ∀ r, p r → ∀ v ∈ r.visible, s.accepts v → May s k

variable {s} {k : K} {o : Order}

private theorem append {p q : Search V} (first : Restricts s k p) (later : Restricts s k q) :
    Restricts s k (Search.append p q) := by
  rintro (xs | xs)
  · rintro (h | ⟨ys,zs,h,g,rfl⟩)
    · exact first _ h
    · intro v mem
      exact (List.mem_append.mp mem).elim (first _ h v) (later _ g v)
  · rintro ⟨ys,zs,h,g,rfl⟩ v mem
    exact (List.mem_append.mp mem).elim (first _ h v) (later _ g v)

private theorem fed {f : V → Search V} (every : ∀ x, Restricts s k (f x)) (r : Report V) :
    Restricts s k (Search.feed f r) := by
  have series (tail : Search V) (last : Restricts s k tail) (xs : List V) :
      Restricts s k (Search.series f tail xs) := by
    induction xs with
    | nil => exact last
    | cons x _ ih => exact append (every x) ih
  cases r with
  | more xs => exact series (fun r => r = .more []) (by rintro _ rfl; simp [Report.visible]) xs
  | done xs => exact series (fun r => r = .done []) (by rintro _ rfl; simp [Report.visible]) xs

theorem Accounts.safe {e : Code Q V} {ρ : Replies Q V} (coverage : Accounts s k e)
    (assumeCalls : ∀ q, Restricts s (s.key q) (ρ q)) (order : Order) :
    Restricts s k (e.eval order ρ) := by
  induction coverage with
  | unknown possible => exact fun _ _ _ _ _ => .now possible
  | empty =>
    rintro r (rfl | rfl) <;> simp [Report.visible]
  | value straight =>
    rintro r (rfl | rfl) v mem accept
    · contradiction
    · exact .now (straight (List.mem_singleton.mp mem ▸ accept))
  | @ask q edge =>
    rintro r (rfl | witness) v mem accept
    · contradiction
    · exact .via edge (assumeCalls q r witness v mem accept)
  | choices _ _ a b =>
    rintro r (h | ⟨_,h⟩)
    · exact append a b r h
    · exact append b a r h
  | through _ ih =>
    rintro r ⟨produced,_,used⟩
    exact fed ih produced r used
  | first _ ih =>
    rintro _ ⟨r,emitted,rfl⟩ v visible
    apply ih r emitted v
    rcases r with (_|⟨a,xs⟩)|(_|⟨a,xs⟩) <;>
      simp [Search.first, Report.visible] at visible ⊢ <;> exact .inl visible
  | collected _ ih =>
    rintro r (⟨xs,_,h⟩|⟨_,rfl⟩)
    · exact ih _ r h
    · simp [Report.visible]

theorem visible {program : Equations Q V}
    (admitted : ∀ q, Accounts s (s.key q) (program q)) (order : Order) :
    ∀ q, Restricts s (s.key q) (program.runs order q) := by
  let allowed : Replies Q V := fun q r => ∀ v ∈ r.visible, s.accepts v → May s (s.key q)
  have covers : program.runs order ≤ allowed := by
    refine Reported.least (D := allowed) ?_ ?_
    · simp [allowed,Report.visible]
    · intro ρ small q
      exact (admitted q).safe (fun x => small x) order
  exact fun q => covers q

theorem May.path {roots : List K} (possible : May s k)
    (reached : Discovery.Reachable s.calls roots k) :
    ∃ x, Discovery.Reachable s.calls roots x ∧ s.hit x := by
  induction possible with
  | now h => exact ⟨_,reached,h⟩
  | via edge _ ih => exact ih (.next reached edge)

/-- Every returned value, even before completion, is accounted for
by an inspected key in the finite closure. -/
theorem prune {program : Equations Q V} {stop : K → K → Prop} {roots table : List K}
    {visits : ℕ} (admitted : ∀ q, Accounts s (s.key q) (program q))
    (checked : Discovery.Run stop s.calls [] roots (.made table) visits)
    (clear : ∀ x ∈ table, ¬s.hit x)
    {q : Q} (root : s.key q ∈ roots) {r : Report V} (observed : program.runs o q r) :
    ∀ v ∈ r.visible, ¬s.accepts v := by
  intro v mem matched
  have may := visible admitted o q r observed v mem matched
  obtain ⟨x,path,leaf⟩ := may.path (Discovery.Reachable.root root)
  exact clear x ((checked.exactly x).mpr path) leaf

end Mettapedia.GSLT.Compilation.BottomUp.Shapes
