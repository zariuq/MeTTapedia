module

public import Mettapedia.GSLT.Control.SortedTerms

/-!
# Linear shapes: complements, meets and residuals

A linear shape is built from constructors and holes; each hole binds the subterm it stands for, in order. Over a sorted
signature:

* `complement`: the complement of a shape at a sort, from the sort's constructor list. With the shape it partitions the
  conforming terms (`complement_apart`, `complement_cover`, `complement_pairwise`). Its size is at most the shape's
  constructor nodes times the largest constructor list (`complement_length_le`).
* Apartness of shapes is decided by their meet (`Shape.apart_iff_meet`).
* Exhaustiveness and reachability are decided by the residual of the earlier shapes (`exhaustive_iff`,
  `reachable_iff`), and a residual shape is a witness of uncovered terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

/-- **A linear shape**: holes and constructors. Each hole binds the subterm it stands for, in order, so a shape is
linear by construction. -/
inductive Shape (Con : Type) where
  | hole
  | con (c : Con) (args : List (Shape Con))

namespace Shape

variable {Con : Type}

/-- `n` holes. -/
def holes (n : Nat) : List (Shape Con) := List.replicate n .hole

mutual
/-- The constructor nodes of a shape. -/
def nodes : Shape Con → Nat
  | .hole => 0
  | .con _ args => 1 + nodesArgs args

/-- The constructor nodes of a list of shapes. -/
def nodesArgs : List (Shape Con) → Nat
  | [] => 0
  | p :: ps => nodes p + nodesArgs ps
end

mutual
/-- The holes of a shape. -/
def holeCount : Shape Con → Nat
  | .hole => 1
  | .con _ args => holeCountArgs args

/-- The holes of a list of shapes. -/
def holeCountArgs : List (Shape Con) → Nat
  | [] => 0
  | p :: ps => holeCount p + holeCountArgs ps
end

end Shape

variable {V : TermView} [DecidableEq V.Con]

namespace Shape

mutual
/-- Whether a shape fits a term. -/
def fits : Shape V.Con → V.Term → Bool
  | .hole, _ => true
  | .con c args, t =>
      match V.view t with
      | some (c', ts) => decide (c = c') && fitsArgs args ts
      | none => false

/-- Whether shapes fit terms, position by position. -/
def fitsArgs : List (Shape V.Con) → List V.Term → Bool
  | [], [] => true
  | p :: ps, t :: ts => fits p t && fitsArgs ps ts
  | _, _ => false
end

mutual
/-- The subterms a shape's holes stand for, in order, when it fits. -/
def binds : Shape V.Con → V.Term → Option (List V.Term)
  | .hole, t => some [t]
  | .con c args, t =>
      match V.view t with
      | some (c', ts) => if c = c' then bindsArgs args ts else none
      | none => none

/-- The bindings of shapes fitted position by position. -/
def bindsArgs : List (Shape V.Con) → List V.Term → Option (List V.Term)
  | [], [] => some []
  | p :: ps, t :: ts =>
      match binds p t, bindsArgs ps ts with
      | some a, some b => some (a ++ b)
      | _, _ => none
  | _, _ => none
end

mutual
theorem binds_isSome : ∀ (p : Shape V.Con) (t : V.Term), (p.binds t).isSome = p.fits t
  | .hole, _ => rfl
  | .con c args, t => by
      simp only [binds, fits]
      split
      · rename_i c' ts _
        by_cases same : c = c'
        · simp [same, bindsArgs_isSome args ts]
        · simp [same]
      · rfl

theorem bindsArgs_isSome : ∀ (ps : List (Shape V.Con)) (ts : List V.Term),
    (bindsArgs ps ts).isSome = fitsArgs ps ts
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, t :: ts => by
      simp only [bindsArgs, fitsArgs, ← binds_isSome p t, ← bindsArgs_isSome ps ts]
      cases binds p t <;> cases bindsArgs ps ts <;> rfl
end

theorem fitsArgs_cons {p : Shape V.Con} {ps : List (Shape V.Con)} {t : V.Term} {ts : List V.Term} :
    fitsArgs (p :: ps) (t :: ts) = (p.fits t && fitsArgs ps ts) := rfl

theorem fits_con {c : V.Con} {args : List (Shape V.Con)} {t : V.Term} :
    (Shape.con c args).fits t = true ↔ ∃ ts, V.view t = some (c, ts) ∧ fitsArgs args ts = true := by
  cases viewed : V.view t with
  | none => simp [fits, viewed]
  | some pair =>
      obtain ⟨c', ts⟩ := pair
      simp only [fits, viewed, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, fitted⟩
        exact ⟨ts, ⟨rfl, rfl⟩, fitted⟩
      · rintro ⟨ts', ⟨rfl, rfl⟩, fitted⟩
        exact ⟨rfl, fitted⟩

theorem fitsArgs_length : ∀ {ps : List (Shape V.Con)} {ts : List V.Term}, fitsArgs ps ts = true →
    ps.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, fitted => by
      simp only [fitsArgs, Bool.and_eq_true] at fitted
      simp [fitsArgs_length fitted.2]

theorem fitsArgs_holes : ∀ {n : Nat} {ts : List V.Term}, fitsArgs (holes n) ts = decide (ts.length = n)
  | 0, [] => rfl
  | 0, _ :: _ => by simp [holes, fitsArgs]
  | _ + 1, [] => by simp [holes, fitsArgs]
  | n + 1, _ :: ts => by
      simp only [holes, List.replicate_succ, fitsArgs, fits, Bool.true_and, List.length_cons]
      rw [← holes, fitsArgs_holes]
      simp

theorem bindsArgs_cons {p : Shape V.Con} {ps : List (Shape V.Con)} {t : V.Term} {ts : List V.Term}
    {σ : List V.Term} : bindsArgs (p :: ps) (t :: ts) = some σ ↔
      ∃ σ₁ σ₂, p.binds t = some σ₁ ∧ bindsArgs ps ts = some σ₂ ∧ σ = σ₁ ++ σ₂ := by
  simp only [bindsArgs]
  cases p.binds t <;> cases bindsArgs ps ts <;> simp [eq_comm]

theorem bindsArgs_cons_none {p : Shape V.Con} {ps : List (Shape V.Con)} {t : V.Term} {ts : List V.Term} :
    bindsArgs (p :: ps) (t :: ts) = none ↔ p.binds t = none ∨ bindsArgs ps ts = none := by
  simp only [bindsArgs]
  cases p.binds t <;> cases bindsArgs ps ts <;> simp

theorem binds_con {c : V.Con} {args : List (Shape V.Con)} {t : V.Term} {c' : V.Con} {ts : List V.Term}
    (viewed : V.view t = some (c', ts)) : (Shape.con c args).binds t = if c = c' then bindsArgs args ts else none := by
  simp [binds, viewed]

mutual
theorem binds_length : ∀ (p : Shape V.Con) {t : V.Term} {σ : List V.Term}, p.binds t = some σ → σ.length = p.holeCount
  | .hole, _, _, bound => by
      simp only [binds, Option.some.injEq] at bound
      subst bound
      rfl
  | .con c args, t, σ, bound => by
      cases viewed : V.view t with
      | none => simp [binds, viewed] at bound
      | some pair =>
          obtain ⟨c', ts⟩ := pair
          rw [binds_con viewed] at bound
          split at bound
          · exact bindsArgs_length args bound
          · cases bound

theorem bindsArgs_length : ∀ (ps : List (Shape V.Con)) {ts : List V.Term} {σ : List V.Term},
    bindsArgs ps ts = some σ → σ.length = holeCountArgs ps
  | [], ts, σ, bound => by
      cases ts with
      | nil =>
          simp only [bindsArgs, Option.some.injEq] at bound
          subst bound
          rfl
      | cons _ _ => simp [bindsArgs] at bound
  | p :: ps, ts, σ, bound => by
      cases ts with
      | nil => simp [bindsArgs] at bound
      | cons t ts =>
          obtain ⟨σ₁, σ₂, first, second, rfl⟩ := bindsArgs_cons.mp bound
          simp [holeCountArgs, binds_length p first, bindsArgs_length ps second]
end

mutual
/-- The term with the shape whose holes stand for the given terms, in order; `d` stands for missing ones. -/
def instantiate (d : V.Term) : Shape V.Con → List V.Term → V.Term
  | .hole, σ => σ.headD d
  | .con c args, σ => V.build c (instantiateArgs d args σ)

/-- Terms with the shapes, their holes standing for the given terms in order. -/
def instantiateArgs (d : V.Term) : List (Shape V.Con) → List V.Term → List V.Term
  | [], _ => []
  | p :: ps, σ => instantiate d p (σ.take p.holeCount) :: instantiateArgs d ps (σ.drop p.holeCount)
end

mutual
/-- **A fitted term is its shape with its bindings.** -/
theorem instantiate_binds (d : V.Term) : ∀ (p : Shape V.Con) {t : V.Term} {σ : List V.Term}, p.binds t = some σ →
    instantiate d p σ = t
  | .hole, _, _, bound => by
      simp only [binds, Option.some.injEq] at bound
      subst bound
      rfl
  | .con c args, t, σ, bound => by
      cases viewed : V.view t with
      | none => simp [binds, viewed] at bound
      | some pair =>
          obtain ⟨c', ts⟩ := pair
          rw [binds_con viewed] at bound
          split at bound
          · rename_i same
            subst same
            simp only [instantiate]
            rw [instantiateArgs_bindsArgs d args bound]
            exact V.build_view viewed
          · cases bound

theorem instantiateArgs_bindsArgs (d : V.Term) : ∀ (ps : List (Shape V.Con)) {ts : List V.Term} {σ : List V.Term},
    bindsArgs ps ts = some σ → instantiateArgs d ps σ = ts
  | [], ts, _, bound => by
      cases ts with
      | nil => rfl
      | cons _ _ => simp [bindsArgs] at bound
  | p :: ps, ts, σ, bound => by
      cases ts with
      | nil => simp [bindsArgs] at bound
      | cons t ts =>
          obtain ⟨σ₁, σ₂, first, second, rfl⟩ := bindsArgs_cons.mp bound
          have length := binds_length p first
          simp only [instantiateArgs]
          rw [← length, List.take_left, List.drop_left, instantiate_binds d p first,
            instantiateArgs_bindsArgs d ps second]
end

end Shape

/-! ## Sorts -/

variable (sig : SortedSignature V)

mutual
/-- **Well-sorted shapes** of a sort. -/
inductive WellSorted : sig.Sorts → Shape V.Con → Prop
  | hole {s : sig.Sorts} : WellSorted s .hole
  | con {s : sig.Sorts} {c : V.Con} {args : List (Shape V.Con)} : c ∈ sig.constructors s →
      WellSortedArgs (sig.arguments c) args → WellSorted s (.con c args)

/-- Well-sorted shapes of a list of sorts, position by position. -/
inductive WellSortedArgs : List sig.Sorts → List (Shape V.Con) → Prop
  | nil : WellSortedArgs [] []
  | cons {s : sig.Sorts} {ss : List sig.Sorts} {p : Shape V.Con} {ps : List (Shape V.Con)} : WellSorted s p →
      WellSortedArgs ss ps → WellSortedArgs (s :: ss) (p :: ps)
end

variable {sig}

omit [DecidableEq V.Con] in
theorem WellSortedArgs.length : ∀ {ss : List sig.Sorts} {ps : List (Shape V.Con)}, WellSortedArgs sig ss ps →
    ss.length = ps.length
  | [], [], _ => rfl
  | [], _ :: _, sorted => by cases sorted
  | _ :: _, [], sorted => by cases sorted
  | _ :: _, _ :: _, sorted => by
      cases sorted with
      | cons _ rest => simp [WellSortedArgs.length rest]

/-! ## The complement of a shape -/

variable (sig)

mutual
/-- **The complement of a shape at a sort**: a different constructor of the sort with holes, or the same constructor
with its arguments fitting up to one position and outside the shape there. -/
def complement : sig.Sorts → Shape V.Con → List (Shape V.Con)
  | _, .hole => []
  | s, .con c args =>
      ((sig.constructors s).filter (fun c' => decide (c' ≠ c))).map
          (fun c' => .con c' (Shape.holes (sig.arguments c').length)) ++
        (complementArgs (sig.arguments c) args).map (.con c)

/-- The complement of shapes position by position: outside at the first position that differs. -/
def complementArgs : List sig.Sorts → List (Shape V.Con) → List (List (Shape V.Con))
  | s :: ss, p :: ps =>
      (complement s p).map (· :: Shape.holes ps.length) ++ (complementArgs ss ps).map (p :: ·)
  | _, _ => []
end

variable {sig}

mutual
/-- No term fits both a shape and a member of its complement. -/
theorem complement_apart : ∀ (s : sig.Sorts) (p : Shape V.Con) {q : Shape V.Con} {t : V.Term},
    q ∈ complement sig s p → q.fits t = true → p.fits t = false
  | _, .hole, _, _, member, _ => by simp [complement] at member
  | s, .con c args, q, t, member, fitted => by
      simp only [complement, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at member
      rcases member with ⟨c', ⟨_, apart⟩, rfl⟩ | ⟨qs, member, rfl⟩
      · obtain ⟨ts, viewed, _⟩ := Shape.fits_con.mp fitted
        cases fitting : (Shape.con c args).fits t
        · rfl
        · obtain ⟨ts', viewed', _⟩ := Shape.fits_con.mp fitting
          rw [viewed] at viewed'
          simp only [Option.some.injEq, Prod.mk.injEq] at viewed'
          exact absurd viewed'.1 apart
      · obtain ⟨ts, viewed, fittedArgs⟩ := Shape.fits_con.mp fitted
        cases fitting : (Shape.con c args).fits t
        · rfl
        · obtain ⟨ts', viewed', fittingArgs⟩ := Shape.fits_con.mp fitting
          rw [viewed] at viewed'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at viewed'
          subst viewed'
          rw [complementArgs_apart _ args member fittedArgs] at fittingArgs
          cases fittingArgs

/-- No terms fit both shapes and a member of their complement. -/
theorem complementArgs_apart : ∀ (ss : List sig.Sorts) (ps : List (Shape V.Con)) {qs : List (Shape V.Con)}
    {ts : List V.Term}, qs ∈ complementArgs sig ss ps → Shape.fitsArgs qs ts = true → Shape.fitsArgs ps ts = false
  | [], _, _, _, member, _ => by simp [complementArgs] at member
  | _ :: _, [], _, _, member, _ => by simp [complementArgs] at member
  | s :: ss, p :: ps, qs, ts, member, fitted => by
      simp only [complementArgs, List.mem_append, List.mem_map] at member
      cases ts with
      | nil => rcases member with ⟨q, _, rfl⟩ | ⟨qs', _, rfl⟩ <;> simp [Shape.fitsArgs] at fitted
      | cons t ts =>
          rcases member with ⟨q, member, rfl⟩ | ⟨qs', member, rfl⟩
          · simp only [Shape.fitsArgs_cons, Bool.and_eq_true] at fitted
            simp [Shape.fitsArgs_cons, complement_apart s p member fitted.1]
          · simp only [Shape.fitsArgs_cons, Bool.and_eq_true] at fitted
            simp [Shape.fitsArgs_cons, complementArgs_apart ss ps member fitted.2]
end

mutual
/-- **The complement covers**: a conforming term the shape does not fit fits a member of its complement. -/
theorem complement_cover : ∀ {s : sig.Sorts} (p : Shape V.Con) {t : V.Term}, WellSorted sig s p → Conforms sig s t →
    p.fits t = false → ∃ q ∈ complement sig s p, q.fits t = true
  | _, .hole, _, _, _, unfit => by simp [Shape.fits] at unfit
  | s, .con c args, t, sorted, conforms, unfit => by
      cases sorted with
      | con sortOf sortedArgs =>
          cases conforms with
          | unshaped empty _ =>
              rw [empty] at sortOf
              cases sortOf
          | mk viewed sortOf' conformsArgs =>
              rename_i c' ts
              by_cases same : c' = c
              · subst same
                have unfitArgs : Shape.fitsArgs args ts = false := by
                  cases fitting : Shape.fitsArgs args ts
                  · rfl
                  · have := Shape.fits_con.mpr ⟨ts, viewed, fitting⟩
                    rw [unfit] at this
                    cases this
                obtain ⟨qs, member, fitted⟩ := complementArgs_cover args sortedArgs conformsArgs unfitArgs
                refine ⟨.con c' qs, ?_, Shape.fits_con.mpr ⟨ts, viewed, fitted⟩⟩
                simp only [complement, List.mem_append, List.mem_map]
                exact Or.inr ⟨qs, member, rfl⟩
              · refine ⟨.con c' (Shape.holes (sig.arguments c').length), ?_, ?_⟩
                · simp only [complement, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
                  exact Or.inl ⟨c', ⟨sortOf', same⟩, rfl⟩
                · refine Shape.fits_con.mpr ⟨ts, viewed, ?_⟩
                  rw [Shape.fitsArgs_holes, conformsArgs.length]
                  simp

/-- The complement of shapes covers conforming terms the shapes do not fit. -/
theorem complementArgs_cover : ∀ {ss : List sig.Sorts} (ps : List (Shape V.Con)) {ts : List V.Term},
    WellSortedArgs sig ss ps → ConformsArgs sig ss ts → Shape.fitsArgs ps ts = false →
      ∃ qs ∈ complementArgs sig ss ps, Shape.fitsArgs qs ts = true
  | _, [], _, sorted, conforms, unfit => by
      cases sorted
      cases conforms
      simp [Shape.fitsArgs] at unfit
  | _, p :: ps, _, sorted, conforms, unfit => by
      cases sorted with
      | cons sortedHead sortedTail =>
          cases conforms with
          | cons conformsHead conformsTail =>
              rename_i s ss t ts
              cases fitting : p.fits t
              · obtain ⟨q, member, fitted⟩ := complement_cover p sortedHead conformsHead fitting
                refine ⟨q :: Shape.holes ps.length, ?_, ?_⟩
                · simp only [complementArgs, List.mem_append, List.mem_map]
                  exact Or.inl ⟨q, member, rfl⟩
                · rw [Shape.fitsArgs_cons, fitted, Shape.fitsArgs_holes, ← conformsTail.length,
                    sortedTail.length]
                  simp
              · have unfitTail : Shape.fitsArgs ps ts = false := by
                  rw [Shape.fitsArgs_cons, fitting] at unfit
                  simpa using unfit
                obtain ⟨qs, member, fitted⟩ := complementArgs_cover ps sortedTail conformsTail unfitTail
                refine ⟨p :: qs, ?_, by rw [Shape.fitsArgs_cons, fitting, fitted]; rfl⟩
                simp only [complementArgs, List.mem_append, List.mem_map]
                exact Or.inr ⟨qs, member, rfl⟩
end

/-- Two shapes no term fits both. -/
def Apart (p q : Shape V.Con) : Prop := ∀ t, ¬ (p.fits t = true ∧ q.fits t = true)

/-- Two lists of shapes no terms fit both. -/
def ApartArgs (ps qs : List (Shape V.Con)) : Prop :=
  ∀ ts, ¬ (Shape.fitsArgs ps ts = true ∧ Shape.fitsArgs qs ts = true)

theorem apart_con {c : V.Con} {ps qs : List (Shape V.Con)} (apart : ApartArgs ps qs) :
    Apart (.con c ps) (.con c qs) := by
  rintro t ⟨first, second⟩
  obtain ⟨ts, viewed, fitted⟩ := Shape.fits_con.mp first
  obtain ⟨ts', viewed', fitted'⟩ := Shape.fits_con.mp second
  rw [viewed] at viewed'
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at viewed'
  subst viewed'
  exact apart ts ⟨fitted, fitted'⟩

theorem apart_heads {c c' : V.Con} {ps qs : List (Shape V.Con)} (different : c ≠ c') :
    Apart (.con c ps) (.con c' qs) := by
  rintro t ⟨first, second⟩
  obtain ⟨ts, viewed, _⟩ := Shape.fits_con.mp first
  obtain ⟨ts', viewed', _⟩ := Shape.fits_con.mp second
  rw [viewed] at viewed'
  simp only [Option.some.injEq, Prod.mk.injEq] at viewed'
  exact different viewed'.1

mutual
/-- **The complement is disjoint**: no term fits two members of it. -/
theorem complement_pairwise : ∀ (s : sig.Sorts) (p : Shape V.Con), (complement sig s p).Pairwise Apart
  | _, .hole => by simp [complement]
  | s, .con c args => by
      simp only [complement]
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · refine List.pairwise_map.mpr ((List.Pairwise.filter _ (sig.nodup s)).imp_of_mem ?_)
        intro c₁ c₂ _ _ different
        exact apart_heads different
      · refine List.pairwise_map.mpr ((complementArgs_pairwise (sig.arguments c) args).imp ?_)
        exact apart_con
      · intro q₁ member₁ q₂ member₂
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at member₁ member₂
        obtain ⟨c₁, ⟨_, different⟩, rfl⟩ := member₁
        obtain ⟨qs, _, rfl⟩ := member₂
        exact apart_heads different

/-- The complement of shapes is disjoint. -/
theorem complementArgs_pairwise : ∀ (ss : List sig.Sorts) (ps : List (Shape V.Con)),
    (complementArgs sig ss ps).Pairwise ApartArgs
  | [], _ => by simp [complementArgs]
  | _ :: _, [] => by simp [complementArgs]
  | s :: ss, p :: ps => by
      simp only [complementArgs]
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · refine List.pairwise_map.mpr ((complement_pairwise s p).imp ?_)
        intro q₁ q₂ apart ts ⟨first, second⟩
        cases ts with
        | nil => simp [Shape.fitsArgs] at first
        | cons t ts =>
            rw [Shape.fitsArgs_cons, Bool.and_eq_true] at first second
            exact apart t ⟨first.1, second.1⟩
      · refine List.pairwise_map.mpr ((complementArgs_pairwise ss ps).imp ?_)
        intro qs₁ qs₂ apart ts ⟨first, second⟩
        cases ts with
        | nil => simp [Shape.fitsArgs] at first
        | cons t ts =>
            rw [Shape.fitsArgs_cons, Bool.and_eq_true] at first second
            exact apart ts ⟨first.2, second.2⟩
      · intro qs₁ member₁ qs₂ member₂ ts ⟨first, second⟩
        simp only [List.mem_map] at member₁ member₂
        obtain ⟨q, member, rfl⟩ := member₁
        obtain ⟨qs, _, rfl⟩ := member₂
        cases ts with
        | nil => simp [Shape.fitsArgs] at first
        | cons t ts =>
            rw [Shape.fitsArgs_cons, Bool.and_eq_true] at first second
            rw [complement_apart s p member first.1] at second
            cases second.1
end

mutual
/-- **The complement is proportional**: at most the largest constructor list per constructor node of the shape. -/
theorem complement_length_le {bound : Nat} (bounded : ∀ s, (sig.constructors s).length ≤ bound) :
    ∀ (s : sig.Sorts) (p : Shape V.Con), (complement sig s p).length ≤ p.nodes * bound
  | _, .hole => by simp [complement, Shape.nodes]
  | s, .con c args => by
      simp only [complement, List.length_append, List.length_map, Shape.nodes]
      have others := (List.length_filter_le (fun c' => decide (c' ≠ c)) (sig.constructors s)).trans (bounded s)
      have rest := complementArgs_length_le bounded (sig.arguments c) args
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- The complement of shapes is proportional. -/
theorem complementArgs_length_le {bound : Nat} (bounded : ∀ s, (sig.constructors s).length ≤ bound) :
    ∀ (ss : List sig.Sorts) (ps : List (Shape V.Con)), (complementArgs sig ss ps).length ≤ Shape.nodesArgs ps * bound
  | [], _ => by simp [complementArgs]
  | _ :: _, [] => by simp [complementArgs]
  | s :: ss, p :: ps => by
      simp only [complementArgs, List.length_append, List.length_map, Shape.nodesArgs]
      have head := complement_length_le bounded s p
      have tail := complementArgs_length_le bounded ss ps
      rw [Nat.add_mul]
      omega
end

/-! ## The complement among the terms of one head

A dispatch group answers one question constructor, its head: every input is that constructor applied to conforming
arguments, and every arm's shape is a hole or that constructor over well-sorted argument shapes. Among such inputs the
complement of a shape needs no other constructor at the top. -/

variable (sig) in
/-- **The complement of a shape among the terms with its head**: the same constructor, with its arguments outside the
shape at the first position that differs. -/
def headComplement : Shape V.Con → List (Shape V.Con)
  | .hole => []
  | .con c args => (complementArgs sig (sig.arguments c) args).map (.con c)

theorem headComplement_sublist (s : sig.Sorts) :
    ∀ p : Shape V.Con, (headComplement sig p).Sublist (complement sig s p)
  | .hole => by simp [headComplement, complement]
  | .con c args => by
      simp only [headComplement, complement]
      exact List.sublist_append_right _ _

theorem headComplement_apart {p q : Shape V.Con} {t : V.Term} (member : q ∈ headComplement sig p)
    (fitted : q.fits t = true) : p.fits t = false := by
  cases p with
  | hole => simp [headComplement] at member
  | con c args =>
      simp only [headComplement, List.mem_map] at member
      obtain ⟨qs, member, rfl⟩ := member
      obtain ⟨ts, viewed, fittedArgs⟩ := Shape.fits_con.mp fitted
      cases fitting : (Shape.con c args).fits t
      · rfl
      · obtain ⟨ts', viewed', fittingArgs⟩ := Shape.fits_con.mp fitting
        rw [viewed] at viewed'
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at viewed'
        subst viewed'
        rw [complementArgs_apart _ args member fittedArgs] at fittingArgs
        cases fittingArgs

theorem headComplement_pairwise (p : Shape V.Con) : (headComplement sig p).Pairwise Apart := by
  cases p with
  | hole => simp [headComplement]
  | con c args => exact List.pairwise_map.mpr ((complementArgs_pairwise (sig.arguments c) args).imp apart_con)

theorem headComplement_length_le {bound : Nat} (bounded : ∀ s, (sig.constructors s).length ≤ bound)
    (p : Shape V.Con) : (headComplement sig p).length ≤ p.nodes * bound := by
  cases p with
  | hole => simp [headComplement]
  | con c args =>
      simp only [headComplement, List.length_map, Shape.nodes]
      have := complementArgs_length_le bounded (sig.arguments c) args
      rw [Nat.add_mul]
      omega

variable (sig) in
/-- A shape headed by a constructor: a hole, or the constructor over well-sorted argument shapes. -/
def Headed (c : V.Con) (p : Shape V.Con) : Prop :=
  p = .hole ∨ ∃ args, p = .con c args ∧ WellSortedArgs sig (sig.arguments c) args

/-- **The complement among the terms of one head covers them**: an input with the head and conforming arguments that a
headed shape does not fit fits a member of its head complement. -/
theorem headComplement_cover {c : V.Con} {p : Shape V.Con} (headed : Headed sig c p) {t : V.Term} {ts : List V.Term}
    (viewed : V.view t = some (c, ts)) (conforming : ConformsArgs sig (sig.arguments c) ts)
    (unfit : p.fits t = false) : ∃ q ∈ headComplement sig p, q.fits t = true := by
  rcases headed with rfl | ⟨args, rfl, sortedArgs⟩
  · simp [Shape.fits] at unfit
  · have unfitArgs : Shape.fitsArgs args ts = false := by
      cases fitting : Shape.fitsArgs args ts
      · rfl
      · have := Shape.fits_con.mpr ⟨ts, viewed, fitting⟩
        rw [unfit] at this
        cases this
    obtain ⟨qs, member, fitted⟩ := complementArgs_cover args sortedArgs conforming unfitArgs
    exact ⟨.con c qs, List.mem_map.mpr ⟨qs, member, rfl⟩, Shape.fits_con.mpr ⟨ts, viewed, fitted⟩⟩

/-! ## Deciding apartness, exhaustiveness and reachability -/

namespace Shape

mutual
/-- The meet of two shapes: the shape of the terms both fit, or none when they clash. -/
def meet : Shape V.Con → Shape V.Con → Option (Shape V.Con)
  | .hole, q => some q
  | .con c ps, .hole => some (.con c ps)
  | .con c ps, .con c' qs => if c = c' then (meetArgs ps qs).map (.con c) else none

/-- The meet of shapes position by position. -/
def meetArgs : List (Shape V.Con) → List (Shape V.Con) → Option (List (Shape V.Con))
  | [], [] => some []
  | p :: ps, q :: qs =>
      match meet p q, meetArgs ps qs with
      | some m, some ms => some (m :: ms)
      | _, _ => none
  | _, _ => none
end

mutual
/-- A term with the shape, every hole filled with `d`. -/
def fill (d : V.Term) : Shape V.Con → V.Term
  | .hole => d
  | .con c args => V.build c (fillArgs d args)

/-- Terms with the shapes, every hole filled with `d`. -/
def fillArgs (d : V.Term) : List (Shape V.Con) → List V.Term
  | [] => []
  | p :: ps => fill d p :: fillArgs d ps
end

mutual
theorem fits_fill (d : V.Term) : ∀ p : Shape V.Con, p.fits (p.fill d) = true
  | .hole => rfl
  | .con _ args => fits_con.mpr ⟨_, V.view_build _ _, fitsArgs_fillArgs d args⟩

theorem fitsArgs_fillArgs (d : V.Term) : ∀ ps : List (Shape V.Con), fitsArgs ps (fillArgs d ps) = true
  | [] => rfl
  | p :: ps => by simp [fillArgs, fitsArgs_cons, fits_fill d p, fitsArgs_fillArgs d ps]
end

mutual
theorem fits_meet : ∀ (p q : Shape V.Con) {m : Shape V.Con}, meet p q = some m →
    ∀ t, m.fits t = (p.fits t && q.fits t)
  | .hole, q, m, met, t => by
      simp only [meet, Option.some.injEq] at met
      subst met
      simp [fits]
  | .con c ps, .hole, m, met, t => by
      simp only [meet, Option.some.injEq] at met
      subst met
      simp [fits]
  | .con c ps, .con c' qs, m, met, t => by
      simp only [meet] at met
      split at met
      · rename_i same
        subst same
        cases metArgs : meetArgs ps qs with
        | none => simp [metArgs] at met
        | some ms =>
            simp only [metArgs, Option.map_some, Option.some.injEq] at met
            subst met
            cases viewed : V.view t with
            | none => simp [fits, viewed]
            | some pair =>
                obtain ⟨c'', ts⟩ := pair
                simp only [fits, viewed]
                rw [fitsArgs_meetArgs ps qs metArgs ts]
                cases decide (c = c'') <;> simp
      · cases met

theorem fitsArgs_meetArgs : ∀ (ps qs : List (Shape V.Con)) {ms : List (Shape V.Con)}, meetArgs ps qs = some ms →
    ∀ ts, fitsArgs ms ts = (fitsArgs ps ts && fitsArgs qs ts)
  | [], [], ms, met, ts => by
      simp only [meetArgs, Option.some.injEq] at met
      subst met
      cases ts <;> rfl
  | p :: ps, q :: qs, ms, met, ts => by
      simp only [meetArgs] at met
      cases metHead : meet p q with
      | none => simp [metHead] at met
      | some m =>
          cases metTail : meetArgs ps qs with
          | none => simp [metHead, metTail] at met
          | some rest =>
              simp only [metHead, metTail, Option.some.injEq] at met
              subst met
              cases ts with
              | nil => rfl
              | cons t ts =>
                  simp only [fitsArgs_cons, fits_meet p q metHead t, fitsArgs_meetArgs ps qs metTail ts]
                  cases p.fits t <;> cases q.fits t <;> cases fitsArgs ps ts <;> cases fitsArgs qs ts <;> rfl
  | [], _ :: _, _, met, _ => by simp [meetArgs] at met
  | _ :: _, [], _, met, _ => by simp [meetArgs] at met

theorem apart_of_meet : ∀ (p q : Shape V.Con), meet p q = none → Apart p q
  | .hole, _, met, _, _ => by simp [meet] at met
  | .con _ _, .hole, met, _, _ => by simp [meet] at met
  | .con c ps, .con c' qs, met, t, ⟨first, second⟩ => by
      simp only [meet] at met
      split at met
      · rename_i same
        subst same
        cases metArgs : meetArgs ps qs with
        | some _ => simp [metArgs] at met
        | none =>
            obtain ⟨ts, viewed, fittedArgs⟩ := fits_con.mp first
            obtain ⟨ts', viewed', fittedArgs'⟩ := fits_con.mp second
            rw [viewed] at viewed'
            simp only [Option.some.injEq, Prod.mk.injEq, true_and] at viewed'
            subst viewed'
            exact apartArgs_of_meetArgs ps qs metArgs ts ⟨fittedArgs, fittedArgs'⟩
      · rename_i different
        exact apart_heads different t ⟨first, second⟩

theorem apartArgs_of_meetArgs : ∀ (ps qs : List (Shape V.Con)), meetArgs ps qs = none → ApartArgs ps qs
  | [], [], met, _, _ => by simp [meetArgs] at met
  | p :: ps, q :: qs, met, ts, ⟨first, second⟩ => by
      cases ts with
      | nil => simp [fitsArgs] at first
      | cons t ts =>
          rw [fitsArgs_cons, Bool.and_eq_true] at first second
          simp only [meetArgs] at met
          cases metHead : meet p q with
          | none => exact apart_of_meet p q metHead t ⟨first.1, second.1⟩
          | some m =>
              cases metTail : meetArgs ps qs with
              | none => exact apartArgs_of_meetArgs ps qs metTail ts ⟨first.2, second.2⟩
              | some rest => simp [metHead, metTail] at met
  | [], _ :: _, _, ts, ⟨first, second⟩ => by
      cases ts <;> simp [fitsArgs] at first second
  | _ :: _, [], _, ts, ⟨first, second⟩ => by
      cases ts <;> simp [fitsArgs] at first second
end

/-- **Apartness is decided by the meet**, given any term to fill holes with. -/
theorem apart_iff_meet [Inhabited V.Term] {p q : Shape V.Con} : Apart p q ↔ meet p q = none := by
  constructor
  · intro apart
    cases met : meet p q with
    | none => rfl
    | some m =>
        have := fits_fill (default : V.Term) m
        rw [fits_meet p q met, Bool.and_eq_true] at this
        exact absurd this (apart _)
  · exact apart_of_meet p q

instance [Inhabited V.Term] (p q : Shape V.Con) : Decidable (Apart p q) :=
  decidable_of_iff _ apart_iff_meet.symm

end Shape

omit [DecidableEq V.Con] in
theorem wellSortedArgs_holes : ∀ ss : List sig.Sorts, WellSortedArgs sig ss (Shape.holes ss.length)
  | [] => .nil
  | _ :: ss => .cons .hole (wellSortedArgs_holes ss)

mutual
theorem complement_wellSorted : ∀ {s : sig.Sorts} (p : Shape V.Con), WellSorted sig s p →
    ∀ q ∈ complement sig s p, WellSorted sig s q
  | _, .hole, _, _, member => by simp [complement] at member
  | s, .con c args, sorted, q, member => by
      cases sorted with
      | con sortOf sortedArgs =>
          simp only [complement, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at member
          rcases member with ⟨c', ⟨constructor, _⟩, rfl⟩ | ⟨qs, member, rfl⟩
          · exact .con constructor (wellSortedArgs_holes _)
          · exact .con sortOf (complementArgs_wellSorted args sortedArgs qs member)

theorem complementArgs_wellSorted : ∀ {ss : List sig.Sorts} (ps : List (Shape V.Con)), WellSortedArgs sig ss ps →
    ∀ qs ∈ complementArgs sig ss ps, WellSortedArgs sig ss qs
  | _, [], sorted, _, member => by
      cases sorted
      simp [complementArgs] at member
  | _, p :: ps, sorted, qs, member => by
      cases sorted with
      | cons sortedHead sortedTail =>
          simp only [complementArgs, List.mem_append, List.mem_map] at member
          rcases member with ⟨q, member, rfl⟩ | ⟨qs', member, rfl⟩
          · refine .cons (complement_wellSorted p sortedHead q member) ?_
            rw [← sortedTail.length]
            exact wellSortedArgs_holes _
          · exact .cons sortedHead (complementArgs_wellSorted ps sortedTail qs' member)
end

mutual
theorem meet_wellSorted : ∀ {s : sig.Sorts} (p q : Shape V.Con) {m : Shape V.Con}, WellSorted sig s p →
    WellSorted sig s q → Shape.meet p q = some m → WellSorted sig s m
  | _, .hole, _, _, _, sorted, met => by
      simp only [Shape.meet, Option.some.injEq] at met
      exact met ▸ sorted
  | _, .con _ _, .hole, _, sorted, _, met => by
      simp only [Shape.meet, Option.some.injEq] at met
      exact met ▸ sorted
  | _, .con c ps, .con c' qs, m, sorted, sorted', met => by
      simp only [Shape.meet] at met
      split at met
      · rename_i same
        subst same
        cases sorted with
        | con sortOf sortedArgs =>
            cases sorted' with
            | con _ sortedArgs' =>
                cases metArgs : Shape.meetArgs ps qs with
                | none => simp [metArgs] at met
                | some ms =>
                    simp only [metArgs, Option.map_some, Option.some.injEq] at met
                    subst met
                    exact .con sortOf (meetArgs_wellSorted ps qs sortedArgs sortedArgs' metArgs)
      · cases met

theorem meetArgs_wellSorted : ∀ {ss : List sig.Sorts} (ps qs : List (Shape V.Con)) {ms : List (Shape V.Con)},
    WellSortedArgs sig ss ps → WellSortedArgs sig ss qs → Shape.meetArgs ps qs = some ms → WellSortedArgs sig ss ms
  | _, [], [], _, sorted, _, met => by
      simp only [Shape.meetArgs, Option.some.injEq] at met
      exact met ▸ sorted
  | _, p :: ps, q :: qs, ms, sorted, sorted', met => by
      cases sorted with
      | cons sortedHead sortedTail =>
          cases sorted' with
          | cons sortedHead' sortedTail' =>
              simp only [Shape.meetArgs] at met
              cases metHead : Shape.meet p q with
              | none => simp [metHead] at met
              | some m =>
                  cases metTail : Shape.meetArgs ps qs with
                  | none => simp [metHead, metTail] at met
                  | some rest =>
                      simp only [metHead, metTail, Option.some.injEq] at met
                      subst met
                      exact .cons (meet_wellSorted p q sortedHead sortedHead' metHead)
                        (meetArgs_wellSorted ps qs sortedTail sortedTail' metTail)
  | _, [], _ :: _, _, _, _, met => by simp [Shape.meetArgs] at met
  | _, _ :: _, [], _, _, _, met => by simp [Shape.meetArgs] at met
end

mutual
/-- With every sort inhabited, a well-sorted shape has a conforming instance. -/
theorem instance_of_wellSorted (inhabited : sig.Inhabited) : ∀ {s : sig.Sorts} (p : Shape V.Con),
    WellSorted sig s p → ∃ t, Conforms sig s t ∧ p.fits t = true
  | s, .hole, _ => by
      obtain ⟨t, conforms⟩ := inhabited s
      exact ⟨t, conforms, rfl⟩
  | _, .con c args, sorted => by
      cases sorted with
      | con sortOf sortedArgs =>
          obtain ⟨ts, conformsArgs, fitted⟩ := instanceArgs_of_wellSorted inhabited args sortedArgs
          exact ⟨V.build c ts, .mk (V.view_build _ _) sortOf conformsArgs,
            Shape.fits_con.mpr ⟨ts, V.view_build _ _, fitted⟩⟩

theorem instanceArgs_of_wellSorted (inhabited : sig.Inhabited) : ∀ {ss : List sig.Sorts} (ps : List (Shape V.Con)),
    WellSortedArgs sig ss ps → ∃ ts, ConformsArgs sig ss ts ∧ Shape.fitsArgs ps ts = true
  | _, [], sorted => by
      cases sorted
      exact ⟨[], .nil, rfl⟩
  | _, p :: ps, sorted => by
      cases sorted with
      | cons sortedHead sortedTail =>
          obtain ⟨t, conforms, fitted⟩ := instance_of_wellSorted inhabited p sortedHead
          obtain ⟨ts, conformsArgs, fittedArgs⟩ := instanceArgs_of_wellSorted inhabited ps sortedTail
          exact ⟨t :: ts, .cons conforms conformsArgs, by rw [Shape.fitsArgs_cons, fitted, fittedArgs]; rfl⟩
end

variable (sig)

/-- The shapes of the terms a residual covers that a shape does not fit. -/
def subtract (s : sig.Sorts) (residual : List (Shape V.Con)) (p : Shape V.Con) : List (Shape V.Con) :=
  residual.flatMap fun r => (complement sig s p).filterMap (Shape.meet r)

/-- **The residual of a list of shapes**: shapes covering exactly the conforming terms none of them fits. -/
def residual (s : sig.Sorts) (shapes : List (Shape V.Con)) : List (Shape V.Con) :=
  shapes.foldl (subtract sig s) [.hole]

/-- A list of shapes some member of which fits every conforming term of the sort. -/
def Exhaustive (s : sig.Sorts) (shapes : List (Shape V.Con)) : Prop :=
  ∀ t, Conforms sig s t → ∃ p ∈ shapes, p.fits t = true

/-- A shape that fits some conforming term none of the earlier shapes fits. -/
def Reachable (s : sig.Sorts) (before : List (Shape V.Con)) (p : Shape V.Con) : Prop :=
  ∃ t, Conforms sig s t ∧ (∀ q ∈ before, q.fits t = false) ∧ p.fits t = true

variable {sig}

theorem subtract_fits {s : sig.Sorts} {p : Shape V.Con} (sorted : WellSorted sig s p) {t : V.Term}
    (conforms : Conforms sig s t) (R : List (Shape V.Con)) :
    (∃ r ∈ subtract sig s R p, r.fits t = true) ↔ (∃ r ∈ R, r.fits t = true) ∧ p.fits t = false := by
  simp only [subtract, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨m, ⟨r, member, q, complementary, met⟩, fitted⟩
    rw [Shape.fits_meet r q met, Bool.and_eq_true] at fitted
    exact ⟨⟨r, member, fitted.1⟩, complement_apart s p complementary fitted.2⟩
  · rintro ⟨⟨r, member, fitted⟩, unfit⟩
    obtain ⟨q, complementary, fittedQ⟩ := complement_cover p sorted conforms unfit
    cases met : Shape.meet r q with
    | none => exact absurd ⟨fitted, fittedQ⟩ (Shape.apart_of_meet r q met t)
    | some m =>
        refine ⟨m, ⟨r, member, q, complementary, met⟩, ?_⟩
        rw [Shape.fits_meet r q met, fitted, fittedQ]
        rfl

theorem foldl_subtract_fits {s : sig.Sorts} {t : V.Term} (conforms : Conforms sig s t) :
    ∀ (shapes : List (Shape V.Con)), (∀ p ∈ shapes, WellSorted sig s p) → ∀ R : List (Shape V.Con),
      (∃ r ∈ shapes.foldl (subtract sig s) R, r.fits t = true) ↔
        (∃ r ∈ R, r.fits t = true) ∧ ∀ p ∈ shapes, p.fits t = false
  | [], _, R => by simp
  | p :: ps, sorted, R => by
      rw [List.foldl_cons, foldl_subtract_fits conforms ps (fun q member => sorted q (List.mem_cons_of_mem _ member)),
        subtract_fits (sorted p (List.mem_cons_self ..)) conforms]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

/-- **The residual covers exactly** the conforming terms none of the shapes fits. -/
theorem residual_fits {s : sig.Sorts} {shapes : List (Shape V.Con)} (sorted : ∀ p ∈ shapes, WellSorted sig s p)
    {t : V.Term} (conforms : Conforms sig s t) :
    (∃ r ∈ residual sig s shapes, r.fits t = true) ↔ ∀ p ∈ shapes, p.fits t = false := by
  rw [residual, foldl_subtract_fits conforms shapes sorted]
  simp [Shape.fits]

theorem residual_wellSorted {s : sig.Sorts} :
    ∀ (shapes : List (Shape V.Con)), (∀ p ∈ shapes, WellSorted sig s p) → ∀ R : List (Shape V.Con),
      (∀ r ∈ R, WellSorted sig s r) → ∀ r ∈ shapes.foldl (subtract sig s) R, WellSorted sig s r
  | [], _, _, sortedR => sortedR
  | p :: ps, sorted, R, sortedR => by
      rw [List.foldl_cons]
      refine residual_wellSorted ps (fun q member => sorted q (List.mem_cons_of_mem _ member)) _ ?_
      intro m member
      simp only [subtract, List.mem_flatMap, List.mem_filterMap] at member
      obtain ⟨r, memberR, q, complementary, met⟩ := member
      exact meet_wellSorted r q (sortedR r memberR)
        (complement_wellSorted p (sorted p (List.mem_cons_self ..)) q complementary) met

/-- **Exhaustiveness is decided by the residual**: with every sort inhabited, a list of well-sorted shapes is exhaustive
exactly when its residual is empty; otherwise each residual shape describes uncovered terms. -/
theorem exhaustive_iff {s : sig.Sorts} {shapes : List (Shape V.Con)} (sorted : ∀ p ∈ shapes, WellSorted sig s p)
    (inhabited : sig.Inhabited) : Exhaustive sig s shapes ↔ residual sig s shapes = [] := by
  constructor
  · intro exhaustive
    cases remaining : residual sig s shapes with
    | nil => rfl
    | cons r rest =>
        have sortedR : WellSorted sig s r :=
          residual_wellSorted shapes sorted [.hole] (by simp [WellSorted.hole]) r (by
            rw [← residual, remaining]
            exact List.mem_cons_self ..)
        obtain ⟨t, conforms, fitted⟩ := instance_of_wellSorted inhabited r sortedR
        have uncovered := (residual_fits sorted conforms).mp ⟨r, by rw [remaining]; exact List.mem_cons_self .., fitted⟩
        obtain ⟨p, member, fits⟩ := exhaustive t conforms
        rw [uncovered p member] at fits
        cases fits
  · intro empty t conforms
    by_contra uncovered
    simp only [not_exists, not_and, Bool.not_eq_true] at uncovered
    obtain ⟨r, member, _⟩ := (residual_fits sorted conforms).mpr uncovered
    rw [empty] at member
    cases member

/-- **Reachability is decided by the residual**: a shape fits some conforming term the earlier shapes do not fit exactly
when it meets a shape of their residual. -/
theorem reachable_iff {s : sig.Sorts} {before : List (Shape V.Con)} (sorted : ∀ q ∈ before, WellSorted sig s q)
    {p : Shape V.Con} (sortedP : WellSorted sig s p) (inhabited : sig.Inhabited) :
    Reachable sig s before p ↔ (residual sig s before).any (fun r => (Shape.meet r p).isSome) = true := by
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨t, conforms, unfit, fitted⟩
    obtain ⟨r, member, fittedR⟩ := (residual_fits sorted conforms).mpr unfit
    refine ⟨r, member, ?_⟩
    cases met : Shape.meet r p with
    | none => exact absurd ⟨fittedR, fitted⟩ (Shape.apart_of_meet r p met t)
    | some _ => rfl
  · rintro ⟨r, member, met⟩
    obtain ⟨m, met⟩ := Option.isSome_iff_exists.mp met
    have sortedR := residual_wellSorted before sorted [.hole] (by simp [WellSorted.hole]) r member
    obtain ⟨t, conforms, fitted⟩ := instance_of_wellSorted inhabited m (meet_wellSorted r p sortedR sortedP met)
    rw [Shape.fits_meet r p met, Bool.and_eq_true] at fitted
    exact ⟨t, conforms, (residual_fits sorted conforms).mp ⟨r, member, fitted.1⟩, fitted.2⟩

end Mettapedia.GSLT.Control
