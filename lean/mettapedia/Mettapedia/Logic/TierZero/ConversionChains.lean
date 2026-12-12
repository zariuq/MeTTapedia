module

public import Mettapedia.Logic.TierZero.ComputedConversion

/-!
# A chain of firings is a conversion proof

`ComputedConversion` proves `a ≡ b` from a common reduct of the two terms. A common reduct can be far away from both. A
comparison of two terms finds instead a chain between them, whose firings are used in either direction, and whose length
is the comparison's own work. `Chain.proof` turns a chain of at most `n` firings into a tier-0 proof of at most
`3 * n + 1` nodes: a reflexivity, then for each firing the firing, a symmetry when it is used backwards, and a
transitivity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.ComputedConversion

open _root_.Relation

universe u

namespace DeclaredComputation

variable {C : DeclaredComputation.{u}}

variable (C) in
/-- **A chain between two terms, with at most `n` firings**, each used in either direction. -/
inductive Chain : ℕ → C.T → C.T → Prop
  /-- A term and itself. -/
  | refl (n : ℕ) (a : C.T) : Chain n a a
  /-- A firing, then more. -/
  | forward {n : ℕ} {a b c : C.T} {rule : C.Rule} {pos : C.Pos} : C.fire rule pos a = some b → Chain n b c →
      Chain (n + 1) a c
  /-- A firing used backwards, then more. -/
  | backward {n : ℕ} {a b c : C.T} {rule : C.Rule} {pos : C.Pos} : C.fire rule pos b = some a → Chain n b c →
      Chain (n + 1) a c

namespace Chain

variable {m n : ℕ} {a b c : C.T}

/-- More firings may be allowed for. -/
theorem mono (chain : C.Chain m a b) (le : m ≤ n) : C.Chain n a b := by
  induction chain generalizing n with
  | refl => exact .refl _ _
  | forward fired _ ih =>
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact .forward fired (ih (by omega))
  | backward fired _ ih =>
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact .backward fired (ih (by omega))

/-- Chains compose. -/
theorem trans (first : C.Chain m a b) (second : C.Chain n b c) : C.Chain (m + n) a c := by
  induction first with
  | refl => exact second.mono (Nat.le_add_left _ _)
  | @forward m _ _ _ _ _ fired _ ih => exact (Chain.forward fired (ih second)).mono (by omega)
  | @backward m _ _ _ _ _ fired _ ih => exact (Chain.backward fired (ih second)).mono (by omega)

/-- A chain is one in the other direction too. -/
theorem symm (chain : C.Chain n a b) : C.Chain n b a := by
  induction chain with
  | refl => exact .refl _ _
  | forward fired _ ih => exact ih.trans (.backward fired (.refl 0 _))
  | backward fired _ ih => exact ih.trans (.forward fired (.refl 0 _))

/-- One step is a chain of one firing. -/
theorem of_step (step : C.Step a b) : C.Chain 1 a b :=
  let ⟨_, _, fired⟩ := step
  .forward fired (.refl 0 b)

/-- A chain inside a context is a chain of the whole terms. -/
theorem inside (chain : C.Chain n a b) (context : C.T → C.T)
    (fires : ∀ {a b}, C.Step a b → C.Step (context a) (context b)) : C.Chain n (context a) (context b) := by
  induction chain with
  | refl => exact .refl _ _
  | forward fired _ ih =>
      obtain ⟨_, _, fired⟩ := fires ⟨_, _, fired⟩
      exact .forward fired ih
  | backward fired _ ih =>
      obtain ⟨_, _, fired⟩ := fires ⟨_, _, fired⟩
      exact .backward fired ih

/-- A chain relates its ends by the equivalence closure of the steps. -/
theorem eqvGen (chain : C.Chain n a b) : EqvGen C.Step a b := by
  induction chain with
  | refl => exact .refl _
  | forward fired _ ih => exact .trans _ _ _ (.rel _ _ ⟨_, _, fired⟩) ih
  | backward fired _ ih => exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, _, fired⟩)) ih

end Chain

end DeclaredComputation

variable {C : DeclaredComputation.{u}}

/-- An untrusted proposal names the rule, the position and the next term
in the chain. For a backwards edge the firing starts at that next term. -/
inductive DirectedFiring (C : DeclaredComputation.{u}) where
  | forward (rule : C.Rule) (pos : C.Pos) (target : C.T)
  | backward (rule : C.Rule) (pos : C.Pos) (target : C.T)

/-- The particular rules, positions and intermediate terms recorded by a
producer. The endpoints of each firing are checked in its own orientation. -/
inductive DirectedFiring.Linked (C : DeclaredComputation.{u}) : C.T → List (DirectedFiring C) → C.T → Prop
  | nil (x : C.T) : Linked C x [] x
  | forward {x y z rule pos edges} : C.fire rule pos x = some y → Linked C y edges z →
      Linked C x (.forward rule pos y :: edges) z
  | backward {x y z rule pos edges} : C.fire rule pos y = some x → Linked C y edges z →
      Linked C x (.backward rule pos y :: edges) z

abbrev ConversionArticle (C : DeclaredComputation.{u}) := List (Node (conversion C)) × Kid

def writeFrom (a x : C.T) (index : Nat) (root : Kid) : List (DirectedFiring C) → ConversionArticle C
  | [] => ([],root)
  | .forward r p y :: rest =>
    let tail := writeFrom a y (index+2) (.node (index+1)) rest
    ((.firing,.firing x r p,[]) :: (.trans,.terms [a,x,y],[root,.node index]) :: tail.1,tail.2)
  | .backward r p y :: rest =>
    let tail := writeFrom a y (index+3) (.node (index+2)) rest
    ((.firing,.firing y r p,[]) :: (.symm,.terms [y,x],[.node index]) ::
      (.trans,.terms [a,x,y],[root,.node (index+1)]) :: tail.1,tail.2)

/-- Emit proof nodes in dependency order. A forward firing contributes
two nodes, a backwards firing three. -/
def writeChain (start : C.T) (edges : List (DirectedFiring C)) : ConversionArticle C :=
  let tail := writeFrom start start 1 (.node 0) edges
  ((.refl,.terms [start],[]) :: tail.1,tail.2)

/-- Replay the emitted nodes against the requested endpoints. -/
def checkedChain [DecidableEq C.T] (start finish : C.T) (edges : List (DirectedFiring C)) : Option (ConversionArticle C) :=
  let article := writeChain start edges
  if check [] article.1 article.2 (start,finish) then some article else none

theorem checkedChain_iff [DecidableEq C.T] {start finish : C.T} {edges article} :
    checkedChain start finish edges = some article ↔
      article = writeChain start edges ∧ check [] article.1 article.2 (start,finish) = true := by
  unfold checkedChain
  dsimp only
  split
  · rename_i valid
    constructor
    · intro same; cases same; exact ⟨rfl,valid⟩
    · rintro ⟨rfl,_⟩; rfl
  · rename_i invalid
    constructor
    · intro impossible; contradiction
    · rintro ⟨rfl,valid⟩; exact False.elim (invalid valid)

private theorem named_before {done : List (C.T × C.T)} {k : Kid} {j : C.T × C.T} (more : List (C.T × C.T))
    (named : lookup (P := conversion C) [] done k = some j) :
    lookup (P := conversion C) [] (done ++ more) k = some j := by
  cases k with
  | hyp i => exact named
  | node n =>
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp named
      simpa [lookup, List.getElem?_append_left inside] using named

private theorem named_last (done : List (C.T × C.T)) (j : C.T × C.T) :
    lookup (P := conversion C) [] (done ++ [j]) (.node done.length) = some j := by
  simp [lookup]

variable [DecidableEq C.T]

private theorem discharge_one {look : Kid → Option (C.T × C.T)} {k : Kid} {p : C.T × C.T} (named : look k = some p) :
    discharge (P := conversion C) look [p] [k] = true := by
  simp [discharge, named]

private theorem discharge_two {look : Kid → Option (C.T × C.T)} {k l : Kid} {p q : C.T × C.T}
    (first : look k = some p) (second : look l = some q) :
    discharge (P := conversion C) look [p, q] [k, l] = true := by
  simp [discharge, first, second]

private theorem run_node {done : List (C.T × C.T)} {r : ConversionRule.{u}} {args : ConversionArguments C.T C.Rule C.Pos}
    {kids : List Kid} {rest : List (Node (conversion C))} {ps : List (C.T × C.T)} {j : C.T × C.T}
    (fits : ruleInstance C r args = some (ps, j))
    (named : discharge (P := conversion C) (lookup [] done) ps kids = true) :
    run (P := conversion C) [] done ((r, args, kids) :: rest) = run [] (done ++ [j]) rest := by
  simp [run, fits, named]

/-- Along the given edges from `x` to `c`, a walk whose conclusions include `a ≡ x` extends by at most three nodes per edge to
conclusions that include `a ≡ c`. -/
private theorem extend_along_chain {edges : List (DirectedFiring C)} {x c : C.T} (chain : DirectedFiring.Linked C x edges c) :
    ∀ (a : C.T) (done : List (C.T × C.T)) (root : Kid), lookup (P := conversion C) [] done root = some (a, x) →
      ∃ (ext : List (Node (conversion C))) (more : List (C.T × C.T)) (root' : Kid),
        writeFrom a x done.length root edges = (ext,root') ∧
        ext.length ≤ 3 * edges.length ∧ run [] done ext = some (done ++ more) ∧
          lookup (P := conversion C) [] (done ++ more) root' = some (a, c) := by
  induction chain with
  | nil x =>
      intro a done root found
      exact ⟨[],[],root,rfl,by simp,by simp [run],by simpa using found⟩
  | @forward x y c rule pos edges fired _ ih =>
      intro a done root found
      obtain ⟨ext,more,root',record,length,walk,named⟩ :=
        ih a (done ++ [(x, y)] ++ [(a, y)]) (.node (done ++ [(x, y)]).length) (named_last _ _)
      refine ⟨(.firing, .firing x rule pos, []) :: (.trans, .terms [a, x, y], [root, .node done.length]) :: ext,
        (x, y) :: (a, y) :: more, root', ?_,by simp only [List.length_cons]; omega, ?_, by simpa using named⟩
      · simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at record
        simp [writeFrom,record]
      rw [run_node (ps := []) (j := (x, y)) (by simp [ruleInstance, fired]) rfl,
        run_node (ps := [(a, x), (x, y)]) (j := (a, y)) rfl
          (discharge_two (named_before [(x, y)] found) (named_last _ _)), walk]
      simp
  | @backward x y c rule pos edges fired _ ih =>
      intro a done root found
      obtain ⟨ext,more,root',record,length,walk,named⟩ :=
        ih a (done ++ [(y, x)] ++ [(x, y)] ++ [(a, y)]) (.node (done ++ [(y, x)] ++ [(x, y)]).length) (named_last _ _)
      refine ⟨(.firing, .firing y rule pos, []) :: (.symm, .terms [y, x], [.node done.length]) ::
          (.trans, .terms [a, x, y], [root, .node (done ++ [(y, x)]).length]) :: ext,
        (y, x) :: (x, y) :: (a, y) :: more, root', ?_,by simp only [List.length_cons]; omega, ?_, by simpa using named⟩
      · simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at record
        simp [writeFrom,record]
      rw [run_node (ps := []) (j := (y, x)) (by simp [ruleInstance, fired]) rfl,
        run_node (ps := [(y, x)]) (j := (x, y)) rfl (discharge_one (named_last _ _)),
        run_node (ps := [(a, x), (x, y)]) (j := (a, y)) rfl
          (discharge_two (named_before [(x, y)] (named_before [(y, x)] found)) (named_last _ _)), walk]
      simp

/-- The article written from these exact firings passes the independent Tier-0 checker. -/
theorem DirectedFiring.Linked.article {edges : List (DirectedFiring C)} {a b : C.T}
    (linked : DirectedFiring.Linked C a edges b) : ∃ article : ConversionArticle C,
      checkedChain a b edges = some article ∧ article.1.length ≤ 3 * edges.length + 1 := by
  obtain ⟨ext,more,root,record,length,walk,named⟩ :=
    extend_along_chain linked a ([] ++ [(a,a)]) (.node 0) (named_last _ _)
  let article : ConversionArticle C := ((.refl,.terms [a],[]) :: ext,root)
  have built : article = writeChain a edges := by
    change writeFrom a a 1 (.node 0) edges = (ext,root) at record
    simp [writeChain,record,article]
  have all : run (P := conversion C) [] [] article.1 = some ([] ++ [(a,a)] ++ more) := by
    change run (P := conversion C) [] [] ((.refl,.terms [a],[]) :: ext) = _
    rw [run_node (ps := []) (j := (a,a)) rfl rfl,walk]
  refine ⟨article,checkedChain_iff.mpr ⟨built,?_⟩,by simpa [article] using length⟩
  simp only [check,all,decide_eq_true_eq]
  exact named

/-- Every derivable chain has a transcript which the executable elaborator
turns into an independently checked article. -/
theorem DeclaredComputation.Chain.transcript {n : ℕ} {a b : C.T} (chain : C.Chain n a b) :
    ∃ (edges : List (DirectedFiring C)) (article : ConversionArticle C),
      edges.length ≤ n ∧ checkedChain a b edges = some article ∧ article.1.length ≤ 3 * edges.length + 1 := by
  have extract {m x y} (h : C.Chain m x y) :
      ∃ es : List (DirectedFiring C), es.length ≤ m ∧ DirectedFiring.Linked C x es y := by
    induction h with
    | refl => exact ⟨[],Nat.zero_le _,.nil _⟩
    | forward step _ ih =>
      obtain ⟨es,size,rest⟩ := ih
      exact ⟨_ :: es,Nat.succ_le_succ size,.forward step rest⟩
    | backward step _ ih =>
      obtain ⟨es,size,rest⟩ := ih
      exact ⟨_ :: es,Nat.succ_le_succ size,.backward step rest⟩
  obtain ⟨edges,size,linked⟩ := extract chain
  obtain ⟨article,ok,bound⟩ := linked.article
  exact ⟨edges,article,size,ok,bound⟩

/-- A chain of at most `n` firings has a tier-0 proof of at most `3 * n + 1` nodes. -/
theorem DeclaredComputation.Chain.proof {n : ℕ} {a b : C.T} (chain : C.Chain n a b) :
    ∃ (proof : List (Node (conversion C))) (root : Kid),
      check [] proof root (a,b) = true ∧ proof.length ≤ 3*n+1 := by
  obtain ⟨edges,article,count,accepted,size⟩ := chain.transcript
  exact ⟨article.1,article.2,(checkedChain_iff.mp accepted).2,by omega⟩

#print axioms DeclaredComputation.Chain.proof

end Mettapedia.Logic.TierZero.ComputedConversion
