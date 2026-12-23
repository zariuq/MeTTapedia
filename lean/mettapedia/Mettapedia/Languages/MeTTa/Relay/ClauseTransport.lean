module

public import Mettapedia.Languages.MeTTa.Relay.ClauseArticle

/-!
# Transport of local obligations under a change of occurrence addresses

A node reads its ports in order, even when two ports name the same row.
The local instruction operates on those rows alone. Reindexing the reads
does not change the local inference. This is a result about consequence,
not about permission to reuse a historical firing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ClauseArticle

open Mettapedia.Logic.LP ClauseModels Addressed

def ports : Instruction → List ℕ
  | .resolve a _ b _ | .superpose a _ _ b _ _ => [a,b]
  | .factor a _ _ | .delete a _ | .merge a _ _ _ _ => [a]

def move (f : ℕ → ℕ) : Instruction → Instruction
  | .resolve a i b j => .resolve (f a) i (f b) j
  | .superpose a i rev b j p => .superpose (f a) i rev (f b) j p
  | .factor a i j => .factor (f a) i j
  | .delete a i => .delete (f a) i
  | .merge a i rev j flip => .merge (f a) i rev j flip

def relative : Instruction → Instruction
  | .resolve _ i _ j => .resolve 0 i 1 j
  | .superpose _ i rev _ j p => .superpose 0 i rev 1 j p
  | .factor _ i j => .factor 0 i j
  | .delete _ i => .delete 0 i
  | .merge _ i rev j flip => .merge 0 i rev j flip

variable {α : Type*}

def selectRows (xs : List α) : List ℕ → Option (List α)
  | [] => some []
  | i :: is => do return (← xs[i]?) :: (← selectRows xs is)

theorem selectRows_subset {xs ys : List α} {ids : List ℕ}
    (h : selectRows xs ids = some ys) : ys ⊆ xs := by
  induction ids generalizing ys with
  | nil => simp [selectRows] at h; subst ys; exact List.nil_subset _
  | cons i is ih =>
    cases h₁ : xs[i]? with
    | none => simp [selectRows,h₁] at h
    | some y =>
      cases h₂ : selectRows xs is with
      | none => simp [selectRows,h₁,h₂] at h
      | some zs =>
        simp [selectRows,h₁,h₂] at h
        rw [← h]
        exact List.cons_subset.mpr ⟨List.mem_of_getElem? h₁,ih h₂⟩

theorem selectRows_move {xs ys : List α} (f : ℕ → ℕ) (ids : List ℕ)
    (same : ∀ i ∈ ids, ys[f i]? = xs[i]?) :
    selectRows ys (ids.map f) = selectRows xs ids := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,selectRows,same i (by simp),ih (fun j hj => same j (by simp [hj]))]

variable {d : Alphabet}

def replayNode (d : Alphabet) (xs : Problem (sig d)) (c : Instruction) :
    Option (Row (sig d)) := do
  let ps ← selectRows xs (ports c)
  let child ← execute ps (fresh d false) (fresh d true) (relative c)
  return child.val

theorem replayNode_move (xs ys : Problem (sig d)) (f : ℕ → ℕ) (c : Instruction)
    (same : ∀ i ∈ ports c, ys[f i]? = xs[i]?) :
    replayNode d ys (move f c) = replayNode d xs c := by
  have p : ports (move f c) = (ports c).map f := by cases c <;> rfl
  have r : relative (move f c) = relative c := by cases c <;> rfl
  unfold replayNode
  rw [p,selectRows_move f _ same,r]

/-- Transform prepends derived rows; Relay appends them. Roots retain
input order in both stores. -/
def storeAddress (r k a : ℕ) : ℕ := if a < r then k + a else r + k - 1 - a

def articleAddress (r k i : ℕ) : ℕ := if i < k then r + k - 1 - i else i - k

theorem article_store {r k a : ℕ} (h : a < r + k) :
    articleAddress r k (storeAddress r k a) = a := by
  unfold articleAddress storeAddress
  split_ifs <;> omega

theorem store_article {r k i : ℕ} (h : i < k + r) :
    storeAddress r k (articleAddress r k i) = i := by
  unfold storeAddress articleAddress
  split_ifs <;> omega

theorem store_read (roots derived : List α) {a : ℕ}
    (h : a < roots.length + derived.length) :
    (derived.reverse ++ roots)[storeAddress roots.length derived.length a]? =
      (roots ++ derived)[a]? := by
  unfold storeAddress
  split
  next small =>
    rw [List.getElem?_append_left small, List.getElem?_append_right (by simp)]
    simp
  next large =>
    rw [List.getElem?_append_left (by simp only [List.length_reverse]; omega),
        List.getElem?_reverse (by omega), List.getElem?_append_right (by omega)]
    congr 1
    omega

def originalOffset (i j : ℕ) : ℕ := if j < i then j else j + 1

def remainderOffset (i j : ℕ) : Option ℕ :=
  if j = i then none else if j < i then some j else some (j - 1)

theorem second_read (xs : List α) (i j : ℕ) :
    (xs.eraseIdx i)[j]? = xs[originalOffset i j]? ∧
    remainderOffset i (originalOffset i j) = some j := by
  rw [List.getElem?_eraseIdx]
  constructor
  · unfold originalOffset
    split <;> rfl
  · by_cases h : j < i
    · simp [originalOffset, remainderOffset, h, h.ne]
    · have h' : i < j + 1 := by omega
      simp [originalOffset, remainderOffset, h, h'.ne', h'.not_gt]

/-- Instantiating the reindexing lemma for the actual store permutation
preserves the *computed* inference, including its resulting substitution
on residual literals. The two ports of a self-inference remain separate. -/
theorem replayNode_store (roots derived : Problem (sig d))
    (c : Instruction) (valid : ∀ i ∈ ports c, i < roots.length + derived.length) :
    replayNode d (derived.reverse ++ roots)
      (move (storeAddress roots.length derived.length) c) =
    replayNode d (roots ++ derived) c :=
  replayNode_move _ _ _ _ fun i hi => store_read roots derived (valid i hi)

variable {M : Type*} [(FirstOrderBridge.language (sig d)).Structure M]

theorem replayNode_sound {xs : Problem (sig d)} {c : Instruction} {y : Row (sig d)}
    (h : replayNode d xs c = some y) (model : Models xs M) (ρ : (sig d).vars → M) :
    AnyAt ρ y := by
  cases h₁ : selectRows xs (ports c) with
  | none => simp [replayNode,h₁] at h
  | some ps =>
    cases h₂ : execute ps (fresh d false) (fresh d true) (relative c) with
    | none => simp [replayNode,h₁,h₂] at h
    | some line =>
      simp [replayNode,h₁,h₂] at h
      rw [← h]
      exact line.property.sound (fun p hp => model p (selectRows_subset h₁ hp)) ρ

def replayRows (d : Alphabet) (xs : Problem (sig d)) :
    List Instruction → Option (Problem (sig d))
  | [] => some []
  | c :: cs => do
    let y ← replayNode d xs c
    return y :: (← replayRows d (xs ++ [y]) cs)

theorem replayRows_sound {xs ys : Problem (sig d)} {cs : List Instruction}
    (h : replayRows d xs cs = some ys) (model : Models xs M) : Models (xs ++ ys) M := by
  induction cs generalizing xs ys with
  | nil => simp [replayRows] at h; subst ys; simpa using model
  | cons c cs ih =>
    cases h₁ : replayNode d xs c with
    | none => simp [replayRows,h₁] at h
    | some y =>
      cases h₂ : replayRows d (xs ++ [y]) cs with
      | none => simp [replayRows,h₁,h₂] at h
      | some zs =>
        simp [replayRows,h₁,h₂] at h
        have ext : Models (xs ++ [y]) M := by
          intro z hz ρ
          rcases List.mem_append.mp hz with old | new
          · exact model z old ρ
          · obtain rfl := List.mem_singleton.mp new
            exact replayNode_sound h₁ model ρ
        simpa [← h] using ih h₂ ext

/-- Move a whole subproof, even across a replacement prefix of a different
length. Missing unused occurrences need no correspondence. The function
on new rows is chronology, not lookup by equality of conclusions. -/
def relocate (before after : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < before then f i else after + (i - before)

theorem replayRows_move {xs ys out : Problem (sig d)} {cs : List Instruction}
    (f : ℕ → ℕ) (h : replayRows d xs cs = some out)
    (same : ∀ c ∈ cs, ∀ i ∈ ports c, i < xs.length → ys[f i]? = xs[i]?) :
    replayRows d ys (cs.map (move (relocate xs.length ys.length f))) = some out := by
  induction cs generalizing xs ys out f with
  | nil => simpa [replayRows] using h
  | cons c cs ih =>
    let g := relocate xs.length ys.length f
    have readSame : ∀ cmd ∈ c :: cs, ∀ i ∈ ports cmd, ys[g i]? = xs[i]? := by
      intro cmd hc i hi
      by_cases small : i < xs.length
      · simpa [g,relocate,small] using same cmd hc i hi small
      simp only [g, relocate, small, ↓reduceIte]
      rw [List.getElem?_eq_none (by omega : ys.length ≤ _),
          List.getElem?_eq_none (by omega : xs.length ≤ i)]
    cases h₁ : replayNode d xs c with
    | none => simp [replayRows,h₁] at h
    | some y =>
      have moved : replayNode d ys (move g c) = some y :=
        (replayNode_move xs ys g c (readSame c (by simp))).trans h₁
      cases h₂ : replayRows d (xs ++ [y]) cs with
      | none => simp [replayRows,h₁,h₂] at h
      | some zs =>
        have next : ∀ cmd ∈ cs, ∀ i ∈ ports cmd, i < (xs ++ [y]).length →
            (ys ++ [y])[g i]? = (xs ++ [y])[i]? := by
          intro cmd hc i hi lt
          have e := readSame cmd (by simp [hc]) i hi
          by_cases small : i < xs.length
          · have bound : g i < ys.length := by
              by_contra! hge
              rw [List.getElem?_eq_none hge,List.getElem?_eq_getElem small] at e
              contradiction
            rw [List.getElem?_append_left bound,List.getElem?_append_left small,e]
          simp only [List.length_append,List.length_cons,List.length_nil] at lt
          have atEnd : i = xs.length := by omega
          simp [atEnd,g,relocate]
        have ext : relocate (xs ++ [y]).length (ys ++ [y]).length g = g := by
          funext i
          simp only [g,relocate,List.length_append,List.length_cons,List.length_nil]
          split <;> split <;> omega
        have tail := ih g h₂ next
        rw [ext] at tail
        simp [replayRows,h₁,h₂] at h
        rw [List.map_cons,replayRows]
        change (do let z ← replayNode d ys (move g c)
                   return z :: (← replayRows d (ys ++ [z]) (cs.map (move g)))) = some out
        simp [moved,tail,h]

/-- Conditional use of a common derivation in a branch. No other branch's
assumptions enter either the hypothesis or the conclusion. -/
theorem branch_refutes {xs ys localRows zs : Problem (sig d)} {cs tail : List Instruction}
    (shared : replayRows d xs cs = some ys)
    (branch : replayRows d ((xs ++ ys) ++ localRows) tail = some zs)
    (empty : [] ∈ ((xs ++ ys) ++ localRows) ++ zs) [Nonempty M] :
    ¬ Models (xs ++ localRows) M := by
  intro m
  have common : Models (xs ++ ys) M :=
    replayRows_sound shared (fun c h => m c (List.mem_append_left _ h))
  have allRows : Models ((xs ++ ys) ++ localRows) M := by
    intro c h
    rcases List.mem_append.mp h with old | added
    · exact common c old
    · exact m c (List.mem_append_right _ added)
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨_,bad,_⟩ := replayRows_sound branch allRows _ empty (fun _ => x)
  exact List.not_mem_nil bad

/-- Observe every argument, including those under the rewritten site. -/
def render (d : Alphabet) : Term (sig d) → Expr
  | .var v => .slot v
  | .const c => .node (d.constants.get c).1 []
  | .app f args => .node (d.functions.get f).1
      ((List.finRange _).map fun i => render d (args i))
termination_by structural t => t

def renderTest (d : Alphabet) : Test (sig d) → Expr
  | .inl a => .node (d.tests.get a.symbol).1
      ((List.finRange _).map fun i => render d (a.args i))
  | .inr (s,t) => .node "eq" [render d s,render d t]

def renderRow (d : Alphabet) (r : Row (sig d)) : List (Bool × Expr) :=
  r.map fun
    | .pos p => (true, renderTest d p)
    | .neg p => (false, renderTest d p)

/-- The chosen occurrence must be empty. Report all intermediate rows,
with internal fresh slots (exact for ground conclusions). -/
def transcript (d : Alphabet) (rs : Inputs) (cs : List Instruction) (last : ℕ) :
    Option (List (List (Bool × Expr))) := do
  let xs ← decode d rs
  let ys ← replayRows d xs cs
  let c ← (xs ++ ys)[last]?
  guard c.isEmpty
  return ys.map (renderRow d)

theorem transcript_sound {rs : Inputs} {cs : List Instruction} {last : ℕ}
    {out : List (List (Bool × Expr))} (h : transcript d rs cs last = some out) :
    ∃ xs ys, decode d rs = some xs ∧ replayRows d xs cs = some ys ∧
      ys.map (renderRow d) = out ∧ (xs ++ ys)[last]? = some [] ∧
      ∀ (D : Type*) [s : (FirstOrderBridge.language (sig d)).Structure D] [Nonempty D],
        ¬ @Models _ xs D s := by
  cases h₁ : decode d rs with
  | none => simp [transcript,h₁] at h
  | some xs =>
    cases h₂ : replayRows d xs cs with
    | none => simp [transcript,h₁,h₂] at h
    | some ys =>
      cases h₃ : (xs ++ ys)[last]? with
      | none => simp [transcript,h₁,h₂,h₃] at h
      | some c =>
        cases c with
        | cons => simp [transcript,h₁,h₂,h₃] at h
        | nil =>
          refine ⟨xs,ys,rfl,h₂,?_,h₃,?_⟩
          · simpa [transcript,h₁,h₂,h₃] using h
          intro D s ne m
          obtain ⟨x⟩ := ne
          obtain ⟨_,bad,_⟩ := replayRows_sound h₂ m _ (List.mem_of_getElem? h₃) (fun _ => x)
          exact List.not_mem_nil bad

end Mettapedia.Languages.MeTTa.Relay.ClauseArticle
