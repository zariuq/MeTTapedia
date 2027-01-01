module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Linking

/-!
# A finite equation scheme for arbitrarily large local contexts

The table is an input. Its entries are visited in order and equal
entries remain separate occurrences. Two fixed equations, for a hit
and for the tail, replace any number of answer alternatives. This is
valid under recursive calls and first-answer contexts. There is no
bound on the number of declarations a caller may supply.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Dictionary

universe u v
variable {Q : Type u} {V : Type v}

structure Request (V : Type v) where
  key : V
  rows : List (V × V)

variable [DecidableEq V]

def values (r : Request V) : List V :=
  r.rows.filterMap fun row => if row.1 = r.key then some row.2 else none

/-- Only one row is inspected before the recursive call. -/
def scan : Equations (Request V) V
  | ⟨_,[]⟩ => .empty
  | ⟨key,(a,b)::rows⟩ =>
      .superpose (if a = key then .quote b else .empty) (.call ⟨key,rows⟩)

/-- The reference expression expands the matching rows into separate
alternatives, followed by the ordinary inferences. -/
def expanded (xs : List V) (body : Code Q V) : Code Q V :=
  xs.foldr (fun x c => .superpose (.quote x) c) body

omit [DecidableEq V] in
theorem expanded_done {ρ : Replies Q V} {c : Code Q V} {ys : List V}
    (h : c.eval .written ρ (.done ys)) (xs : List V) :
    (expanded xs c).eval .written ρ (.done (xs ++ ys)) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact Or.inl ⟨[x],_,Or.inr rfl,ih,rfl⟩

def client (source : Q → Request V) (body : Equations Q V) :
    Q → Code (Request V ⊕ Q) V :=
  fun q => .superpose (.call (.inl (source q))) ((body q).subst (fun i => .call (.inr i)))

def program (source : Q → Request V) (body : Equations Q V) : Equations (Request V ⊕ Q) V :=
  scan.link id (client source body)

omit [DecidableEq V] in
private theorem append_assoc (p q r : Search V) :
    Search.append (Search.append p q) r = Search.append p (Search.append q r) := by
  funext t
  apply propext
  cases t with
  | done xs =>
    constructor
    · rintro ⟨_,c,⟨a,b,x,y,rfl⟩,z,rfl⟩
      exact ⟨a,b ++ c,x,⟨b,c,y,z,rfl⟩,List.append_assoc ..⟩
    · rintro ⟨a,_,x,⟨b,c,y,z,rfl⟩,rfl⟩
      exact ⟨a ++ b,c,⟨a,b,x,y,rfl⟩,z,(List.append_assoc ..).symm⟩
  | more xs =>
    constructor
    · rintro ((x|⟨a,b,x,y,rfl⟩)|⟨_,c,⟨a,b,x,y,rfl⟩,z,rfl⟩)
      · exact Or.inl x
      · exact Or.inr ⟨_,_,x,Or.inl y,rfl⟩
      · exact Or.inr ⟨a,b ++ c,x,Or.inr ⟨b,c,y,z,rfl⟩,List.append_assoc ..⟩
    · rintro (x|⟨a,b,x,y,rfl⟩)
      · exact Or.inl (Or.inl x)
      · rcases y with y|⟨b,c,y,z,rfl⟩
        · exact Or.inl (Or.inr ⟨_,_,x,y,rfl⟩)
        · exact Or.inr ⟨a ++ b,c,⟨a,b,x,y,rfl⟩,z,(List.append_assoc ..).symm⟩

omit [DecidableEq V] in
private theorem empty_append (p : Search V) (stops : p (.more [])) :
    Search.append (Search.start (Search.exactList [])) p = p := by
  funext t
  apply propext
  cases t <;> simp [Search.append,Search.start,Search.exactList]
  rintro rfl
  exact stops

omit [DecidableEq V] in
private theorem written (p q : Search V) :
    Search.choice .written p q = Search.append p q :=
  funext fun _ => propext (by simp [Search.choice])

omit [DecidableEq V] in
private theorem start (p : Search V) (stops : p (.more [])) : Search.start p = p :=
  funext fun _ => propext ⟨by rintro (rfl|h);exact stops;exact h,Or.inr⟩

theorem append_scan (r : Request V) (c : Code Q V) (ρ : Replies Q V) :
    Search.append (scan.runs .written r) (c.eval .written ρ) =
      (expanded (values r) c).eval .written ρ := by
  obtain ⟨key,rows⟩ := r
  induction rows with
  | nil =>
    rw [Equations.unfold_at scan .written,scan,Code.eval,empty_append _ (c.stoppable ..)]
    rfl
  | cons row rows ih =>
    obtain ⟨a,b⟩ := row
    rw [Equations.unfold_at scan .written,scan,Code.eval,written,Code.eval,
      start _ (.stop _),append_assoc,ih]
    by_cases same : a = key
    · simp [values,same,expanded,Code.eval,written]
    · rw [ite_eq_right same,Code.eval,empty_append _ (Code.stoppable ..)]
      simp [values,same]

theorem lookup_preserves (source : Q → Request V) (body : Equations Q V) (q : Q) :
    (program source body).runs .written (.inr q) =
      Equations.runs (fun i => expanded (values (source i)) (body i)) .written q := by
  rw [program,Equations.link_iff]
  have equal : Equations.clientStep (scan.runs .written ∘ id) (client source body) .written =
      Equations.step (fun i => expanded (values (source i)) (body i)) .written := by
    funext ρ x
    unfold Equations.clientStep Equations.step client
    rw [Code.eval,Code.eval,Code.rename_eval,written]
    change Search.append (Search.start (scan.runs .written (source x)))
      ((body x).eval .written ρ) = _
    rw [start _ (.stop _),append_scan]
  rw [equal]
  rfl

end Mettapedia.GSLT.Compilation.AnswerSearch.Dictionary
