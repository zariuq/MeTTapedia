module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyGround

/-!
# Rechecking the same constructor expression across an index revision

A child exposes one computed index. Its parent asks for another.
For a fixed constructor expression those two calculations must
agree with each other, not necessarily with their old values. The
root alone is compared with the submitted conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource.Ground

open Paths

variable {p n count : ℕ} {axes : List (Axis p)} {roles : Roles p}
    {Γ : Context p n} {b : Base.{0} p} {d : Rows roles axes count}
    {i : Indices b axes} {r : Row axes Γ} {e : Values b Γ}

/-- The slots in the telescope are unchanged. Each directly required
or supplied index vector may be recomputed in its own field context.
The context length identifies the field within its constructor. -/
structure Edit (axes : List (Axis p)) (count : ℕ) where
  update : Fin count → {n : ℕ} → {Γ : Context p n} → Target Γ axes → Target Γ axes

namespace Edit

variable (f : Edit axes count) (tag : Fin count)

def keep : Edit axes count := ⟨fun _ _ _ t => t⟩

def argument : {u : Slot p} → Argument axes Γ u → Argument axes Γ u
  | _,.recursive t => .recursive (f.update tag t)
  | _,a => a

def row : {n : ℕ} → {Γ : Context p n} → Row axes Γ → Row axes Γ
  | _,_,.endAt t => .endAt (f.update tag t)
  | _,_,.bind a r => .bind (f.argument tag a) (row r)

def rows (d : Rows roles axes count) : Rows roles axes count :=
  fun i => f.row i (d i)

theorem keep_rows (d : Rows roles axes count) : keep.rows d = d := by
  funext k
  unfold rows
  suffices ∀ {n : ℕ} {Γ : Context p n} (r : Row axes Γ), keep.row k r = r from this _
  intro n Γ r
  induction r with
  | endAt => rfl
  | bind a r ih =>
    rw [row,ih]
    cases a <;> rfl

end Edit

/-- An occurrence, not an already evaluated index. -/
structure Port (b : Base.{0} p) (axes : List (Axis p)) (count : ℕ) where
  tag : Fin count
  {width : ℕ}
  {context : Context p width}
  index : Target context axes
  values : Values b context

def Port.eval (f : Edit axes count) (s : Port b axes count) : Indices b axes :=
  (f.update s.tag s.index).run s.values

structure Boundary (b : Base.{0} p) (axes : List (Axis p)) (count : ℕ) where
  result : Port b axes count
  edges : List (Port b axes count × Port b axes count)

namespace Boundary

variable (q r : Boundary b axes count) (f : Edit axes count)

def attach (parent : Port b axes count) : Boundary b axes count :=
  ⟨r.result,(q.result,parent) :: (q.edges ++ r.edges)⟩

def Fits (j : Indices b axes) :=
  q.result.eval f = j ∧ ∀ pair ∈ q.edges, pair.1.eval f = pair.2.eval f

theorem attach_iff (parent : Port b axes count) (j : Indices b axes) :
    (q.attach r parent).Fits f j ↔ q.Fits f (parent.eval f) ∧ r.Fits f j := by
  simp only [Fits,attach,List.forall_mem_cons,List.forall_mem_append]
  tauto

end Boundary

mutual
  def Witness.boundary : {j : Indices b axes} → Witness b d j → Boundary b axes count
    | _,.cite tag fields => Supply.boundary tag fields

  def Supply.boundary (tag : Fin count) :
      {n : ℕ} → {Γ : Context p n} → {r : Row axes Γ} → {e : Values b Γ} →
        {j : Indices b axes} → Supply b d r e j → Boundary b axes count
    | _,_,_,e,_,.finish t => ⟨⟨tag,t,e⟩,[]⟩
    | _,_,_,_,_,.number _ rest => Supply.boundary tag rest
    | _,_,_,e,_,.child (t := t) w rest =>
      w.boundary.attach (Supply.boundary tag rest) ⟨tag,t,e⟩
end

variable {label : Fin count → DeclName}

theorem spelling {l r : Fin count} {xs ys : List Raw}
    (inj : Function.Injective label)
    (same : applyArgs (.const (label l)) xs = applyArgs (.const (label r)) ys) :
    l = r ∧ xs = ys := by
  have h := congrArg (fun t => spine (label l) t []) same
  rw [spine_apply,spine_apply,spine,spine] at h
  simp only [ite_true,List.append_nil] at h
  split at h
  · exact ⟨inj (by assumption), Option.some.inj h⟩
  contradiction

theorem numeral_injective : Function.Injective ProductRecursion.numeral := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j <;> simp_all [ProductRecursion.numeral]
  | succ i ih =>
    intro j h
    cases j with
    | zero => simp [ProductRecursion.numeral] at h
    | succ j =>
      simp only [ProductRecursion.numeral,Tm.app.injEq,true_and] at h
      exact congrArg Nat.succ (ih h)

variable (f : Edit axes count)

/-- A family can change its index expressions without changing the
constructor word. Every internal equality is between *two new*
computations. No judgment from the old declaration is assumed. -/
theorem Witness.recheck_iff (inj : Function.Injective label) (w : Witness b d i) :
    ∀ j, (∃ v : Witness b (f.rows d) j, v.term label = w.term label) ↔
      w.boundary.Fits f j := by
  refine Witness.rec
    (motive_1 := fun _ q => ∀ j, (∃ v : Witness b (f.rows d) j, v.term label = q.term label) ↔
      q.boundary.Fits f j)
    (motive_2 := fun r e _ xs => ∀ tag j,
       (∃ ys : Supply b (f.rows d) (f.row tag r) e j, ys.terms label = xs.terms label) ↔
          (xs.boundary tag).Fits f j)
    ?_ ?_ ?_ ?_ w
  · intro tag _ fields ih j
    rw [Witness.boundary,← ih tag j]
    constructor
    · rintro ⟨v,h⟩
      cases v with
      | cite m ys =>
        rw [Witness.term,Witness.term] at h
        obtain ⟨rfl,same⟩ := spelling inj h
        exact ⟨ys,same⟩
    · rintro ⟨ys,h⟩
      exact ⟨.cite tag ys,by erw [Witness.term,Witness.term,h]⟩
  · intro n Γ env t tag j
    rw [Supply.boundary,Edit.row]
    constructor
    · rintro ⟨v,_⟩
      cases v
      exact ⟨rfl,by simp⟩
    · rintro ⟨eq,_⟩
      subst j
      exact ⟨.finish _,rfl⟩
  · intro _ _ _ _ _ x rest ih tag j
    erw [Supply.boundary,Edit.row,Edit.argument,← ih tag j]
    constructor
    · rintro ⟨v,h⟩
      cases v with
      | number y ys =>
        erw [Supply.terms,Supply.terms] at h
        obtain ⟨num,same⟩ := List.cons.inj h
        obtain rfl := numeral_injective num
        exact ⟨ys,same⟩
    · rintro ⟨ys,h⟩
      exact ⟨.number x ys, by erw [Supply.terms,Supply.terms,h]⟩
    · intro _ h; contradiction
  · intro _ _ _ _ _ t x rest head tail tag j
    erw [Supply.boundary,Boundary.attach_iff,← head,← tail,Edit.row,Edit.argument]
    constructor
    · rintro ⟨v,h⟩
      cases v with
      | child y ys =>
        erw [Supply.terms,Supply.terms] at h
        obtain ⟨a,b⟩ := List.cons.inj h
        exact ⟨⟨y,a⟩,⟨ys,b⟩⟩
    · rintro ⟨⟨y,h⟩,⟨ys,s⟩⟩
      exact ⟨.child y ys,by erw [Supply.terms,Supply.terms,h,s]⟩

/-- The criterion can be checked against the new indices alone;
there is no premise postulating that the old term is still typed. -/
theorem Witness.material_recheck (inj : Function.Injective label) (w : Witness b d i)
    (j : Indices b axes) :
    (∃ (v : Witness b (f.rows d) j), v.term label = w.term label ∧
        v.member ∈ (Rows.carrier (f.rows d) b j).carrier) ↔
      w.boundary.Fits f j := by
  rw [← w.recheck_iff f inj]
  exact ⟨fun ⟨v,h,_⟩ => ⟨v,h⟩,fun ⟨v,h⟩ => ⟨v,h,(v.at_index j).mpr rfl⟩⟩

def Port.revise (s : Port b axes count) : Port b axes count :=
  { s with index := f.update s.tag s.index }

def Boundary.revise (q : Boundary b axes count) : Boundary b axes count :=
  ⟨q.result.revise f,q.edges.map fun pair => (pair.1.revise f,pair.2.revise f)⟩

theorem Boundary.revise_attach (q r : Boundary b axes count) (parent : Port b axes count) :
    (q.attach r parent).revise f = (q.revise f).attach (r.revise f) (parent.revise f) := by
  simp [Boundary.revise,Boundary.attach]

/-- Equality of the submitted expressions fixes the correspondence
of their occurrences. No sorting or matching of equal types is needed. -/
theorem Witness.boundary_eq (inj : Function.Injective label) (w : Witness b d i) :
    ∀ {j} (v : Witness b (f.rows d) j), v.term label = w.term label →
      v.boundary = w.boundary.revise f := by
  refine Witness.rec
    (motive_1 := fun _ q => ∀ {j} (v : Witness b (f.rows d) j), v.term label = q.term label →
      v.boundary = q.boundary.revise f)
    (motive_2 := fun r e _ xs => ∀ tag {j} (ys : Supply b (f.rows d) (f.row tag r) e j),
       ys.terms label = xs.terms label → ys.boundary tag = (xs.boundary tag).revise f)
    ?_ ?_ ?_ ?_ w
  · intro tag _ fields ih j v h
    cases v with
    | cite m ys =>
      rw [Witness.term,Witness.term] at h
      obtain ⟨rfl,same⟩ := spelling inj h
      rw [Witness.boundary,Witness.boundary]
      exact ih m ys same
  · intro n Γ env t tag j
    rw [Edit.row]
    intro v _
    cases v
    rw [Supply.boundary,Supply.boundary]
    rfl
  · intro _ _ _ _ _ x rest ih tag j
    erw [Edit.row,Edit.argument]
    · intro v h
      cases v with
      | number y ys =>
        erw [Supply.terms,Supply.terms] at h
        obtain ⟨num,same⟩ := List.cons.inj h
        obtain rfl := numeral_injective num
        erw [Supply.boundary,Supply.boundary]
        exact ih tag ys same
    · intro _ h; contradiction
  · intro _ _ _ _ _ t x rest head tail tag j
    rw [Edit.row,Edit.argument]
    intro v h
    cases v with
    | child y ys =>
      erw [Supply.terms,Supply.terms] at h
      obtain ⟨a,c⟩ := List.cons.inj h
      erw [Supply.boundary,Supply.boundary,Boundary.revise_attach,head y a,tail tag ys c]
      rfl

def Boundary.intermediates (q : Boundary b axes count) :=
  q.edges.map fun pair => pair.1.eval f

def Boundary.Fixed (q : Boundary b axes count) :=
  q.result.eval f = q.result.eval Edit.keep ∧
  ∀ pair ∈ q.edges, pair.1.eval f = pair.1.eval Edit.keep ∧
    pair.2.eval f = pair.2.eval Edit.keep

theorem Boundary.intermediates_revise (q : Boundary b axes count) :
    (q.revise f).intermediates Edit.keep = q.intermediates f := by
  simp only [Boundary.revise,Boundary.intermediates,List.map_map]
  rfl

theorem Boundary.fixed_iff (q : Boundary b axes count) (ok : q.Fits Edit.keep i) :
    q.Fixed f ↔ q.Fits f i ∧ q.intermediates f = q.intermediates Edit.keep := by
  unfold Fixed Fits intermediates
  rw [List.map_eq_map_iff]
  obtain ⟨eq,h⟩ := ok
  constructor
  · rintro ⟨a,g⟩
    exact ⟨⟨a.trans eq,fun e m => (g e m).1.trans ((h e m).trans (g e m).2.symm)⟩,
      fun e m => (g e m).1⟩
  · rintro ⟨⟨a,g⟩,s⟩
    exact ⟨a.trans eq.symm,fun e m => ⟨s e m,(g e m).symm.trans ((s e m).trans (h e m))⟩⟩

/-- Reusing every intermediate judgment is a stronger promise.
The target at each visited end of an edge must keep its old value. -/
theorem Witness.all_judgments (inj : Function.Injective label) (w : Witness b d i) :
    (∃ v : Witness b (f.rows d) i, v.term label = w.term label ∧
       v.boundary.intermediates Edit.keep = w.boundary.intermediates Edit.keep) ↔
      w.boundary.Fixed f := by
  have original : w.boundary.Fits Edit.keep i := by
    rw [← w.recheck_iff Edit.keep inj,Edit.keep_rows]
    exact ⟨w,rfl⟩
  rw [Boundary.fixed_iff f _ original,← w.recheck_iff f inj]
  constructor
  · rintro ⟨v,h,kept⟩
    rw [w.boundary_eq f inj v h,Boundary.intermediates_revise] at kept
    exact ⟨⟨v,h⟩,kept⟩
  · rintro ⟨⟨v,h⟩,kept⟩
    refine ⟨v,h,?_⟩
    rw [w.boundary_eq f inj v h,Boundary.intermediates_revise,kept]

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource.Ground
