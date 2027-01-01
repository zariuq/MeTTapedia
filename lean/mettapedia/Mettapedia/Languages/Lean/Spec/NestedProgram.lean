module

public import Mettapedia.Languages.Lean.Spec.NestedRealization

/-!
# Exact constructor readback in the computed ordinary block
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

variable {src : InductDecl} {names : List Name} {so : Block.SortOracle}
  {whnf : List Expr → Expr → Check.Res Expr} {marked : Bool} {depth : Nat}
  {E : Env} {rs : List Request} {row : Row}

/-- A nonrecursive result either was independent already, or admits
a representative that is family-free in the required positions and
whose written field uses no private name. The later field claims check the change of representative. -/
theorem classify_nonrecursive {k : Nat} {Γ : List Expr} {A : Expr} :
    classify src names whnf marked depth k Γ A = .ok .nonrecursive ↔
      A.mentions names = false ∨
      (A.mentions (names.drop src.ntypes) = false ∧
        ∃ xs body, Block.deepWhnfField whnf depth Γ (consumeTypeAnnotations A) = .ok (xs, body) ∧
          (if marked then body else forallTel xs body).mentions names = false) := by
  unfold classify
  by_cases used : A.mentions names = true
  · rw [ite_eq_left used]
    constructor
    · intro h
      cases hdw : Block.deepWhnfField whnf depth Γ (consumeTypeAnnotations A) with
      | out | no => simp [hdw] at h
      | ok p =>
        obtain ⟨xs,body⟩ := p
        simp only [hdw] at h
        by_cases free : A.mentions (names.drop src.ntypes) = false ∧
            (if marked then body else forallTel xs body).mentions names = false
        · exact .inr ⟨free.1,xs,body,rfl,free.2⟩
        · rw [ite_eq_right free] at h
          cases tag : body.unApp.1 <;> simp [tag] at h
          split at h <;> cases h
    · rintro (free | ⟨original,xs,body,reduced,clear⟩)
      · simp [used] at free
      · rw [reduced]
        exact ite_eq_left ⟨original,clear⟩
  · rw [ite_eq_right used]
    exact iff_of_true rfl (.inl (Bool.eq_false_iff.mpr used))

theorem no_temporary_occurrence {k : Nat} {Γ : List Expr} {A : Expr}
    (h : classify src names whnf marked depth k Γ A = .ok .nonrecursive) :
    A.mentions (names.drop src.ntypes) = false := by
  rcases classify_nonrecursive.mp h with free | reduced
  · exact mentions_mono (fun _ m => List.mem_of_mem_drop m) free
  · exact reduced.1

/-- At each field the sort oracle and recursive-domain check saw exactly
the preceding fields (with head type annotations stripped) in scope, plus the outer parameter context. -/
theorem readFields_sound {k : Nat} {Γ ds : List Expr} {fs : List Field}
    (h : readFields src names so whnf marked depth k Γ ds = .ok fs) :
    fs.map Field.dom = ds ∧ ∀ i f, fs[i]? = some f →
      f.type = consumeTypeAnnotations f.dom ∧
      classify src names whnf marked depth (k+i) (((fs.take i).map Field.type).reverse ++ Γ) f.dom = .ok f.kind ∧
      so src.uvars (((fs.take i).map Field.type).reverse ++ Γ) f.type = .ok f.level := by
  induction ds generalizing k Γ fs with
  | nil =>
    cases h
    exact ⟨rfl, by simp⟩
  | cons A ds ih =>
    rw [readFields] at h
    obtain ⟨kind, classified, h⟩ := bind_ok.mp h
    split at h
    · next level inferred =>
      obtain ⟨tail, ht, out⟩ := bind_ok.mp h
      cases pure_ok.mp out
      obtain ⟨eq, atPos⟩ := ih ht
      refine ⟨congrArg (A :: ·) eq, ?_⟩
      intro i f hpos
      cases i with
      | zero =>
        cases Option.some.inj hpos
        exact ⟨rfl, classified, inferred⟩
      | succ i =>
        obtain ⟨same, used, sort⟩ := atPos i f hpos
        refine ⟨same, ?_, ?_⟩
        · simpa [show k + (i+1) = k+1+i by omega] using used
        · simpa using sort
    · cases h

/-- The body immediately below the source parameter prefix. -/
def ctorBody (src : InductDecl) (I : Name) (c : Constructor) : Expr :=
  forallTel (c.fields.map Field.dom)
    (appN (.const I (VLevel.params src.uvars))
      (bvarsFrom c.fields.length src.nparams ++ c.ret))

/-- Each constructor keeps its position, name and binders, realizes the
whole transformed telescope and uses the inferred annotations at every
field. -/
structure WrittenCtor (E : Env) (src : InductDecl) (rs : List Request)
    (names : List Name) (so : Block.SortOracle)
    (whnf : List Expr → Expr → Check.Res Expr) (marked : Bool) (depth : Nat) (row : Row)
    (t : Telescope) (c : Constructor) : Prop where
  name : c.name = t.name
  params : c.params = t.params
  count : c.fields.length = t.nfields
  body : walk E src (resolve rs) 0 t.body = .ok (ctorBody src row.name c)
  indices : c.ret.length = row.indices.length
  independent : ∀ i ∈ c.ret, i.mentions names = false
  fields : ∀ i f, c.fields[i]? = some f →
    f.type = consumeTypeAnnotations f.dom ∧
      classify src names whnf marked depth i (((c.fields.take i).map Field.type).reverse ++ src.params.reverse)
        f.dom = .ok f.kind ∧
      so src.uvars (((c.fields.take i).map Field.type).reverse ++ src.params.reverse)
        f.type = .ok f.level

theorem readCtor_sound {t : Telescope} {c : Constructor}
    (h : readCtor E src rs names so whnf marked depth row t = .ok c) :
    WrittenCtor E src rs names so whnf marked depth row t c := by
  unfold readCtor at h
  obtain ⟨body, visit, h⟩ := bind_ok.mp h
  unfold readBody at h
  split at h
  · next ds result peeled =>
    simp only at h
    split at h
    · next valid =>
      obtain ⟨fs, fields, out⟩ := bind_ok.mp h
      cases pure_ok.mp out
      obtain ⟨length, rfl⟩ := peelForall_sound peeled
      obtain ⟨eq, atPos⟩ := readFields_sound fields
      have count : fs.length = ds.length := by simpa using congrArg List.length eq
      refine ⟨rfl, rfl, count.trans length, ?_, valid.1, valid.2.1, ?_⟩
      · simp only [ctorBody, eq, count]
        exact visit.trans (congrArg (fun x => Except.ok (forallTel ds x)) valid.2.2)
      · simpa using atPos
    · cases h
  · cases h

/-- All the metadata of the type former is kept. Only the constructor
telescopes are visited, and the resulting declaration is ordinary. -/
structure Written (E : Env) (src : InductDecl) (rs : List Request)
    (names : List Name) (so : Block.SortOracle)
    (whnf : List Expr → Expr → Check.Res Expr) (marked : Bool) (depth : Nat) (row : Row)
    (t : InductiveType) : Prop where
  name : t.name = row.name
  type : t.type = row.type
  indices : t.indices = row.indices
  level : t.level = row.level
  ordinary : t.container = none
  constructors : List.Forall₂ (WrittenCtor E src rs names so whnf marked depth row) row.ctors t.ctors

theorem readRow_sound {t : InductiveType}
    (h : readRow E src rs names so whnf marked depth row = .ok t) :
    Written E src rs names so whnf marked depth row t := by
  obtain ⟨cs, hm, out⟩ := bind_ok.mp h
  cases pure_ok.mp out
  exact ⟨rfl, rfl, rfl, rfl, rfl, (mapM_ok.mp hm).imp fun _ _ h' => readCtor_sound h'⟩

theorem Written.names_eq {t : InductiveType} (h : Written E src rs names so whnf marked depth row t) :
    t.ctors.map Constructor.name = row.ctors.map Telescope.name :=
  (aligned_maps h.constructors fun _ _ c => c.name.symm).symm

end Mettapedia.Languages.Lean.Spec.Nested
