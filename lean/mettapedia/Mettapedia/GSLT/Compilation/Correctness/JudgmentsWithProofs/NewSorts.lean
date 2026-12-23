module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Retractions

/-!
# One new sort with its operations

`withSort H name` has the sorts of `H` and one more, without parameters. `further h cs new` has the operations `cs`, read
over more sorts, and the operations `new`. Everything that is written in the small vocabulary is written in the larger
one (`inside`).

The way back sends the new sort to a chosen old one (`Retraction.replacing`). If all new operations conclude the new
sort, then a closed old term of the chosen sort can stand for each of them. Such a sort and such a term exist as soon as
there is any old sort at all: the sort `a -> a` with the term `^x. x` (`identity`). `identities` puts this together.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Parametric

variable {U V : Type}

/-! ## Sort expressions without the new sort -/

namespace SortExpr

mutual
/-- The base sort `name` becomes `p`. -/
def without (name : String) (p : SortExpr V) : SortExpr V → SortExpr V
  | .param x => .param x
  | .con c args => if c = name then p else .con c (withoutArgs name p args)
  | .arrow a b => .arrow (without name p a) (without name p b)
  | .multiBinder a => .multiBinder (without name p a)
  | .collection k a => .collection k (without name p a)
termination_by structural s => s

def withoutArgs (name : String) (p : SortExpr V) : List (SortExpr V) → List (SortExpr V)
  | [] => []
  | t :: ts => without name p t :: withoutArgs name p ts
termination_by structural ts => ts
end

theorem withoutArgs_map (name : String) (p : SortExpr V) (ts : List (SortExpr V)) :
    withoutArgs name p ts = ts.map (without name p) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [withoutArgs, ih, List.map_cons]
end SortExpr

/-- The sorts of `H` and one more, without parameters. -/
def withSort (H : Sorts) (name : String) : Sorts := fun c => if c = name then some 0 else H c

variable {H : Sorts} {name : String}

theorem withSort_self : withSort H name name = some 0 := ite_eq_left rfl

theorem withSort_old {c : String} (other : c ≠ name) : withSort H name c = H c := ite_eq_right other

theorem ne_of_declared (fresh : H name = none) {c : String} {n : Nat} (old : H c = some n) : c ≠ name := by
  rintro rfl
  rw [fresh] at old
  contradiction

theorem extends_withSort (fresh : H name = none) : Extends H (withSort H name) := fun _ _ old =>
  (withSort_old (ne_of_declared fresh old)).trans old

namespace SortExpr

theorem formed_without {p : SortExpr V} {names : V → Bool} (valid : p.formed H names) {s : SortExpr V}
    (ok : s.formed (withSort H name) names) : (without name p s).formed H names := by
  induction s using structuralCases with
  | constructorCase c args ih =>
    simp only [formed, formedArgs_all, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    by_cases other : c = name
    · simpa only [without, ite_eq_left other] using valid
    · rw [withSort_old other] at ok
      simp only [without, ite_eq_right other, formed, formedArgs_all, withoutArgs_map, List.length_map, ok.1,
        beq_self_eq_true, Bool.true_and, List.all_eq_true, List.forall_mem_map]
      exact fun t mem => ih t mem (ok.2 t mem)
  | _ => simp_all [formed, without]

/-- What is written without the new sort stays, whatever is chosen for its parameters. -/
theorem without_subst (fresh : H name = none) (p : SortExpr V) (σ : U → SortExpr V) {names : U → Bool}
    {s : SortExpr U} (ok : s.formed H names) :
    without name p (s.subst σ) = s.subst fun x => without name p (σ x) := by
  induction s using structuralCases with
  | constructorCase c args ih =>
    simp only [formed, formedArgs_all, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    simp only [subst, without, substArgs_map, withoutArgs_map, ite_eq_right (ne_of_declared fresh ok.1), List.map_map,
      con.injEq, true_and]
    exact List.map_congr_left fun t mem => ih t mem (ok.2 t mem)
  | _ => simp_all [formed, subst, without]
end SortExpr

/-- **The new sort goes to an old one**, and every other sort stays what it is. -/
def Retraction.replacing (fresh : H name = none) (p : Ty H V) : Retraction (extends_withSort fresh) V where
  back s := ⟨SortExpr.without name p.expr s.expr, SortExpr.formed_without p.valid s.valid⟩
  natural s σ := Ty.ext (SortExpr.without_subst fresh p.expr (fun x => (σ x).expr) s.valid)
  param _ := rfl

theorem Retraction.back_new (fresh : H name = none) (p : Ty H V) :
    (replacing fresh p).back (.con name [] withSort_self) = p :=
  Ty.ext (ite_eq_left rfl)

/-! ## The operations -/

variable {K : Sorts} (h : Extends H K) (cs : Schemes H Constructor) (new : Schemes K Constructor)

/-- The operations `cs`, read over more sorts, and new ones. -/
abbrev further : Schemes K Constructor where
  Site := cs.Site ⊕ new.Site
  entry := Sum.elim (fun i => (cs.entry i).weaken h Constructor.map) new.entry

theorem scheme_weaken (p : CollectionSplices.Splice) :
    CollectionSplices.scheme K p = (CollectionSplices.scheme H p).weaken h Constructor.map := by
  simp only [CollectionSplices.scheme, Scheme.weaken, Constructor.map, List.map_append, List.map_replicate, List.map_cons,
    List.map_nil, Field.map, Ty.weaken_collection]
  rfl

/-- **Every old operation is one of the larger vocabulary.** -/
def inside : Inclusion h (CollectionSplices.extend cs) (CollectionSplices.extend (further h cs new)) where
  site := Sum.map Sum.inl id
  injective := Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩
  entry
    | .inl _ => rfl
    | .inr p => scheme_weaken h p

variable {h cs new} (r : Retraction h V)

/-- An operation that does not come from the small vocabulary is one of the new ones. -/
theorem Retraction.operator_new : ∀ {o : Constructor.Operator (CollectionSplices.extend (further h cs new)) V},
    r.operator (inside h cs new) o = none → ∃ e τ, o = .declared ⟨.inl (.inr e), τ⟩
  | .declared ⟨.inl (.inr e), τ⟩, _ => ⟨e, τ, rfl⟩
  | .declared ⟨.inl (.inl i), τ⟩, missing => by
      have found : ∃ i', (inside h cs new).site i' = Sum.inl (Sum.inl i) := ⟨.inl i, rfl⟩
      simp only [operator, dite_eq_left found] at missing
      contradiction
  | .declared ⟨.inr p, τ⟩, missing => by
      have found : ∃ i', (inside h cs new).site i' = Sum.inr p := ⟨.inr p, rfl⟩
      simp only [operator, dite_eq_left found] at missing
      contradiction
  | .lambda _ _, missing | .multiLambda _ _ _, missing | .substitute _ _, missing | .collection _ _ _, missing => by
      simp only [operator] at missing
      contradiction

end Mettapedia.GSLT.LanguageDef.Parametric

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms)

variable {H : Sorts} {name : String} {V : Type} {cs : Schemes H Constructor}

/-- The closed term `^x. x`. -/
def identity (B : Frame (Constructor.signature cs V)) (a : Ty H V) : Term (ParameterTerms cs B) [] (a.arrow a) :=
  .op (S := ParameterTerms cs B) (.inl ⟨.lambda a a, rfl⟩)
    (.cons (S := ParameterTerms cs B) (bs := [a]) (.var (S := ParameterTerms cs B) .zero) .nil)

/-- **When all new operations conclude the new sort, `^x. x` can stand for each of them.** -/
def identities (fresh : H name = none) (a : Ty H V) {new : Schemes (withSort H name) Constructor}
    (concludes : ∀ e, (new.entry e).body.result = .con name [] withSort_self)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) :
    Replacements (inside (extends_withSort fresh) cs new) (.replacing fresh (a.arrow a)) B := fun o missing =>
  have sort : (Retraction.replacing fresh (a.arrow a)).back o.result = a.arrow a := by
    obtain ⟨e, τ, rfl⟩ := Retraction.operator_new _ missing
    refine Eq.trans (congrArg (Retraction.replacing fresh (a.arrow a)).back ?_) (Retraction.back_new fresh _)
    exact congrArg (Ty.subst τ) (concludes e)
  Eq.mpr (congrArg (Term (ParameterTerms (CollectionSplices.extend cs) B) []) sort) (identity B a)

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
