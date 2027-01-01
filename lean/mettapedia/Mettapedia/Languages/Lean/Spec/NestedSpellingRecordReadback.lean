module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordNaturality

/-!
# Exact comparison of a public recursor

A recursor is compared at its signature and at each ordered right
side. Erasure is necessary but can lose information. The second test
below records just what is left in the alpha classes after erasure.
An explicit discrepancy identifies a differing header, type, count
or clause, including a change confined to one right side.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

def decorations (x : Term) := x.alpha.marks

theorem term_exact {x y : Term} :
    x.alpha = y.alpha ↔ x.erase = y.erase ∧ decorations x = decorations y := Term.alpha_iff

private theorem both_maps {A B C : Type} {f : A → B} {g : A → C}
    (separate : ∀ x y, f x = f y → g x = g y → x = y)
    {xs ys : List A} (first : xs.map f = ys.map f) (second : xs.map g = ys.map g) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj first
      obtain ⟨c,d⟩ := List.cons.inj second
      rw [separate _ _ a c,ih b d]

theorem Clause.ext (x y : Clause Term) (plain : x.erase = y.erase)
    (marks : x.rhs.marks = y.rhs.marks) : x = y := by
  obtain ⟨n,k,t⟩ := x
  obtain ⟨m,l,u⟩ := y
  obtain ⟨rfl,rfl,same⟩ := RecRule.mk.inj plain
  exact congrArg (Clause.mk n k) (Term.ext same marks)

def Public.trace (r : Public Term) := (r.signature.marks,r.rules.map (fun x => x.rhs.marks))

theorem Public.ext {r s : Public Term} (plain : r.erase = s.erase) (marks : r.trace = s.trace) :
    r = s := by
  obtain ⟨⟨n,u,f,p,i,m,k,a,b⟩,t,xs⟩ := r
  obtain ⟨⟨n',u',f',p',i',m',k',a',b'⟩,t',ys⟩ := s
  obtain ⟨rfl,rfl,sig,rfl,rfl,rfl,rfl,rfl,cs,rfl,rfl⟩ := ConstInfo.recInfo.inj plain
  obtain ⟨ty,parts⟩ := Prod.mk.inj marks
  have one : t = t' := Term.ext sig ty
  have two : xs = ys := both_maps (g := fun r => r.rhs.marks) Clause.ext cs parts
  cases one
  cases two
  rfl

theorem Public.alpha_erase (r : Public Term) :
    (r.map Term.alpha).erase = r.erase := by
  simp [Public.erase,Public.map,Clause.map,Clause.erase,Function.comp_def,Term.alpha_erase]
  rfl

/-- Comparison is independent of the release that discovered the
rows. The supplied terms have already been read in their own medium. -/
def check (expected supplied : Public Term) : Bool :=
  decide (expected.map Term.alpha = supplied.map Term.alpha)

variable {r s : Public Term}

theorem check_iff : check r s ↔ r.erase = s.erase ∧
    (r.map Term.alpha).trace = (s.map Term.alpha).trace := by
  rw [check,decide_eq_true_eq]
  constructor
  · intro yes
    exact ⟨by rw [← r.alpha_erase,yes,s.alpha_erase],congrArg Public.trace yes⟩
  · rintro ⟨plain,marks⟩
    exact Public.ext (by rw [Public.alpha_erase,Public.alpha_erase,plain]) marks

theorem check_parts : check r s ↔
    r.header = s.header ∧ r.signature.alpha = s.signature.alpha ∧
    r.rules.map (Clause.map Term.alpha) = s.rules.map (Clause.map Term.alpha) := by
  simp only [check,decide_eq_true_eq,Public.map,Public.mk.injEq]

def Discrepancy (r s : Public Term) : Prop :=
  r.header ≠ s.header ∨ r.signature.alpha ≠ s.signature.alpha ∨
  r.rules.length ≠ s.rules.length ∨
  ∃ (i : Nat) (x y : Clause Term),
    r.rules[i]? = some x ∧ s.rules[i]? = some y ∧
    (x.ctor ≠ y.ctor ∨ x.fields ≠ y.fields ∨ x.rhs.alpha ≠ y.rhs.alpha)

theorem refused : check r s = false ↔ Discrepancy r s := by
  rw [Bool.eq_false_iff]
  constructor
  · intro no
    apply Classical.byContradiction
    intro same
    have head : r.header = s.header :=
      Classical.byContradiction fun diff => same (.inl diff)
    have signature : r.signature.alpha = s.signature.alpha :=
      Classical.byContradiction fun diff => same (.inr (.inl diff))
    have len : r.rules.length = s.rules.length :=
      Classical.byContradiction fun diff => same (.inr (.inr (.inl diff)))
    apply no
    apply check_parts.mpr
    refine ⟨head,signature,List.ext_getElem (by simp [len]) ?_⟩
    intro i left right
    rw [List.getElem_map,List.getElem_map]
    rw [List.length_map] at left right
    have agreed : ¬ (r.rules[i].ctor ≠ s.rules[i].ctor ∨
        r.rules[i].fields ≠ s.rules[i].fields ∨ r.rules[i].rhs.alpha ≠ s.rules[i].rhs.alpha) :=
      fun diff => same (.inr (.inr (.inr ⟨i,_,_,List.getElem?_eq_getElem left,
        List.getElem?_eq_getElem right,diff⟩)))
    simp only [Clause.map,Clause.mk.injEq]
    grind
  · intro bad yes
    obtain ⟨header,sig,clauses⟩ := check_parts.mp yes
    rcases bad with bad | bad | bad | ⟨i,x,y,a,b,diff⟩
    · exact bad header
    · exact bad sig
    · exact bad (by simpa using congrArg List.length clauses)
    · have h := congrArg (fun xs => xs[i]?) clauses
      simp only [List.getElem?_map,a,b,Option.map_some,Option.some.injEq,
        Clause.map,Clause.mk.injEq] at h
      grind

theorem generation_iff (p : Plan) (ok : p.Supplied) (risk : Bool) {j : Nat} (inside : j < p.block.ntypes) :
    check (p.publicAt risk j) s ↔
      p.policy.record p.block risk j = s.erase ∧
      ((p.compareAs .v436).publicAt risk j).trace = (s.map Term.alpha).trace := by
  rw [check_iff,ok.publicAt risk inside,Term.alpha,p.compare_public]

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
