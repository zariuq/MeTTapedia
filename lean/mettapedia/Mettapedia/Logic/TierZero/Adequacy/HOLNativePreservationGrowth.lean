module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCheck

/-! # Append-only provenance of native graph construction

A proof primitive can intern types and terms. This erased history records
those writes, including successful reuse of an old key; named syntax and
physical scopes retain their original identities.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph

inductive Interns (start : Graph) : Graph → Prop where
  | refl : Interns start start
  | typeRow (prior : Interns start g) (k : TyKey)
      (formed : g.ops.fnOp ≠ g.ops.boolOp → typeKeyOK g k = true) : Interns start (putType g k).1
  | termRow (prior : Interns start g) (n : TermNode) : Interns start (putNode g n).1

theorem Interns.trans (a : Interns g h) (b : Interns h k) : Interns g k := by
  induction b with
  | refl => exact a
  | typeRow _ k formed ih => exact ih.typeRow k formed
  | termRow _ n ih => exact ih.termRow n

theorem Interns.grows (r : Interns g h) : Extends g h := by
  induction r with
  | refl => exact .refl _
  | typeRow _ k _ ih => exact ih.trans (putType_extends _ k)
  | termRow _ n ih => exact ih.trans (putNode_extends _ n)

theorem Interns.unique (r : Interns g h) (clean : Canonical g) : Canonical h := by
  induction r with
  | refl => exact clean
  | typeRow _ k _ ih => exact ih.putType k
  | termRow _ n ih => exact ih.putNode n

/-- The actual new type row is licensed at its allocation address. -/
theorem typeKeys_put (clean : Canonical g) (old : checkTypeKeys g = true) (valid : typeKeyOK g k = true) :
    checkTypeKeys (putType g k).1 = true := by
  obtain ⟨header,prior⟩ := Bool.and_eq_true_iff.mp old
  have headOK := (Bool.and_eq_true_iff.mp header).1
  apply Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨headOK,decide_eq_true (clean.putType k).types⟩,?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  have size := List.mem_range.mp hi
  by_cases existsAlready : i < g.types.size
  · have rd := Array.getElem?_eq_getElem (xs := g.types) existsAlready
    have := List.all_eq_true.mp prior i (List.mem_range.mpr existsAlready)
    simpa [rd,(putType_extends g k).types rd,← (putType_extends g k).ops] using this
  · cases sel : g.types.findIdx? (fun x => decide (x = k)) with
    | some oldId =>
      have lo : i < g.types.size := by simpa [putType,intern,internBy,sel] using size
      exact False.elim (existsAlready lo)
    | none =>
      have lo : i < g.types.size + 1 := by simpa [putType,intern,internBy,sel] using size
      have atEnd : i = g.types.size := by omega
      subst i
      simpa [putType,intern,internBy,sel,show typeRowOK g.ops g.types.size k = typeKeyOK g k from by cases k <;> rfl] using valid

theorem Interns.typeKeys (writes : Interns g h) (clean : Canonical g) (keys : checkTypeKeys g = true) :
    checkTypeKeys h = true := by
  induction writes with
  | refl => exact keys
  | typeRow prior k formed ih =>
    have diff := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ih).1).1
    exact typeKeys_put (prior.unique clean) ih (formed (by simpa using diff))
  | termRow _ _ ih => exact ih

theorem Interns.names (r : Interns g h) : g.named = h.named := by
  induction r with
  | refl => rfl
  | typeRow _ _ _ ih | termRow _ _ ih => exact ih

theorem Extends.terms_size_le (e : Extends g h) : g.terms.size ≤ h.terms.size := by
  by_contra! less
  have found := e.terms (Array.getElem?_eq_getElem less)
  simp at found

theorem intern_mkType (ok : mkType g k = some (h,i)) : Interns g h := by
  unfold mkType at ok; split at ok
  · have eq := congrArg Prod.fst (Option.some.inj ok)
    simp only at eq
    rw [← eq]
    exact Interns.typeRow (.refl (start := g)) k (fun _ => by assumption)
  · contradiction

theorem intern_mkConst (ok : mkConst g c ty = some (h,i)) : Interns g h := by
  obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp ok
  have eq := congrArg Prod.fst (Option.some.inj p)
  simp only at eq
  rw [← eq]
  exact Interns.termRow (.refl (start := g)) ⟨.const c ty,ty,0⟩

theorem intern_mkFree (ok : mkFree g name ty = some (h,i)) : Interns g h := by
  obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp ok
  have eq := congrArg Prod.fst (Option.some.inj p)
  simp only at eq
  rw [← eq]
  exact Interns.termRow (.refl (start := g)) ⟨.free name ty,ty,0⟩

theorem intern_appCode (ok : appCode g f a = some (h,i)) : Interns g h := by
  unfold appCode at ok
  obtain ⟨fn,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨arg,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨shape,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i symbol domain codomain
  obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp rest
  have eq := congrArg Prod.fst (Option.some.inj p)
  simp only at eq
  rw [← eq]
  exact Interns.termRow (.refl (start := g)) _

theorem intern_mkApp (ok : mkApp g f a = some (h,i)) : Interns g h := by
  obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp ok
  exact intern_appCode built

theorem intern_lambdaCode (ok : lambdaCode g d b = some (h,i)) : Interns g h := by
  obtain ⟨body,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨mid,t⟩,arrow,p⟩ := Option.bind_eq_some_iff.mp rest
  have eq := congrArg Prod.fst (Option.some.inj p)
  simp only at eq
  rw [← eq]
  exact (intern_mkType arrow).termRow ⟨.lam d b,t,body.need-1⟩

theorem intern_mkEq (ok : mkEq g l r = some (out,i)) : Interns g out := by
  unfold mkEq at ok
  obtain ⟨ty,_,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,build⟩ := Option.bind_eq_some_iff.mp tail
  let gb := (boolTy g).1
  let b := (boolTy g).2
  rw [show boolTy g = (gb,b) from rfl] at build
  obtain ⟨⟨_,_⟩,a,x⟩ := Option.bind_eq_some_iff.mp build
  obtain ⟨⟨_,_⟩,c,x⟩ := Option.bind_eq_some_iff.mp x
  obtain ⟨⟨_,_⟩,d,x⟩ := Option.bind_eq_some_iff.mp x
  obtain ⟨⟨_,_⟩,f,last⟩ := Option.bind_eq_some_iff.mp x
  have base : Interns g gb := .typeRow (.refl) _ (fun different => by simp [typeKeyOK,Ne.symm different])
  exact base.trans ((intern_mkType a).trans ((intern_mkType c).trans ((intern_mkConst d).trans
    ((intern_mkApp f).trans (intern_mkApp last)))))


end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
