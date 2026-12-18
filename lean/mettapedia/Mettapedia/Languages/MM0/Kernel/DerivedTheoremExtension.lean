module

public import Mettapedia.Languages.MM0.Kernel.SubstitutionStability
public import Mettapedia.Languages.MM0.Kernel.ProofSharing
public import Mettapedia.Languages.MM0.Kernel.ContextExtension

/-!
# Conservative extension by independently derived MM0 theorem schemas

A new theorem schema is justified in its own formal context and under its
retained hypotheses. At each use, admissible substitution transports that
derivation and cut supplies the instantiated hypotheses. A successful closed
instance is not a substitute for this schematic justification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Kernel

/-- Eliminate added theorem schemas by admissible instantiation and cut. -/
theorem Derives.replaceTheorems {signature : TermSignature} {definitions : Definition.Signature}
    {base extended : TheoremSignature}
    (justified : ∀ index declaration, extended index = some declaration →
      base index = some declaration ∨
        Derives signature definitions base declaration.arguments declaration.hypotheses declaration.conclusion)
    {context : Context} {hypotheses : List Preterm} {expression : Preterm}
    (derived : Derives signature definitions extended context hypotheses expression) :
    Derives signature definitions base context hypotheses expression := by
  induction derived using Derives.rec
      (motive_2 := fun expressions _ => DerivesList signature definitions base context hypotheses expressions) with
  | hypothesis member => exact .hypothesis member
  | @theoremApp index declaration arguments instance_ known instantiated children ih =>
      rcases justified index declaration known with primitive | derivedSchema
      · exact .theoremApp primitive instantiated ih
      · have moved := instantiated.admissible.derives instantiated.hypotheses derivedSchema instantiated.conclusion
        exact moved.replaceHypotheses ((derivesList_iff _ _ _ _ _ _).mp ih)
  | conversion converted child ih => exact .conversion converted ih
  | nil => exact .nil
  | cons head tail ihHead ihTail => exact .cons ihHead ihTail

namespace TheoremSignature

def extend (base : TheoremSignature) (index : Nat) (declaration : TheoremDecl) : TheoremSignature :=
  fun queried => if queried = index then some declaration else base queried

theorem extend_conservative {signature : TermSignature} {definitions : Definition.Signature}
    {base : TheoremSignature} {index : Nat} {declaration : TheoremDecl}
    (schema : Derives signature definitions base declaration.arguments declaration.hypotheses declaration.conclusion)
    {context : Context} {hypotheses : List Preterm} {expression : Preterm}
    (derived : Derives signature definitions (extend base index declaration) context hypotheses expression) :
    Derives signature definitions base context hypotheses expression := by
  apply derived.replaceTheorems
  intro queried payload known
  by_cases same : queried = index
  · subst queried
    have equal : declaration = payload := by simpa [extend] using known
    subst payload
    exact Or.inr schema
  · exact Or.inl (by simpa [extend, same] using known)

theorem extend_preserves {signature : TermSignature} {definitions : Definition.Signature}
    {base : TheoremSignature} {index : Nat} (fresh : base index = none) (declaration : TheoremDecl)
    {context : Context} {hypotheses : List Preterm} {expression : Preterm}
    (derived : Derives signature definitions base context hypotheses expression) :
    Derives signature definitions (extend base index declaration) context hypotheses expression := by
  apply derived.extendSignatures (fun _ _ known => known) (fun _ _ known => known)
  intro queried payload known
  have different : queried ≠ index := by
    intro same
    subst queried
    rw [fresh] at known
    cases known
  simpa [extend, different] using known

theorem extend_iff {signature : TermSignature} {definitions : Definition.Signature}
    {base : TheoremSignature} {index : Nat} {declaration : TheoremDecl}
    (fresh : base index = none)
    (schema : Derives signature definitions base declaration.arguments declaration.hypotheses declaration.conclusion)
    (context : Context) (hypotheses : List Preterm) (expression : Preterm) :
    Derives signature definitions (extend base index declaration) context hypotheses expression ↔
      Derives signature definitions base context hypotheses expression :=
  ⟨extend_conservative schema, extend_preserves fresh declaration⟩

end TheoremSignature

/-! ## Conservative elimination of derived theorem schemas proved with local dummies -/

/-- Every regular binder's dependency set refers only to positions within the context. -/
def Context.DepsBelow (context : Context) : Prop :=
  ∀ {i sort : Nat} {deps : Finset Nat},
    context[i]? = some (.regular sort deps) → ∀ d ∈ deps, d < context.length

theorem Context.DepsBelow.append_bounds {context : Context} (h : context.DepsBelow)
    (dummies : List Nat) : (context ++ dummies.map Binder.bound).DepsBelow := by
  intro i sort deps hget d hd
  by_cases hi : i < context.length
  · rw [List.getElem?_append_left hi] at hget
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le (h hget d hd) (Nat.le_add_right _ _)
  · rw [List.getElem?_append_right (Nat.not_lt.mp hi), List.getElem?_map] at hget
    cases hds : dummies[i - context.length]? with
    | none => simp [hds] at hget
    | some s => simp [hds] at hget

private theorem supports_lt_length {context : Context} (hdeps : context.DepsBelow)
    {expression : Preterm} {support : Finset Nat}
    (supported : Preterm.Supports context expression support) :
    ∀ v ∈ support, v < context.length := by
  induction supported with
  | bound known =>
      intro v hv
      have hEq : v = _ := Finset.mem_singleton.mp hv
      subst hEq
      exact (List.getElem?_eq_some_iff.mp known).1
  | regular known =>
      intro v hv
      exact hdeps known v hv
  | term =>
      intro v hv
      cases hv
  | app _ _ ihf iha =>
      intro v hv
      rcases Finset.mem_union.mp hv with hf | ha
      · exact ihf v hf
      · exact iha v ha

private theorem not_hasVar_appended_bound {context : Context} (hdeps : context.DepsBelow)
    {expression : Preterm} {support : Finset Nat}
    (supported : Preterm.Supports context expression support)
    (dummies : List Nat) (offset : Nat) :
    ¬ Preterm.HasVar (context ++ dummies.map Binder.bound) (context.length + offset) expression := by
  intro hvar
  have hEarlier := (supported.hasVar_append_iff (dummies.map Binder.bound) (context.length + offset)).mp hvar
  have hMem := (supported.mem_iff_hasVar (context.length + offset)).mpr hEarlier
  have hLt := supports_lt_length hdeps supported _ hMem
  omega

private def dummyFreshVars (base : Nat) : List Nat → List Preterm
  | [] => []
  | _ :: rest => Preterm.var base :: dummyFreshVars (base + 1) rest

private theorem dummyFreshVars_length (base : Nat) (dummies : List Nat) :
    (dummyFreshVars base dummies).length = dummies.length := by
  induction dummies generalizing base with
  | nil => rfl
  | cons _ rest ih => simp [dummyFreshVars, ih]

private theorem dummyFreshVars_getElem? (base : Nat) (dummies : List Nat) (j : Nat) :
    (dummyFreshVars base dummies)[j]? = if j < dummies.length then some (.var (base + j)) else none := by
  induction dummies generalizing base j with
  | nil => simp [dummyFreshVars]
  | cons _ rest ih =>
      cases j with
      | zero => simp [dummyFreshVars]
      | succ j =>
          simp only [dummyFreshVars, List.getElem?_cons_succ, List.length_cons,
            Nat.succ_lt_succ_iff, ih]
          split <;> simp [Nat.add_assoc, Nat.add_comm 1 j]

private theorem fitsBinder_appended_dummies {signature : TermSignature} {target : Context}
    (prefixDummies : List Nat) (dummies : List Nat) :
    List.Forall₂ (Preterm.FitsBinder signature (target ++ (prefixDummies ++ dummies).map Binder.bound))
      (dummyFreshVars (target.length + prefixDummies.length) dummies)
      (dummies.map Binder.bound) := by
  induction dummies generalizing prefixDummies with
  | nil => exact .nil
  | cons s rest ih =>
      simp only [dummyFreshVars, List.map_cons]
      refine .cons ?_ ?_
      · refine Preterm.FitsBinder.bound ?_
        have hpos : (target ++ (prefixDummies ++ s :: rest).map Binder.bound)[target.length + prefixDummies.length]? =
            some (.bound s) := by
          rw [List.getElem?_append_right (Nat.le_add_right _ _)]
          simp [Nat.add_sub_cancel_left]
        exact hpos
      · have hEq : prefixDummies ++ s :: rest = (prefixDummies ++ [s]) ++ rest := by simp
        have hLen : target.length + prefixDummies.length + 1 =
            target.length + (prefixDummies ++ [s]).length := by simp [Nat.add_assoc]
        rw [hEq, hLen]
        exact ih (prefixDummies ++ [s])

private theorem mem_zipIdx_offset {α : Type} {l : List α} {k : Nat} {p : α × Nat}
    (h : p ∈ l.zipIdx k) :
    ∃ j, j < l.length ∧ p.2 = k + j ∧ l[j]? = some p.1 := by
  induction l generalizing k with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.zipIdx_cons, List.mem_cons] at h
      rcases h with rfl | hrest
      · exact ⟨0, by simp, by simp, rfl⟩
      · obtain ⟨j, hj, hp2, hget⟩ := ih hrest
        exact ⟨j + 1, by simp; omega, by omega, by simpa using hget⟩

private theorem forall₂_append_of {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

private theorem getElem?_zip_eq {α β : Type} (l₁ : List α) (l₂ : List β) (j : Nat) :
    (l₁.zip l₂)[j]? = Option.bind l₁[j]? fun a => Option.map (fun b => (a, b)) l₂[j]? := by
  induction l₁ generalizing l₂ j with
  | nil => simp
  | cons a as ih =>
      cases l₂ with
      | nil => simp
      | cons b bs =>
          cases j with
          | zero => rfl
          | succ j => simpa using ih bs j

private theorem admissible_append_dummies {signature : TermSignature}
    {formal target : Context} {arguments : List Preterm} {dummies : List Nat}
    (hdeps : target.DepsBelow)
    (admitted : Substitution.Admissible signature formal target arguments) :
    Substitution.Admissible signature
      (formal ++ dummies.map Binder.bound)
      (target ++ dummies.map Binder.bound)
      (arguments ++ dummyFreshVars target.length dummies) := by
  let target' := target ++ dummies.map Binder.bound
  let fresh := dummyFreshVars target.length dummies
  have hArgLen : arguments.length = formal.length := admitted.length_eq
  have hTyped : List.Forall₂ (Preterm.FitsBinder signature target')
      (arguments ++ fresh) (formal ++ dummies.map Binder.bound) := by
    refine forall₂_append_of (Substitution.arguments_weakenContext admitted.typed (dummies.map Binder.bound)) ?_
    simpa [target', fresh] using fitsBinder_appended_dummies (signature := signature) (target := target) [] dummies
  refine ⟨hTyped, ?_⟩
  intro entry hEntry sort image hEntryEq other hOther hNotDep
  have hZipEq : (formal ++ dummies.map Binder.bound).zip (arguments ++ fresh) =
      formal.zip arguments ++ (dummies.map Binder.bound).zip fresh :=
    List.zip_append hArgLen.symm
  have hEntriesEq : Substitution.entries (formal ++ dummies.map Binder.bound) (arguments ++ fresh) =
      Substitution.entries formal arguments ++
        ((dummies.map Binder.bound).zip fresh).zipIdx formal.length := by
    unfold Substitution.entries
    rw [hZipEq, List.zipIdx_append]
    simp [List.length_zip, hArgLen]
  rw [hEntriesEq] at hEntry hOther
  have hZipLen : ((dummies.map Binder.bound).zip fresh).length = dummies.length := by
    simp [fresh, dummyFreshVars_length]
  rcases List.mem_append.mp hEntry with hE1 | hE2
  · rcases List.mem_append.mp hOther with hO1 | hO2
    · exact (admitted.weakenContext (dummies.map Binder.bound)).independent entry hE1 sort image hEntryEq other hO1 hNotDep
    · have hFitE : Preterm.FitsBinder signature target (.var image) (.bound sort) := by
        have hPair := List.fst_mem_of_mem_zipIdx hE1
        rw [hEntryEq] at hPair
        exact List.forall₂_zip admitted.typed.flip hPair
      have hImgLt : image < target.length := by
        cases hFitE with
        | bound hlk => exact (List.getElem?_eq_some_iff.mp hlk).1
      obtain ⟨j, hjLt, _, hOtherGet⟩ := mem_zipIdx_offset hO2
      have hjD : j < dummies.length := by omega
      have hZipGet : ((dummies.map Binder.bound).zip fresh)[j]? =
          some (.bound dummies[j], .var (target.length + j)) := by
        simp [fresh, getElem?_zip_eq, dummyFreshVars_getElem?, hjD]
      have hOther1 : other.1 = (.bound dummies[j], .var (target.length + j)) :=
        Option.some.inj (hOtherGet.symm.trans hZipGet)
      rw [hOther1]
      intro hVar
      have hAt : target'[target.length + j]? = some (.bound dummies[j]) := by
        simp only [target']
        rw [List.getElem?_append_right (Nat.le_add_right _ _), List.getElem?_map,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem hjD]
        rfl
      rcases (Preterm.hasVar_var_iff target' image (target.length + j)).mp hVar with
        ⟨_, _, hEq⟩ | ⟨_, _, hReg, _⟩
      · omega
      · rw [hAt] at hReg; cases hReg
  · obtain ⟨j1, hj1Lt, hE2Pos, hEGet0⟩ := mem_zipIdx_offset hE2
    have hj1D : j1 < dummies.length := by omega
    have hEGet : ((dummies.map Binder.bound).zip fresh)[j1]? =
        some (.bound dummies[j1], .var (target.length + j1)) := by
      simp [fresh, getElem?_zip_eq, dummyFreshVars_getElem?, hj1D]
    have hE1Val : entry.1 = (.bound dummies[j1], .var (target.length + j1)) :=
      Option.some.inj (hEGet0.symm.trans hEGet)
    have hImgEq : image = target.length + j1 := by
      rw [hE1Val] at hEntryEq
      have h := Prod.mk.inj hEntryEq
      exact Preterm.var.inj h.2.symm
    rw [hImgEq]
    rcases List.mem_append.mp hOther with hO1 | hO2
    · obtain ⟨sup, hSup⟩ := Substitution.typed_entry_support admitted.typed other hO1
      exact not_hasVar_appended_bound hdeps hSup dummies j1
    · obtain ⟨j2, hj2Lt, hO2Pos, hOGet0⟩ := mem_zipIdx_offset hO2
      have hj2D : j2 < dummies.length := by omega
      have hOGet : ((dummies.map Binder.bound).zip fresh)[j2]? =
          some (.bound dummies[j2], .var (target.length + j2)) := by
        simp [fresh, getElem?_zip_eq, dummyFreshVars_getElem?, hj2D]
      have hO1Val : other.1 = (.bound dummies[j2], .var (target.length + j2)) :=
        Option.some.inj (hOGet0.symm.trans hOGet)
      have hNeJ : j1 ≠ j2 := by
        intro hEq
        apply hNotDep
        rw [hO1Val, hO2Pos, hE2Pos, hEq]
        rfl
      rw [hO1Val]
      intro hVar
      have hAt : target'[target.length + j2]? = some (.bound dummies[j2]) := by
        simp only [target']
        rw [List.getElem?_append_right (Nat.le_add_right _ _), List.getElem?_map,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj2D]
        rfl
      rcases (Preterm.hasVar_var_iff target' (target.length + j1) (target.length + j2)).mp hVar with
        ⟨_, _, hEq⟩ | ⟨_, _, hReg, _⟩
      · omega
      · rw [hAt] at hReg; cases hReg

private theorem substitutes_append_of_varsBelow {args tail : List Preterm} {source result : Preterm}
    (hBelow : Preterm.VarsBelow args.length source)
    (hSub : Preterm.Substitutes (Substitution.ofList args) source result) :
    Preterm.Substitutes (Substitution.ofList (args ++ tail)) source result := by
  apply Preterm.substitute_sound
  rw [← hSub.eval]
  apply Preterm.substitute_congr
  intro index hOcc
  have hLt := hBelow.occurs_lt hOcc
  simp [Substitution.ofList, List.getElem?_append_left hLt]

private theorem derives_weakenContext {signature : TermSignature} {definitions : Definition.Signature}
    {theorems : TheoremSignature} {context : Context} {hypotheses : List Preterm}
    {expression : Preterm}
    (derived : Derives signature definitions theorems context hypotheses expression)
    (extra : Context) :
    Derives signature definitions theorems (context ++ extra) hypotheses expression := by
  obtain ⟨w, hw⟩ := derived.certificate_exists
  exact (hw.weakenContext extra).derives

private theorem derivesList_weakenContext {signature : TermSignature} {definitions : Definition.Signature}
    {theorems : TheoremSignature} {context : Context} {hypotheses expressions : List Preterm}
    (derived : DerivesList signature definitions theorems context hypotheses expressions)
    (extra : Context) :
    DerivesList signature definitions theorems (context ++ extra) hypotheses expressions :=
  (derivesList_iff _ _ _ _ _ _).mpr fun e he =>
    derives_weakenContext ((derivesList_iff _ _ _ _ _ _).mp derived e he) extra

private theorem converts_weakenContext {signature : TermSignature} {definitions : Definition.Signature}
    {context : Context} {left right : Preterm} {sort : Nat}
    (converted : Converts signature definitions context left right sort)
    (extra : Context) :
    Converts signature definitions (context ++ extra) left right sort := by
  obtain ⟨w, hw⟩ := converted.certificate_exists
  exact (hw.weakenContext extra).derives

/-- Eliminate added theorem schemas that were each proved using their own local dummy variables,
accumulating only allowed dummy sorts onto the ambient context. -/
theorem Derives.replaceTheoremsWithDummies
    {signature : TermSignature} {definitions : Definition.Signature}
    {base extended : TheoremSignature} {P : Nat → Prop}
    (justified : ∀ index declaration, extended index = some declaration →
      base index = some declaration ∨
        (∃ dummies : List Nat,
          (∀ s ∈ dummies, P s) ∧
          (∀ h ∈ declaration.hypotheses, Preterm.VarsBelow declaration.arguments.length h) ∧
          Preterm.VarsBelow declaration.arguments.length declaration.conclusion ∧
          Derives signature definitions base
            (declaration.arguments ++ dummies.map Binder.bound)
            declaration.hypotheses declaration.conclusion))
    {context : Context} (hdeps : context.DepsBelow)
    {hypotheses : List Preterm} {expression : Preterm}
    (derived : Derives signature definitions extended context hypotheses expression) :
    ∃ extra : List Nat,
      (∀ s ∈ extra, P s) ∧
      Derives signature definitions base (context ++ extra.map Binder.bound) hypotheses expression := by
  have hAcc : ∀ acc : List Nat,
      ∃ more : List Nat,
        (∀ s ∈ more, P s) ∧
        Derives signature definitions base (context ++ (acc ++ more).map Binder.bound) hypotheses expression := by
    refine Derives.rec
      (motive_1 := fun expr _ =>
        ∀ acc : List Nat,
          ∃ more : List Nat,
            (∀ s ∈ more, P s) ∧
            Derives signature definitions base (context ++ (acc ++ more).map Binder.bound) hypotheses expr)
      (motive_2 := fun exprs _ =>
        ∀ acc : List Nat,
          ∃ more : List Nat,
            (∀ s ∈ more, P s) ∧
            DerivesList signature definitions base (context ++ (acc ++ more).map Binder.bound) hypotheses exprs)
      ?_ ?_ ?_ ?_ ?_ derived
    · intro e member acc
      exact ⟨[], by simp, .hypothesis member⟩
    · intro index declaration arguments instance_ known instantiated children ih acc
      obtain ⟨m1, hPm1, dChildren⟩ := ih acc
      rcases justified index declaration known with primitive | ⟨ds, hPds, hHypsBelow, hConclBelow, dSchema⟩
      · refine ⟨m1, hPm1, .theoremApp primitive (instantiated.weakenContext ((acc ++ m1).map Binder.bound)) dChildren⟩
      · let target := context ++ (acc ++ m1).map Binder.bound
        have hTargetDeps : target.DepsBelow := hdeps.append_bounds (acc ++ m1)
        have hInstTarget := instantiated.weakenContext ((acc ++ m1).map Binder.bound)
        have hAdmExt := admissible_append_dummies (dummies := ds) hTargetDeps hInstTarget.admissible
        have hArgLen : arguments.length = declaration.arguments.length := hInstTarget.admissible.length_eq
        have hHypsMoved : List.Forall₂
            (Preterm.Substitutes (Substitution.ofList (arguments ++ dummyFreshVars target.length ds)))
            declaration.hypotheses instance_.hypotheses := by
          have hStep : ∀ {hs hs' : List Preterm},
              (∀ h ∈ hs, Preterm.VarsBelow arguments.length h) →
              List.Forall₂ (Preterm.Substitutes (Substitution.ofList arguments)) hs hs' →
              List.Forall₂
                (Preterm.Substitutes (Substitution.ofList (arguments ++ dummyFreshVars target.length ds)))
                hs hs' := by
            intro hs hs' hB hF
            induction hF with
            | nil => exact .nil
            | cons hHead _ ihF =>
                exact .cons
                  (substitutes_append_of_varsBelow (hB _ List.mem_cons_self) hHead)
                  (ihF fun h hm => hB h (List.mem_cons_of_mem _ hm))
          exact hStep (fun h hm => hArgLen ▸ hHypsBelow h hm) hInstTarget.hypotheses
        have hConclMoved :
            Preterm.Substitutes (Substitution.ofList (arguments ++ dummyFreshVars target.length ds))
              declaration.conclusion instance_.conclusion :=
          substitutes_append_of_varsBelow (hArgLen ▸ hConclBelow) hInstTarget.conclusion
        have hMoved := hAdmExt.derives hHypsMoved dSchema hConclMoved
        have hChildrenW := derivesList_weakenContext dChildren (ds.map Binder.bound)
        have hCut := hMoved.replaceHypotheses ((derivesList_iff _ _ _ _ _ _).mp hChildrenW)
        refine ⟨m1 ++ ds, ?_, ?_⟩
        · intro s hs
          rcases List.mem_append.mp hs with h1 | h2
          · exact hPm1 s h1
          · exact hPds s h2
        · simpa [target, List.append_assoc, List.map_append] using hCut
    · intro left right sort converted child ih acc
      obtain ⟨m, hPm, dChild⟩ := ih acc
      exact ⟨m, hPm, .conversion (converts_weakenContext converted ((acc ++ m).map Binder.bound)) dChild⟩
    · intro acc
      exact ⟨[], by simp, .nil⟩
    · intro head tail _ _ ihHead ihTail acc
      obtain ⟨m1, hPm1, dHead⟩ := ihHead acc
      obtain ⟨m2, hPm2, dTail⟩ := ihTail (acc ++ m1)
      have dHeadW := derives_weakenContext dHead (m2.map Binder.bound)
      refine ⟨m1 ++ m2, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with h1 | h2
        · exact hPm1 s h1
        · exact hPm2 s h2
      · refine .cons ?_ ?_
        · simpa [List.append_assoc, List.map_append] using dHeadW
        · simpa [List.append_assoc, List.map_append] using dTail
  simpa using hAcc []

end Mettapedia.Languages.MM0.Kernel
