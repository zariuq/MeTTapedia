module

public import Mettapedia.Languages.Megalodon.ComparisonTextSound

/-!
# The comparison derived from the module obeys the laws

The program emitted for Megalodon's conversion relies on some laws of the comparison it carries out (`Laws`). The comparison
derived from `MegalodonConversion.module` obeys them (`laws_of_reads`): for every theory that is read as the module is
(`AuthoredConversion.Reads`), whose definitions define each name once.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ComparisonText

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars instantiateBVar instantiateBVarAt)
open Mettapedia.GSLT.Control.Comparison (Frame End Language)
open Mettapedia.GSLT.Control.LocalStrategy (Item Word)
open Mettapedia.GSLT.Compilation
open EvaluationComparison (Key Theory)
open AuthoredConversion (appKey typeAppKey Reads)

variable {S : Theory}

/-! ## What fires -/

/-- Nothing fires at a constructor that is no application. -/
theorem roots_constructor (reads : Reads S) {c : String} (other : c ≠ "App" ∧ c ≠ "TypeApp") (ts : List Pattern) :
    S.program.interface.roots (.apply c ts) = [] := by
  rw [reads.roots]
  simp [Reads.fired, AuthoredConversion.betaLeft, AuthoredConversion.typeBetaLeft, matchPattern, other.1.symm, other.2.symm]

theorem roots_bound (reads : Reads S) (i : ℕ) : S.program.interface.roots (.bvar i) = [] := by
  rw [reads.roots]
  simp [Reads.fired, AuthoredConversion.betaLeft, AuthoredConversion.typeBetaLeft, matchPattern]

theorem roots_free (reads : Reads S) (x : String) : S.program.interface.roots (.fvar x) = [] := by
  rw [reads.roots]
  simp [Reads.fired, AuthoredConversion.betaLeft, AuthoredConversion.typeBetaLeft, matchPattern]

/-- What is at the root of an application of a value to a term. -/
theorem roots_applied (reads : Reads S) (v : Val) (x : Pattern) :
    ((S.program.interface.roots (.apply "App" [v.term, x])).head?.map Prod.snd) =
      match v with
      | .lam _ b => some (instantiateBVar x b)
      | _ => none := by
  rw [reads.roots]
  cases v <;>
    simp [Reads.fired, AuthoredConversion.betaLeft, AuthoredConversion.typeBetaLeft, AuthoredConversion.betaRight, Val.term,
      matchPattern, matchArgs, mergeBindings, captureSitesOf, applyBindingsScoped, captureDepth, captureDepthList,
      Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]

/-- What is at the root of an application of a value to a type. -/
theorem roots_typeApplied (reads : Reads S) (v : Val) (a : Pattern) :
    ((S.program.interface.roots (.apply "TypeApp" [v.term, a])).head?.map Prod.snd) =
      match v with
      | .typeLam b => some (instantiateBVar a b)
      | _ => none := by
  rw [reads.roots]
  cases v <;>
    simp [Reads.fired, AuthoredConversion.betaLeft, AuthoredConversion.typeBetaLeft, AuthoredConversion.betaRight, Val.term,
      matchPattern, matchArgs, mergeBindings, captureSitesOf, applyBindingsScoped, captureDepth, captureDepthList,
      Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]

/-! ## How an evaluation moves -/

/-- A value has nothing to evaluate. -/
theorem move_value (reads : Reads S) (v : Val) (fs : List (Frame Pattern Key)) : S.move v.term fs = S.back v.term fs := by
  have finished : S.offer v.term (S.program.interface.word S.mode v.term) = .finished := by
    have word : S.program.interface.word S.mode v.term = [.root] := by cases v <;> exact reads.word rfl _
    have none : S.program.interface.roots v.term = [] := by cases v <;> exact roots_constructor reads (by simp) _
    rw [word, Reads.offer_root, none]
    rfl
  have accepted : S.program.interface.accepts S.mode v.term = true := by
    cases v <;> exact reads.accepts_value (by simp) _
  simp only [Theory.move, finished, accepted, ite_true]

theorem back_value (reads : Reads S) (v : Val) : S.back v.term [] = .inr (.value v.key v.parts) := by
  cases v with
  | lam a b =>
    have fields : S.fields "Lam" = [.fixed, .body] :=
      reads.fields_eq (fs := [("domain", .fixed), ("body", .body)]) (by simp [AuthoredConversion.constructors])
    simp [Theory.back, Val.term, Val.key, Val.parts, fields, EvaluationComparison.split]
  | typeLam b =>
    have fields : S.fields "TypeLam" = [.body] :=
      reads.fields_eq (fs := [("body", .body)]) (by simp [AuthoredConversion.constructors])
    simp [Theory.back, Val.term, Val.key, Val.parts, fields, EvaluationComparison.split]
  | imp p q =>
    have fields : S.fields "Imp" = [.term, .term] :=
      reads.fields_eq (fs := [("left", .term), ("right", .term)]) (by simp [AuthoredConversion.constructors])
    simp [Theory.back, Val.term, Val.key, Val.parts, fields, EvaluationComparison.split]
  | all a b =>
    have fields : S.fields "All" = [.fixed, .body] :=
      reads.fields_eq (fs := [("domain", .fixed), ("body", .body)]) (by simp [AuthoredConversion.constructors])
    simp [Theory.back, Val.term, Val.key, Val.parts, fields, EvaluationComparison.split]
  | typeAll b =>
    have fields : S.fields "TypeAll" = [.body] :=
      reads.fields_eq (fs := [("body", .body)]) (by simp [AuthoredConversion.constructors])
    simp [Theory.back, Val.term, Val.key, Val.parts, fields, EvaluationComparison.split]

theorem back_app (reads : Reads S) (v : Val) (x : Pattern) (fs : List (Frame Pattern Key)) :
    S.back v.term ((appKey, [x]) :: fs) =
      match v with
      | .lam _ b => .inl (instantiateBVar x b, fs)
      | _ => .inr (.stuck v.term ((appKey, [x]) :: fs)) := by
  simp only [Theory.back, AuthoredConversion.fill_app, show appKey.hole = some (0, [Item.root]) from rfl, Option.elim_some,
    Reads.offer_root, roots_applied reads, reads.accepts_other (c := "App") (by simp), Bool.false_eq_true, ite_false]
  cases v <;> simp

theorem back_typeApp (reads : Reads S) (v : Val) (a : Pattern) (fs : List (Frame Pattern Key)) :
    S.back v.term ((typeAppKey a, []) :: fs) =
      match v with
      | .typeLam b => .inl (instantiateBVar a b, fs)
      | _ => .inr (.stuck v.term ((typeAppKey a, []) :: fs)) := by
  simp only [Theory.back, AuthoredConversion.fill_typeApp, show (typeAppKey a).hole = some (0, [Item.root]) from rfl,
    Option.elim_some, Reads.offer_root, roots_typeApplied reads, reads.accepts_other (c := "TypeApp") (by simp),
    Bool.false_eq_true, ite_false]
  cases v <;> simp

/-- A term with nothing to evaluate that is no value is a head. -/
theorem move_stuck (_reads : Reads S) {t : Pattern} (word : S.program.interface.word S.mode t = [.root])
    (none : S.program.interface.roots t = []) (refused : S.program.interface.accepts S.mode t = false)
    (fs : List (Frame Pattern Key)) : S.move t fs = .inr (.stuck t fs) := by
  simp [Theory.move, word, Reads.offer_root, none, refused]

/-! ## The laws -/

/-- The definitions of a theory, as atoms of its relation. -/
def atomsOf (definitions : List (ℕ × Pattern × Pattern)) : List (ℕ × List Pattern) :=
  definitions.map fun d => (d.1, [d.2.1, d.2.2])

/-- **What waits at a name** is its definition. -/
theorem waiting_named (reads : Reads S) {definitions : List (ℕ × Pattern × Pattern)}
    (atoms : S.atoms "defined" = atomsOf definitions) (ts : List Pattern) : S.waiting (.apply "Named" ts) =
      (definitions.find? fun d => [d.2.1] = ts).map fun d => (d.1, d.2.2) := by
  have found : (atomsOf definitions).findSome? (Theory.entry? ts) =
      (definitions.find? fun d => [d.2.1] = ts).map fun d => (d.1, d.2.2) := by
    clear atoms
    induction definitions with
    | nil => rfl
    | cons d ds ih =>
      by_cases same : [d.2.1] = ts
      · simp [atomsOf, Theory.entry?, same]
      · simpa [atomsOf, Theory.entry?, same] using ih
  simp [Theory.waiting, reads.tables, atoms, found]

/-- **The comparison derived from the module obeys the laws**, when each name is defined once. -/
theorem laws_of_reads (reads : Reads S) {definitions : List (ℕ × Pattern × Pattern)}
    (atoms : S.atoms "defined" = atomsOf definitions) (once : (definitions.map fun d => d.2.1).Nodup) :
    Laws S.language definitions where
  app f x fs := by simp only [Theory.language, Theory.move, AuthoredConversion.offer_app reads, List.cons_append, List.nil_append]
  typeApp f a fs := by
    simp only [Theory.language, Theory.move, AuthoredConversion.offer_typeApp reads, List.cons_append, List.nil_append]
  value v := (move_value reads v []).trans (back_value reads v)
  beta a b x fs := (move_value reads (.lam a b) _).trans (back_app reads (.lam a b) x fs)
  typeBeta b a fs := (move_value reads (.typeLam b) _).trans (back_typeApp reads (.typeLam b) a fs)
  unapplied {v} other x fs := by
    refine (move_value reads v _).trans ((back_app reads v x fs).trans ?_)
    cases v with
    | lam a b => exact absurd rfl (other a b)
    | _ => rfl
  unapplied_type {v} other a fs := by
    refine (move_value reads v _).trans ((back_typeApp reads v a fs).trans ?_)
    cases v with
    | typeLam b => exact absurd rfl (other b)
    | _ => rfl
  bound i fs := move_stuck reads rfl (roots_bound reads i) (reads.accepts_variable i) fs
  free x fs := move_stuck reads rfl (roots_free reads x)
    (by rw [reads.accepts, Mettapedia.GSLT.Control.StructuralValues.recognizes]) fs
  atomic {c} head ts fs := by
    rcases head with rfl | rfl
    · exact move_stuck reads (reads.word rfl _) (roots_constructor reads (by simp) _) (reads.accepts_other (by simp) _) fs
    · exact move_stuck reads (reads.word rfl _) (roots_constructor reads (by simp) _) (reads.accepts_other (by simp) _) fs
  plug_nil _ := rfl
  plug_cons t f fs := by cases f <;> rfl
  eta a b t := AuthoredConversion.view_lam reads a t
  typeEta b t := AuthoredConversion.view_typeLam reads t
  noView {v} other t := by
    cases v with
    | lam a b => exact absurd rfl (other.1 a b)
    | typeLam b => exact absurd rfl (other.2 b)
    | _ => exact AuthoredConversion.view_other reads (by simp [Val.key]) t
  defined {i x t} member := by
    change S.waiting (.apply "Named" [x]) = some (i, t)
    rw [waiting_named reads atoms]
    have found : definitions.find? (fun d => [d.2.1] = [x]) = some (i, x, t) := by
      clear atoms
      induction definitions with
      | nil => cases member
      | cons d ds ih =>
        simp only [List.map_cons, List.nodup_cons] at once
        rcases List.mem_cons.mp member with rfl | later
        · simp
        · have ne : d.2.1 ≠ x := fun same => once.1 (List.mem_map.mpr ⟨(i, x, t), later, same.symm⟩)
          rw [List.find?_cons_of_neg (by simpa using ne)]
          exact ih once.2 later
    rw [found]
    rfl
  folded {h} other := by
    change S.waiting h = none
    cases h with
    | apply c ts =>
      by_cases named : c = "Named"
      · subst named
        rw [waiting_named reads atoms, Option.map_eq_none_iff, List.find?_eq_none]
        intro d member
        simp only [decide_eq_true_eq]
        rintro rfl
        exact other d.2.1 rfl d.1 d.2.2 member
      · exact AuthoredConversion.waiting_other reads (Ne.symm named) ts
    | _ => rfl
  later m n := by simp only [Theory.language, reads.first, EvaluationComparison.First.yields]

end Mettapedia.Languages.Megalodon.ComparisonText
