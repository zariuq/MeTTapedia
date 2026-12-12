module

public import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena

/-! # Declarative readback of shared HOL syntax

The local judgments below describe constructors in ordinary HOL syntax, with
no array reads and no evaluator calls. History requires each ordered premise
to denote an occurrence already present in the source prefix.
-/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight

def TypedAt (s : Scope) (t : DBTerm) (v : Value) : Prop :=
  (∃ type, t.inferType (s.map Prod.snd) = some type) ∧ v = .term s t

def Forms (pc : Nat) : Head → List Value → Value → Prop
  | .tyVar n, [], v => .ty (.var n) = v
  | .opSymbol o, [], v => .op o = v
  | .constSymbol c, [], v => .const c = v
  | .tyApp, .op o :: args, v => ∃ ts, args = ts.map Value.ty ∧ .ty (.op o ts) = v
  | .rootScope, [], v => .scope [] = v
  | .binder, [.scope s, .ty domain], v => .scope ((pc,domain)::s) = v
  | .free name, [.scope s, .ty t], v => .term s (.free ⟨name,t⟩) = v
  | .constant, [.scope s, .const c, .ty t], v => .term s (.const c t) = v
  | .bound b, [.scope s], v => ∃ i, (s.map Prod.fst).idxOf? b = some i ∧ .term s (.bound i) = v
  | .app, [.term s f, .term u a], v => s = u ∧ TypedAt s (.app f a) v
  | .abs, [.scope ((id,t)::outer), .term s body], v =>
    s = (id,t)::outer ∧ TypedAt outer (.abs t body) v
  | .weaken, [.scope ((id,t)::outer), .term s body], v =>
    s = outer ∧ TypedAt ((id,t)::outer) (ReverseTranslation.shiftLoose 0 body) v
  | .beta, [.term [] redex], v => ∃ whole reduced : CanonicalTerm,
    whole.term = redex ∧ whole.BetaReductionSemantics reduced ∧ .term [] reduced.term = v
  | .beta, [.term (p :: outer) (.app (.abs d b) a)], v =>
    ((DBTerm.app (.abs d b) a).inferType ((p::outer).map Prod.snd)).isSome ∧
      TypedAt (p::outer) (OpenBinding.substitute 0 a b) v
  | .typeMap, [.ty replacement, .ty key], v => .typeMap (replacement,key) = v
  | .termMap, [.term [] replacement, .term [] (.free key)], v =>
    ∃ c : CanonicalTerm, c.term = replacement ∧
      .termMap (PrimitiveTransport.checkedSource c, .var key.name key.ty) = v
  | .inst, .term [] input :: entries, v =>
    ∃ t : CanonicalTerm, t.term = input ∧ ∃ es, entries = es.map Value.termMap ∧
      ∃ σ : TypeCorrectTermSubstitution, SourceSubstitution.TermMapletsAdmissible es ∧
        σ.raw = SourceSubstitution.termSubstitution es ∧ .term [] (σ.apply t).term = v
  | .inst, .term (p :: outer) input :: entries, v =>
    (input.inferType ((p::outer).map Prod.snd)).isSome ∧
      ∃ es, entries = es.map Value.termMap ∧
      ∃ σ : TypeCorrectTermSubstitution, SourceSubstitution.TermMapletsAdmissible es ∧
        σ.raw = SourceSubstitution.termSubstitution es ∧ TypedAt (p::outer) (σ.raw.applyDB input) v
  | .instType, .term [] input :: entries, v =>
    ∃ t : CanonicalTerm, t.term = input ∧ ∃ es, entries = es.map Value.typeMap ∧
      .term [] ((SourceSubstitution.typeOnlySubstitution es).apply t).term = v
  | .instType, .term (p :: outer) input :: entries, v =>
    (input.inferType ((p::outer).map Prod.snd)).isSome ∧
      ∃ es, entries = es.map Value.typeMap ∧ TypedAt (instantiateScope es (p::outer))
        ((SourceSubstitution.typeOnlySubstitution es).raw.applyDB input) v
  | .instType, .scope s :: entries, v =>
    ∃ es, entries = es.map Value.typeMap ∧ .scope (instantiateScope es s) = v
  | _, _, _ => False

namespace Reading

@[simp] theorem pure_means {α : Type} (x y : α) : (pure x : Reading α).means y ↔ x = y := Iff.rfl
@[simp] theorem bind_means {α β : Type} (x : Reading α) (next : α → Reading β) (y : β) :
    (x >>= next).means y ↔ ∃ a, x.means a ∧ (next a).means y := Iff.rfl
@[simp] theorem pure_run {α : Type} (a : α) : (pure a : Reading α).run = some a := rfl
@[simp] theorem bind_run {α β : Type} (x : Reading α) (f : α → Reading β) :
    (x >>= f).run = x.run.bind (fun a => (f a).run) := rfl

theorem each_means {α β : Type} (f : α → Reading β) (pack : β → α)
    (meaning : ∀ a b, (f a).means b ↔ a = pack b) (xs : List α) (ys : List β) :
    (each f xs).means ys ↔ xs = ys.map pack := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [each]
  | cons a xs ih =>
    cases ys <;> simp [each,meaning,ih]

theorem types_means (xs ys) : (each asTy xs).means ys ↔ xs = ys.map Value.ty := by
  apply each_means
  intro a b; cases a <;> simp [asTy,refuse]
theorem termMaps_means (xs ys) : (each asTermMap xs).means ys ↔ xs = ys.map Value.termMap := by
  apply each_means
  intro a b; cases a <;> simp [asTermMap,refuse]
theorem typeMaps_means (xs ys) : (each asTypeMap xs).means ys ↔ xs = ys.map Value.typeMap := by
  apply each_means
  intro a b; cases a <;> simp [asTypeMap,refuse]

theorem index_run (b : Nat) (s : Scope) : (index b s).run = (s.map Prod.fst).idxOf? b := by
  induction s with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i,t⟩
    by_cases h : i = b <;> simp [index, List.idxOf?_cons,h,ih]
    cases (ps.map Prod.fst).idxOf? b <;> rfl

end Reading

open Reading in
theorem forms_iff (pc : Nat) (h : Head) (args : List Value) (v : Value) :
    (interpret pc h args).run = some v ↔ Forms pc h args v := by
  rw [Reading.iff_means]
  fun_cases interpret pc h args
  all_goals try solve
    | simp +zetaDelta [Forms,types_means,termMaps_means,typeMaps_means,require,closed,contract,
          substitution,term,TypedAt,and_assoc]
  case case9 b s =>
    simp only [bind_means,pure_means,Forms]
    simp_rw [← Reading.iff_means,index_run]
  case case22 =>
    simp [refuse,Forms.eq_22, *]

/-- Constructor-by-constructor finite interpretation; the relation also checks
all rows outside the chosen result's dependency cone. -/
inductive Derivation : List Value → List Row → List Value → Prop
  | nil (s) : Derivation s [] s
  | cons {past row rest parents value result}
      (selected : Select past row.refs parents)
      (formed : Forms past.length row.head parents value)
      (later : Derivation (past ++ [value]) rest result) :
      Derivation past (row :: rest) result

theorem derives_iff_history (past : List Value) (rs : List Row) (out : List Value) :
    Derivation past rs out ↔ History past rs out := by
  constructor
  · intro h
    induction h with
    | nil => constructor
    | cons selected formed _ ih =>
      exact .cons selected ((Reading.iff_means ..).mp ((forms_iff ..).mpr formed)) ih
  · intro h
    induction h with
    | nil => constructor
    | cons selected formed _ ih =>
      exact .cons selected ((forms_iff ..).mp ((Reading.iff_means ..).mpr formed)) ih

theorem replay_iff_derivation (rs : List Row) (out : Cache) :
    replay rs = some out ↔ Derivation [] rs out.toList :=
  (replay_iff ..).trans (derives_iff_history ..).symm

def Value.Typed : Value → Prop
  | .term s t => (t.inferType (s.map Prod.snd)).isSome
  | _ => True

private theorem typed_closed (t : CanonicalTerm) : Value.Typed (.term [] t.term) := by
  simp [Value.Typed,t.checked]

private theorem typed_formation (h : TypedAt s t v) : v.Typed := by
  obtain ⟨⟨ty,ok⟩,rfl⟩ := h
  simp [Value.Typed,ok]

theorem forms_typed (pc : Nat) (head : Head) (inputs : List Value) (result : Value)
    (form : Forms pc head inputs result) : result.Typed := by
  fun_cases interpret pc head inputs
  case case1 | case2 | case3 | case5 | case6 | case7 | case8 | case15 =>
    simp [Forms] at form; subst result; simp [Value.Typed]
  case case4 =>
    obtain ⟨_,_,rfl⟩ := form; trivial
  case case9 =>
    obtain ⟨i,atIndex,rfl⟩ := form
    have bound := (List.idxOf?_eq_some_iff.mp atIndex).1
    simpa [Value.Typed] using bound
  case case10 | case11 | case12 | case14 => exact typed_formation form.2
  case case13 =>
    obtain ⟨_,reduced,_,_,rfl⟩ := form; exact typed_closed reduced
  case case16 => obtain ⟨_,_,rfl⟩ := form; trivial
  case case17 =>
    obtain ⟨t,_,_,_,σ,_,_,rfl⟩ := form; exact typed_closed (σ.apply t)
  case case18 =>
    obtain ⟨_,_,_,_,_,_,t⟩ := form; exact typed_formation t
  case case19 =>
    obtain ⟨t,_,entries,_,rfl⟩ := form
    exact typed_closed ((SourceSubstitution.typeOnlySubstitution entries).apply t)
  case case20 =>
    obtain ⟨_,_,_,t⟩ := form; exact typed_formation t
  case case21 => obtain ⟨_,_,rfl⟩ := form; trivial
  case case22 => simp [Forms.eq_22, *] at form

theorem Derivation.typed {rs : List Row} {past out : List Value} (h : Derivation past rs out)
    (initial : ∀ v ∈ past, Value.Typed v) : ∀ v ∈ out, Value.Typed v := by
  induction h with
  | nil => exact initial
  | cons _ form _ ih =>
    apply ih
    intro v member
    rcases List.mem_append.mp member with older | newest
    · exact initial v older
    · have eq := List.mem_singleton.mp newest
      subst v; exact forms_typed _ _ _ _ form

theorem every_term_typed {rs : List Row} {cache : Cache} (ok : replay rs = some cache)
    {i : Nat} {s : Scope} {t : DBTerm} (atRow : cache[i]? = some (.term s t)) :
    ∃ ty, t.inferType (s.map Prod.snd) = some ty := by
  apply Option.isSome_iff_exists.mp
  apply ((replay_iff_derivation ..).mp ok).typed (by simp) (.term s t)
  exact List.mem_of_getElem? (by simpa using atRow)

theorem sibling_application_refused {pc : Nat} {s u : Scope} {f a : DBTerm} (sibling : s ≠ u) :
    (interpret pc .app [.term s f,.term u a]).run = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro v hit
  exact sibling ((forms_iff ..).mp hit).1

@[simp] theorem instantiateScope_ids (entries : List (Ty × Ty)) (s : Scope) :
    (instantiateScope entries s).map Prod.fst = s.map Prod.fst := by
  simp [instantiateScope,List.map_map,Function.comp_def]

/-- Named HOL type instantiation may rename bound variables to avoid capture.
Any such independently scoped result has precisely this arena readback. -/
theorem named_type_closure (pc : Nat) (input : CanonicalTerm) {source target : SourceTerm}
    {es : List (Ty × Ty)} (checked : source.check = some input)
    (action : SourceSubstitution.NominalTypeInstantiation es [] [] source target) :
    (interpret pc .instType (.term [] input.term :: es.map Value.typeMap)).run =
      some (.term [] (target.toDB [])) := by
  apply (forms_iff ..).mpr
  refine ⟨input,rfl,es,rfl,?_⟩
  have reached := (SourceTerm.check_eq_some_iff ..).mp (action.checked input checked)
  exact congrArg (Value.term []) reached.symm

/-- All typed maplets are admitted, and the independently named action tracks
which occurrences stay bound and which replacement variables stay free. -/
theorem named_term_closure (pc : Nat) (input : CanonicalTerm) {source target : SourceTerm}
    {es : List SourceSubstitution.TermMaplet} (ok : SourceSubstitution.TermMapletsAdmissible es)
    (checked : source.check = some input)
    (action : SourceSubstitution.NominalTermInstantiation es [] [] source target) :
    (interpret pc .inst (.term [] input.term :: es.map Value.termMap)).run =
      some (.term [] (target.toDB [])) := by
  apply (forms_iff ..).mpr
  let σ : TypeCorrectTermSubstitution := ⟨_,SourceSubstitution.termSubstitution_typeCorrect es ok⟩
  refine ⟨input,rfl,es,rfl,σ,ok,rfl,?_⟩
  have reached := (SourceTerm.check_eq_some_iff ..).mp (action.checked input ok checked)
  exact congrArg (Value.term []) reached.symm

end Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena
