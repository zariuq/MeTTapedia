module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationContexts
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead

/-!
# Installing a written application at its own declaration

A formal application supplies its ordered arguments in the source.
After sort reconstruction the occurrence at that same address must
still be that application. Reconstructing the written term checks the
spine, including arguments read from earlier calls. Without a written
application, the ordinary binder reader determines the declaration.

Both lists are traversed in source order. Two equal labels do not
allow a declaration to borrow the applications of its neighbour.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.AppliedDeclarations

open Mettapedia.OSLF.MeTTaIL Syntax
open CoreReduction (Failure canonicalGrammar)
open RuleBinding (admittedCalls dependencySortsDeclared)
open ScopedEquationExecution (Orientation orientedRule)
open ContextualApplications (Endpoints lowerAt asEquation validOperands readback)

def explicit (original current : RewriteRule) :=
  original.bindings.isNone && current.bindings.isSome

/-- Verify a spine in a single orientation. Additional inferred types
are allowed but every original declaration keeps its result sort. -/
def matchesAt (k : Endpoints) (grammar : LanguageDef.Source) (original current : RewriteRule) : Bool :=
  match lowerAt k original,current.bindings with
  | .ok issued,some d =>
    decide ({issued with typeContext := current.typeContext} = current) &&
    issued.typeContext.all (fun ⟨x,t⟩ => current.typeContext.lookup x == some t) &&
    dependencySortsDeclared grammar d && admittedCalls current d &&
    validOperands current && (DeclaredApplications.prepare current).isOk
  | _,_ => false

structure Written (k : Endpoints) (grammar : LanguageDef.Source) (original current : RewriteRule) : Prop where
  supplied : ∃ issued d, lowerAt k original = .ok issued ∧ current.bindings = some d ∧
    {issued with typeContext := current.typeContext} = current ∧
    (∀ x t, (x,t) ∈ issued.typeContext → current.typeContext.lookup x = some t) ∧
    dependencySortsDeclared grammar d ∧ admittedCalls current d ∧
    validOperands current ∧ (DeclaredApplications.prepare current).isOk

theorem matchesAt_iff {k grammar original current} :
    matchesAt k grammar original current ↔ Written k grammar original current := by
  have spec : Written k grammar original current ↔ _ :=
    ⟨Written.supplied,Written.mk⟩
  rw [spec]
  unfold matchesAt
  cases h : lowerAt k original <;> cases b : current.bindings <;>
    simp [and_assoc, List.all_eq_true]

theorem Written.restores {k grammar source row}
    (h : Written k grammar source row) (changed : explicit source row) :
    ∃ issued, readback issued = .ok source ∧ {issued with typeContext := row.typeContext} = row := by
  obtain ⟨issued,d,read,active,aligned,_⟩ := h.supplied
  cases ContextualApplications.represents read with
  | unchanged =>
    have equality := congrArg RewriteRule.bindings aligned
    change source.bindings = row.bindings at equality
    simp [explicit,equality,active] at changed
  | application _ restored => exact ⟨_,restored,aligned⟩

def reverse (r : RewriteRule) := orientedRule (asEquation r .forward) .reverse

def oriented (k : CoreReduction.Direction) (grammar : LanguageDef.Source) (original current : RewriteRule) :=
  match k with
  | .rewrite => matchesAt .rewrite grammar original current
  | .equation => matchesAt .equation grammar original current ||
      matchesAt .equation grammar (reverse original) (reverse current)

def declaration (k : CoreReduction.Direction) (sigs : List LogicRelationDecl)
    (grammar : LanguageDef.Source) (source row : RewriteRule) : Except Failure (Option RuleBindingSpec) :=
  if explicit source row then
    if oriented k grammar source row then .ok row.bindings else .error (.misdeclared row.name)
  else CheckedBindingRead.declaration k sigs grammar row

inductive Reads (k : CoreReduction.Direction) (sigs : List LogicRelationDecl)
    (grammar : LanguageDef.Source) (source row : RewriteRule) : Option RuleBindingSpec → Prop where
  | written (writtenForm : explicit source row) (ok : oriented k grammar source row) :
      Reads k sigs grammar source row row.bindings
  | inferred {d} (implicitHead : explicit source row = false)
      (read : CheckedBindingRead.Reads k sigs grammar row d) :
      Reads k sigs grammar source row d

theorem declaration_iff {k sigs grammar source row d} :
    declaration k sigs grammar source row = .ok d ↔ Reads k sigs grammar source row d := by
  constructor
  · intro read
    unfold declaration at read
    split at read
    · split at read
      · cases read
        exact .written (by assumption) (by assumption)
      contradiction
    exact .inferred (Bool.eq_false_iff.mpr (by assumption)) (CheckedBindingRead.declaration_iff.mp read)
  · intro read
    cases read with
    | written h ok => simp [declaration,h,ok]
    | inferred h ok => simp [declaration,h,CheckedBindingRead.declaration_iff.mpr ok]

variable (sigs : List LogicRelationDecl) (grammar : LanguageDef.Source)

def rewrite (pair : RewriteRule × RewriteRule) : Except Failure RewriteRule := do
  let d ← declaration .rewrite sigs grammar pair.1 pair.2
  return {pair.2 with bindings := d}

def equation (pair : Equation × Equation) : Except Failure Equation := do
  let d ← declaration .equation sigs grammar (orientedRule pair.1 .forward) (orientedRule pair.2 .forward)
  return {pair.2 with bindings := d}

def install (source input : LanguageDef.Source) : Except Failure LanguageDef.Source := do
  unless source.rewrites.length = input.rewrites.length ∧ source.equations.length = input.equations.length do
    throw (.notCore input.name)
  let g := canonicalGrammar input
  let rs ← (source.rewrites.zip input.rewrites).mapM (rewrite sigs g)
  let es ← (source.equations.zip input.equations).mapM (equation sigs g)
  return {input with «rewrites» := rs, equations := es}

structure Installed (source input output : LanguageDef.Source) : Prop where
  name : output.name = input.name
  types : output.types = input.types
  terms : output.terms = input.terms
  rulesLength : source.rewrites.length = input.rewrites.length
  lawsLength : source.equations.length = input.equations.length
  orderedRules : List.Forall₂ (fun p t => ∃ d,
    Reads .rewrite sigs (canonicalGrammar input) p.1 p.2 d ∧ t = {p.2 with bindings := d})
    (source.rewrites.zip input.rewrites) output.rewrites
  orderedLaws : List.Forall₂ (fun p t => ∃ d,
    Reads .equation sigs (canonicalGrammar input) (orientedRule p.1 .forward)
      (orientedRule p.2 .forward) d ∧ t = {p.2 with bindings := d})
    (source.equations.zip input.equations) output.equations

variable {sigs} {source input output : LanguageDef.Source}

theorem install_sound (h : install sigs source input = .ok output) :
    Installed sigs source input output := by
  unfold install at h
  split at h
  · rename_i same
    cases rs : (source.rewrites.zip input.rewrites).mapM (rewrite sigs (canonicalGrammar input)) with
    | error e => simp [rs,bind,Except.bind] at h
    | ok rules =>
      cases es : (source.equations.zip input.equations).mapM (equation sigs (canonicalGrammar input)) with
      | error e => simp [rs,es,bind,Except.bind] at h
      | ok eqs =>
        simp only [rs,es,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
        subst output
        refine ⟨rfl,rfl,rfl,same.1,same.2,?_,?_⟩
        · apply (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ rs).imp
          intro p t ht
          cases hd : declaration .rewrite sigs (canonicalGrammar input) p.1 p.2 with
          | error _ => simp [rewrite,hd,bind,Except.bind] at ht
          | ok d =>
            exact ⟨d,declaration_iff.mp hd,by simpa [rewrite,hd,bind,Except.bind,pure,Except.pure] using ht.symm⟩
        · apply (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ es).imp
          intro p t ht
          cases hd : declaration .equation sigs (canonicalGrammar input)
              (orientedRule p.1 .forward) (orientedRule p.2 .forward) with
          | error _ => simp [equation,hd,bind,Except.bind] at ht
          | ok d =>
            exact ⟨d,declaration_iff.mp hd,by simpa [equation,hd,bind,Except.bind,pure,Except.pure] using ht.symm⟩
  contradiction

private theorem align {α : Type} {P : α × α → α → Prop} :
    ∀ {xs ys zs : List α}, xs.length = ys.length → List.Forall₂ P (xs.zip ys) zs →
      List.Forall₂ (fun y z => ∃ x, P (x,y) z) ys zs
  | [], [], _, _, .nil => .nil
  | [], _ :: _, _, len, _ => by contradiction
  | _ :: _, [], _, len, _ => by contradiction
  | x :: xs, y :: ys, _, len, paired => by
    rw [List.zip_cons_cons] at paired
    cases paired with
    | cons h tail => exact .cons ⟨x,h⟩ (align (Nat.succ.inj len) tail)

theorem Installed.rewrites (h : Installed sigs source input output) :
    List.Forall₂ (fun r s => ∃ d,
      (∃ o, Reads .rewrite sigs (canonicalGrammar input) o r d) ∧ s = {r with bindings := d})
      input.rewrites output.rewrites := by
  apply (align h.rulesLength h.orderedRules).imp
  rintro r s ⟨origin,d,seen,equal⟩
  exact ⟨d,⟨origin,seen⟩,equal⟩

theorem Installed.equations (h : Installed sigs source input output) :
    List.Forall₂ (fun r s => ∃ d, (∃ o, Reads .equation sigs (canonicalGrammar input)
      o (orientedRule r .forward) d) ∧ s = {r with bindings := d}) input.equations output.equations := by
  apply (align h.lawsLength h.orderedLaws).imp
  rintro r s ⟨origin,d,seen,equal⟩
  exact ⟨d,⟨orientedRule origin .forward,seen⟩,equal⟩

private theorem fixed {α : Type} {f : α → α} {xs ys : List α}
    (pairs : List.Forall₂ (fun x y => f x = x → f y = y) xs ys)
    (same : xs.map f = xs) : ys.map f = ys := by
  induction pairs with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons,List.cons.injEq] at same ⊢
    exact ⟨h same.1,ih same.2⟩

theorem Installed.rows (h : Installed sigs source input output)
    {fr : RewriteRule → RewriteRule} {fe : Equation → Equation}
    (cr : ∀ (r : RewriteRule) (d : Option RuleBindingSpec), fr {r with bindings := d} = {fr r with bindings := d})
    (ce : ∀ (e : Equation) (d : Option RuleBindingSpec), fe {e with bindings := d} = {fe e with bindings := d})
    (rs : input.rewrites.map fr = input.rewrites) (es : input.equations.map fe = input.equations) :
    output.rewrites.map fr = output.rewrites ∧ output.equations.map fe = output.equations := by
  constructor
  · exact fixed (h.rewrites.imp (by rintro r _ ⟨d,_,rfl⟩ same; rw [cr,same])) rs
  · exact fixed (h.equations.imp (by rintro e _ ⟨d,_,rfl⟩ same; rw [ce,same])) es

private theorem images {α β : Type} {f : α → β} {xs ys : List α}
    (h : List.Forall₂ (fun x y => f y = f x) xs ys) : ys.map f = xs.map f := by
  induction h with
  | nil => rfl
  | cons eq _ ih => exact congrArg₂ List.cons eq ih

theorem Installed.admissible (h : Installed sigs source input output) (program : LogicExtension.LogicProgram) :
    program.AdmissibleFor output = program.AdmissibleFor input :=
  LogicExtension.LogicProgram.admissibleFor_congr program (congrArg (List.map TypeDecl.name) h.types)
    (images (h.equations.imp (by rintro r _ ⟨_,_,rfl⟩; rfl)))
    (images (h.rewrites.imp (by rintro r _ ⟨_,_,rfl⟩; rfl)))

private theorem mapPairs {α β : Type} {P : α → α → Prop}
    (lift : α × α → Except Failure β) (direct : α → Except Failure β)
    (same : ∀ a b, P a b → lift (a,b) = direct b) {xs ys} (pairs : List.Forall₂ P xs ys) :
    (xs.zip ys).mapM lift = ys.mapM direct := by
  induction pairs with
  | nil => rfl
  | cons h _ ih => rw [List.zip_cons_cons,List.mapM_cons,List.mapM_cons,same _ _ h,ih]

theorem same_binding {k sigs grammar} {raw typed : RewriteRule} (h : raw.bindings = typed.bindings) :
    declaration k sigs grammar raw typed = CheckedBindingRead.declaration k sigs grammar typed := by
  unfold declaration explicit
  rw [h]
  cases typed.bindings <;> rfl

/-- On unchanged occurrences there is no second binder algorithm. -/
theorem unchanged {raw typed : LanguageDef.Source}
    (r : List.Forall₂ (fun a b => a.bindings = b.bindings) raw.rewrites typed.rewrites)
    (e : List.Forall₂ (fun a b => a.bindings = b.bindings) raw.equations typed.equations) :
    install sigs raw typed = CheckedBindingRead.install sigs typed := by
  have rs := mapPairs (rewrite sigs (canonicalGrammar typed))
    (CheckedBindingRead.rewrite sigs (canonicalGrammar typed)) (P := fun a b => a.bindings = b.bindings)
    (fun a b h => by simp only [rewrite,CheckedBindingRead.rewrite,same_binding h]) r
  have es := mapPairs (equation sigs (canonicalGrammar typed))
    (CheckedBindingRead.equation sigs (canonicalGrammar typed)) (P := fun a b => a.bindings = b.bindings)
    (fun a b h => by
      have fixed : (orientedRule a .forward).bindings = (orientedRule b .forward).bindings := h
      simp only [equation,CheckedBindingRead.equation,same_binding fixed]) e
  simp only [install,CheckedBindingRead.install,r.length_eq,e.length_eq,↓reduceIte,
    and_self,rs,es,pure,Except.pure,bind,Except.bind]

#print axioms Written.restores
#print axioms install_sound
#print axioms unchanged

end Mettapedia.GSLT.LanguageDef.ModuleSource.AppliedDeclarations
