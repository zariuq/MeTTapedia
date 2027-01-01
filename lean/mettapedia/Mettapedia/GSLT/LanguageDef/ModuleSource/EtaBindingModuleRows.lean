module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaBindingCompatibility
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.Data.List.ExceptMapM

/-! # Pairing selected module rows for conservative eta-address recovery

The immediate input to eta expansion is the canonical grammar of the
flattened module value. Representation maps its ordered rewrites, and sort
inference changes their contexts at the same ordinals. Each successful
result retains an ordinary checked row or independently reconstructs its
lexical declaration. Equation rows still use their ordinary reader.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EtaModuleRead
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open EtaOccurrenceAddresses

def preEta (name : String) (v : Value) := canonicalGrammar (flatten name v)

/-- All four transformations used between the raw eta site and the input to
sort inference, at their actual module grammar. -/
def representedRow (l : LanguageDef.Source) (r : RewriteRule) :=
  CollectionLiteralKinds.rekindRule (explicitSubstLanguage (bindNamesLanguage (etaLongLanguage l)))
    (explicitSubstRule (bindNamesRule (etaLongRule l r)))

theorem represented_rows (name : String) (v : Value) :
    (represent name v).rewrites = (preEta name v).rewrites.map (representedRow (preEta name v)) := by
  let l := preEta name v
  change (((l.rewrites.map (etaLongRule l)).map bindNamesRule).map explicitSubstRule).map _ = _
  simp [List.map_map,Function.comp_def,representedRow,l,preEta]

def Origin (l : LanguageDef.Source) (raw typed : RewriteRule) : Prop :=
  ∃ ctx : List (String × TypeExpr), typed = {representedRow l raw with typeContext := ctx}

/-- The public sorter pairs precisely these lists. No index comparison,
equal-rule search, or runtime length assumption selects the raw row. -/
theorem ordered_origins {name : String} {v : Value} {input : LogicExtension.layer.Total}
    (sorted : inferSorts (represent name v) = .ok input) :
    List.Forall₂ (Origin (preEta name v)) (preEta name v).rewrites input.1.rewrites := by
  obtain ⟨_,eqs,_,eqRows,ruleRows,_⟩ := inferSorts_spec sorted
  have kept := congrArg LanguageDef.Source.rewrites (inferEquationSorts_spec eqRows).1
  change eqs.rewrites = (represent name v).rewrites at kept
  have rows := (inferRuleSorts_spec ruleRows).2
  rw [kept,represented_rows name v] at rows
  have pairs := List.forall₂_map_left_iff.mp rows
  exact pairs.imp (fun _ _ ⟨ctx,_,eq⟩ => ⟨ctx,eq⟩)

inductive RowEvidence (l grammar : LanguageDef.Source) (sigs : List LogicRelationDecl)
    (raw typed out : RewriteRule) : Prop where
  | ordinary (read : CheckedBindingRead.rewrite sigs grammar typed = .ok out)
  | recovered (error : Failure) (old : CheckedBindingRead.rewrite sigs grammar typed = .error error)
      (bindingError : addressFailure typed error = true) (fromRaw : agreedRecovery? l raw grammar sigs typed = some out)
      (lexical : CheckedBindingRead.rewrite sigs grammar {typed with bindings := none} = .ok out)
      (fixed : CheckedBindingRead.rewrite sigs grammar out = .ok out)

private theorem checked_evidence {l grammar : LanguageDef.Source} {sigs : List LogicRelationDecl} {raw typed out : RewriteRule}
    (checked : compareRead l raw grammar sigs typed = .ok out) : RowEvidence l grammar sigs raw typed out := by
  cases h : CheckedBindingRead.rewrite sigs grammar typed with
  | ok t =>
    obtain rfl := Except.ok.inj ((preserves_accepted l raw h).symm.trans checked)
    exact .ordinary h
  | error why =>
    obtain ⟨address,recovered,bare,fixed⟩ := recovered_reading h checked
    exact .recovered why h address recovered bare fixed

private theorem kept_premises {grammar : LanguageDef.Source} {sigs : List LogicRelationDecl} {typed out : RewriteRule}
    (checked : CheckedBindingRead.rewrite sigs grammar typed = .ok out) : out.premises = typed.premises := by
  unfold CheckedBindingRead.rewrite at checked
  cases d : CheckedBindingRead.declaration .rewrite sigs grammar typed with
  | error e => simp [d,bind,Except.bind] at checked
  | ok b =>
    obtain rfl : {typed with bindings := b} = out := by simpa only [d,bind,Except.bind,pure,Except.pure,Except.ok.injEq] using checked
    rfl

theorem RowEvidence.premises {l grammar : LanguageDef.Source} {sigs : List LogicRelationDecl} {raw typed out : RewriteRule}
    (proof : RowEvidence l grammar sigs raw typed out) : out.premises = typed.premises := by
  cases proof with
  | ordinary h => exact kept_premises h
  | recovered _ _ _ _ bare _ => exact kept_premises (typed := {typed with bindings := none}) bare

private theorem equation_premises {grammar : LanguageDef.Source} {sigs : List LogicRelationDecl} {e out : Equation}
    (checked : CheckedBindingRead.equation sigs grammar e = .ok out) : out.premises = e.premises := by
  unfold CheckedBindingRead.equation at checked
  cases d : CheckedBindingRead.declaration .equation sigs grammar (ScopedEquationExecution.orientedRule e .forward) with
  | error e => simp [d,bind,Except.bind] at checked
  | ok b =>
    obtain rfl : {e with bindings := b} = out := by simpa only [d,bind,Except.bind,pure,Except.pure,Except.ok.injEq] using checked
    rfl

def install (l typed : LanguageDef.Source) (sigs : List LogicRelationDecl)
    (_origin : List.Forall₂ (Origin l) l.rewrites typed.rewrites) : Except Failure LanguageDef.Source := do
  let grammar := canonicalGrammar typed
  let rs ← (l.rewrites.zip typed.rewrites).mapM (fun (raw,r) => compareRead l raw grammar sigs r)
  let es ← typed.equations.mapM (CheckedBindingRead.equation sigs grammar)
  return {typed with «rewrites» := rs, «equations» := es}

structure Installed (l typed : LanguageDef.Source) (sigs : List LogicRelationDecl) (out : LanguageDef.Source) : Prop where
  origin : List.Forall₂ (Origin l) l.rewrites typed.rewrites
  headers : out.name = typed.name ∧ out.types = typed.types ∧ out.terms = typed.terms
  rules : List.Forall₂ (fun p t => RowEvidence l (canonicalGrammar typed) sigs p.1 p.2 t)
    (l.rewrites.zip typed.rewrites) out.rewrites
  equations : List.Forall₂ (fun e t => CheckedBindingRead.equation sigs (canonicalGrammar typed) e = .ok t)
    typed.equations out.equations

theorem installed {l typed out : LanguageDef.Source} {sigs : List LogicRelationDecl}
    (origin : List.Forall₂ (Origin l) l.rewrites typed.rewrites) (built : install l typed sigs origin = .ok out) :
    Installed l typed sigs out := by
  unfold install at built
  cases r : (l.rewrites.zip typed.rewrites).mapM (fun (a,b) => compareRead l a (canonicalGrammar typed) sigs b) with
  | error e => simp [r,bind,Except.bind] at built
  | ok rs =>
    cases e : typed.equations.mapM (CheckedBindingRead.equation sigs (canonicalGrammar typed)) with
    | error err => simp [e,r,bind,Except.bind] at built
    | ok es =>
      obtain rfl : {typed with «rewrites» := rs, «equations» := es} = out :=
        Except.ok.inj (by simpa only [e,r,bind,Except.bind,pure,Except.pure] using built)
      exact ⟨origin,⟨rfl,rfl,rfl⟩,(Mettapedia.Data.List.mapM_success_forall₂ _ _ _ r).imp
        (fun _ _ h => checked_evidence h),Mettapedia.Data.List.mapM_success_forall₂ _ _ _ e⟩

private theorem map_fields {α β γ : Type} {R : α → β → Prop} {xs ys} (pairs : List.Forall₂ R xs ys)
    (f : α → γ) (g : β → γ) (same : ∀ a b, R a b → f a = g b) : xs.map f = ys.map g := by
  induction pairs with | nil => rfl | cons head _ ih => simp only [List.map_cons,same _ _ head,ih]

theorem Installed.admissible {l typed out : LanguageDef.Source} {sigs : List LogicRelationDecl} (h : Installed l typed sigs out)
    (program : LogicExtension.LogicProgram) : program.AdmissibleFor out = program.AdmissibleFor typed := by
  apply LogicExtension.LogicProgram.admissibleFor_congr program (congrArg (List.map TypeDecl.name) h.headers.2.1)
  · exact (map_fields h.equations _ _ (fun _ _ pair => (equation_premises pair).symm)).symm
  · have eq := (map_fields h.rules (fun p => p.2.premises) RewriteRule.premises (fun _ _ row => row.premises.symm)).symm
    rw [show (fun p : RewriteRule × RewriteRule => p.2.premises) = RewriteRule.premises ∘ Prod.snd from rfl,
      ←List.map_map,List.map_snd_zip h.origin.length_eq.ge] at eq
    exact eq

theorem RowEvidence.read {l grammar : LanguageDef.Source} {sigs : List LogicRelationDecl} {raw typed out : RewriteRule}
    (record : RowEvidence l grammar sigs raw typed out) : compareRead l raw grammar sigs typed = .ok out := by
  cases record with
  | ordinary yes => exact preserves_accepted l raw yes
  | recovered err old same found _ _ => simp [compareRead,old,same,found]

private theorem mapM_from_pairs {α β ε : Type} (f : α → Except ε β) {xs ys}
    (pairs : List.Forall₂ (fun x y => f x = .ok y) xs ys) : xs.mapM f = .ok ys := by
  induction pairs with
  | nil => rfl
  | cons h _ ih => simp only [List.mapM_cons,h,ih,bind,Except.bind,pure,Except.pure]

/-- Row evidence suffices to reconstruct the output. This direction avoids
an assumption that a full combined binding installation succeeded. -/
theorem Installed.builds {l typed out : LanguageDef.Source} {sigs : List LogicRelationDecl}
    (record : Installed l typed sigs out) : install l typed sigs record.origin = .ok out := by
  have rs := mapM_from_pairs (fun (a,b) => compareRead l a (canonicalGrammar typed) sigs b)
    (record.rules.imp (fun _ _ h => h.read))
  have es := mapM_from_pairs _ record.equations
  obtain ⟨nm,ds,gs⟩ := record.headers
  unfold install
  dsimp only
  rw [rs,es]
  change Except.ok ({typed with «rewrites» := out.rewrites, «equations» := out.equations}) = .ok out
  cases typed; cases out; simp_all

#print axioms Installed.builds
#print axioms ordered_origins
#print axioms Installed.admissible
end Mettapedia.GSLT.LanguageDef.ModuleSource.EtaModuleRead
