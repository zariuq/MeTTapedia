module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport

/-!
# Positional spelling of a typed constructor replacement

A row can identify its operands by position in a particular source
constructor. Resolve those positions in the signature visible at the
row, before applying the ordinary replacement algebra. The names of
the source fields give the correspondence. The receiving declaration
supplies the actual types and all its binders.

The action on an argument list is the specified permutation. This
remains true for equal arguments: the positions refer to occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.PositionalReplacement

open Mettapedia.OSLF.MeTTaIL.Syntax WellSorted
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open SignatureInterpretation InterpretationAgreement
open LbnfDecode (Decode node list token)

structure Row where
  old : String
  sort : String
  order : List Nat
  target : GrammarRule
  deriving DecidableEq, Repr

def read (atom : Atom) : Decode Row := do
  let ("RPermute",[slots,label,sort,decl]) ← node atom | throw "expected a positional replacement"
  let order ← (← list slots).mapM fun i => do
    let some n := (← token i).toNat? | throw "expected a nonnegative argument position"
    return n
  let (target,_) ← LbnfDecode.termDeclWithBare decl
  return ⟨← LbnfDecode.priorityName label,← token sort,order,target⟩

def nameField (name : String) : TermParam → TermParam
  | .simple _ t => .simple name t
  | .abstractionNamed binder _ t => .abstractionNamed binder name t
  | .multiAbstractionNamed binders _ t => .multiAbstractionNamed binders name t

@[simp] theorem field_name (name : String) (p : TermParam) :
    paramName (nameField name p) = name := by cases p <;> rfl

theorem field_sort (name : String) (p : TermParam) :
    paramSort? (nameField name p) = paramSort? p := by
  cases p with
  | simple => rfl
  | abstractionNamed _ _ type => cases type <;> rfl
  | multiAbstractionNamed _ _ type =>
    cases type with
    | arrow domain _ => cases domain <;> rfl
    | _ => rfl

def assign (keys : List String) : List Nat → List TermParam → Option (List TermParam)
  | [], [] => some []
  | i :: rest, p :: ps => do
    let label ← keys[i]?
    return nameField label p :: (← assign keys rest ps)
  | _, _ => none

variable {keys : List String} {order : List Nat} {ps qs : List TermParam}

theorem assign_size (ok : assign keys order ps = some qs) :
    qs.length = order.length ∧ ps.length = order.length := by
  induction order generalizing ps qs with
  | nil =>
    cases ps <;> simp [assign] at ok
    subst qs
    exact ⟨rfl,rfl⟩
  | cons i _ ih =>
    cases ps with
    | nil => cases ok
    | cons p ps =>
      rw [assign] at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,found,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      simpa using ih found

theorem indices (unique : keys.Nodup) (ok : assign keys order ps = some qs) :
    (qs.map paramName).map keys.idxOf = order := by
  induction order generalizing ps qs with
  | nil =>
    cases ps <;> simp [assign] at ok
    subst qs
    rfl
  | cons i _ ih =>
    cases ps with
    | nil => cases ok
    | cons p ps =>
      rw [assign] at ok
      obtain ⟨key,atKey,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,found,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp atKey
      rw [List.map_cons,List.map_cons,field_name,unique.idxOf_getElem i bound,ih found]

/-- A rule used by the interpretation is indexed by the introduction
keys. Read its syntax only in the local spelling. This projection does
not traverse or substitute a single item in the authored notation. -/
def display (names : List String) (keyed : GrammarRule) : GrammarRule :=
  {keyed with params := List.zipWith nameField names keyed.params}

@[simp] theorem name_roundtrip (p : TermParam) (name : String) :
    nameField (paramName p) (nameField name p) = p := by
  cases p <;> rfl

theorem assigned_spelling (ok : assign keys order ps = some qs) :
    List.zipWith nameField (ps.map paramName) qs = ps := by
  induction order generalizing ps qs with
  | nil =>
    cases ps <;> simp [assign] at ok
    cases ok
    rfl
  | cons i _ ih =>
    cases ps with
    | nil => cases ok
    | cons p ps =>
      rw [assign] at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      simp only [List.map_cons,List.zipWith_cons_cons,name_roundtrip,ih tail]

theorem assigned_sorts (ok : assign keys order ps = some qs) :
    qs.map paramSort? = ps.map paramSort? ∧
    qs.map TermParam.binderNames = ps.map TermParam.binderNames := by
  induction order generalizing ps qs with
  | nil =>
    cases ps <;> simp [assign] at ok
    cases ok
    exact ⟨rfl,rfl⟩
  | cons i _ ih =>
    cases ps with
    | nil => cases ok
    | cons p ps =>
      rw [assign] at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨sorts,binders⟩ := ih tail
      simp only [List.map_cons,sorts,binders,field_sort]
      cases p <;> simp [nameField, TermParam.binderNames]

/-- Test the complete list before entering the named interpretation.
Its own formation checks will compare each field's sort and binder. -/
def resolve (old : GrammarRule) (row : Row) : Option GrammarRule :=
  if old.label = row.old ∧ old.category = row.sort ∧ row.order.Perm (List.range old.params.length) ∧
      (row.target.params.map paramName).Nodup then
    (assign (old.params.map paramName) row.order row.target.params).map fun params =>
      {row.target with params}
  else none

variable {old new : GrammarRule} {row : Row}

theorem resolved (ok : resolve old row = some new) :
    old.label = row.old ∧ old.category = row.sort ∧
    row.order.Perm (List.range old.params.length) ∧
    assign (old.params.map paramName) row.order row.target.params = some new.params := by
  unfold resolve at ok
  split at ok
  · rename_i h
    obtain ⟨_,fields,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨h.1,h.2.1,h.2.2.1,fields⟩
  · contradiction

theorem spelling (ok : resolve old row = some new) :
    (row.target.params.map paramName).Nodup ∧
    display (row.target.params.map paramName) new = row.target := by
  unfold resolve at ok
  split at ok
  · rename_i h
    obtain ⟨_,fields,rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨h.2.2.2,?_⟩
    simp [display,assigned_spelling fields]
  · contradiction

/-- A bijection cannot be interpreted as gathering a binary operator
into a single collection field. -/
theorem named (ok : resolve old row = some new) (plan : ReplacementPlan old new) :
    namedArguments? old new = true := by
  obtain ⟨_,_,permutation,fields⟩ := resolved ok
  have count := (assign_size fields).1.trans permutation.length_eq
  rw [List.length_range] at count
  cases plan with
  | permute _ _ _ _ _ yes _ _ _ _ _ => exact yes
  | pack _ _ _ _ _ _ slots one =>
    rw [one,← paramSlots_length slots] at count
    simp at count

theorem arguments (ok : resolve old row = some new) (plan : ReplacementPlan old new)
    (xs : List Pattern) (arity : xs.length = old.params.length) :
    planArgAction plan xs = row.order.filterMap (fun i => xs[i]?) ∧
    (planArgAction plan xs).Perm xs := by
  have byName := named ok plan
  have perm := namedArguments_parameter_occurrences byName
  have distinct := byName
  simp only [namedArguments?,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at distinct
  have positions := indices (perm.nodup distinct.2) (resolved ok).2.2.2
  refine ⟨?_,planArgAction_named_occurrences plan byName arity⟩
  cases plan with
  | pack _ _ _ _ no _ _ _ => simp [byName] at no
  | permute slots _ h _ _ _ _ ports _ image _ =>
    rw [← positions,← image,planArgAction,List.filterMap_map]
    have valid : slots.length = xs.length := (paramSlots_length h).trans arity.symm
    clear image
    suffices each : ∀ ps : List (Fin slots.length),
        (ps.map fun p => xs[p.val]?.getD (.bvar p.val)) =
          ps.filterMap (fun p => xs[p.val]?) from each ports
    intro ps
    induction ps with
    | nil => rfl
    | cons head more ih =>
      have fits : head.val < xs.length := valid ▸ head.isLt
      simp only [List.map_cons,List.filterMap_cons,List.getElem?_eq_getElem fits,Option.getD_some,ih]

/-- A source position in a proof is sent to the unique target slot
which selected it. The arguments themselves need not be distinct. -/
theorem child_address (ok : resolve old row = some new) (plan : ReplacementPlan old new)
    (i j : Nat) : plan.childPath i = some [j] ↔ row.order[j]? = some i := by
  have byName := named ok plan
  have perm := namedArguments_parameter_occurrences byName
  have distinct := byName
  simp only [namedArguments?,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at distinct
  obtain ⟨_,_,all,fields⟩ := resolved ok
  have nos := all.symm.nodup List.nodup_range
  have order := indices (perm.nodup distinct.2) fields
  have inverse : plan.childPath i = (row.order.findIdx? (· == i)).map (fun n => [n]) := by
    cases plan with
    | pack _ _ _ _ no _ _ _ => simp [byName] at no
    | permute _ _ _ _ _ _ _ ports _ image _ =>
      rw [← order,← image,List.findIdx?_map]
      rfl
  rw [inverse,Option.map_eq_some_iff,List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨k,found,same⟩
    obtain rfl := List.cons.inj same |>.1
    obtain ⟨bound,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    exact ⟨bound,beq_iff_eq.mp hit⟩
  · rintro ⟨bound,rfl⟩
    refine ⟨j,List.findIdx?_eq_some_iff_getElem.mpr ⟨bound,by simp,?_⟩,rfl⟩
    intro k before hit
    exact (Nat.ne_of_lt before) (nos.getElem_inj_iff.mp (beq_iff_eq.mp hit))

/-- Interpret the spelling against the current declaration list.
The returned target and value come from the ordinary checked producer. -/
def apply (v : Value) (r : Row) : Option (GrammarRule × Value) := do
  let old ← (termRules v.entries).find? fun g => g.label == r.old
  let new ← resolve old r
  let result ← (elaborateReplacement v ⟨r.old,new⟩).toOption
  return (new,result)

open ReplacementTransport

theorem typed_apply {v result : Value}
    (ok : apply v row = some (new,result))
    (coherent : TermLabelsCoherent v) (valid : ModuleAlgebra.Valid v.entries.toFinset)
    (source target : String) :
    ∃ (old : GrammarRule) (plan : ReplacementPlan old new),
      old.label = row.old ∧ old.category = row.sort ∧
      row.order.Perm (List.range old.params.length) ∧
      display (row.target.params.map paramName) new = row.target ∧
      (∀ i j, plan.childPath i = some [j] ↔ row.order[j]? = some i) ∧
      (∀ xs : List Pattern, xs.length = old.params.length →
        planArgAction plan xs = row.order.filterMap (fun i => xs[i]?) ∧
          (planArgAction plan xs).Perm xs) ∧
      ∀ (free : FreeTypeContext) (bound : List TypeExpr) (p : Pattern) (type : TypeExpr),
        HasType (flattenRaw source v) free bound p type →
        HasType (flattenRaw target result) free bound (specPattern plan p) type := by
  unfold apply at ok
  obtain ⟨input,found,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨output,assigned,last⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨v',reported,pair⟩ := Option.bind_eq_some_iff.mp last
  cases pair
  have accepted : elaborateReplacement v ⟨row.old,new⟩ = .ok result := by
    cases h : elaborateReplacement v ⟨row.old,new⟩ <;> simp [h,Except.toOption] at reported ⊢
    exact reported
  obtain ⟨before,plan,label,sig⟩ := signature_of_elaborateReplacement v _ accepted
    coherent valid source target
  obtain ⟨key,category,permutation,_⟩ := resolved assigned
  have member : input ∈ (flattenRaw source v).terms := List.mem_of_find?_eq_some found
  obtain rfl := sig.unique _ member (key.trans label.symm)
  exact ⟨input,plan,key,category,permutation,(spelling assigned).2,
    child_address assigned plan,arguments assigned plan,
    fun _ bound _ _ derivation => typed sig plan (named assigned plan) bound derivation⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.PositionalReplacement
