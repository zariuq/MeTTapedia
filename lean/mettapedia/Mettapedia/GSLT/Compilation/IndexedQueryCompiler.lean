module

public import Mettapedia.GSLT.Compilation.IndexedFactFirings

/-! # Compiling first-order indexed query instances

An accepted schema is fixed before a snapshot or input is supplied. Physical
firings into arbitrarily tagged outputs are exactly simultaneous source
substitution instances selecting the specified provider rows. All metadata
slots are allocated beyond the guest's variable codes; completeness supplies
their values, and reflection recovers a genuine pattern binding substitution.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.IndexedQueryCompiler
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings applyBindings)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.GSLT.Control.QueryOccurrences (Fact Call)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations RelationStep)
open RuleSyntax.Presentation.Schematic
open RootRewritesOnTheStep
open IndexedFactFirings (Read Selected)

def names (q : Call) := q.2.flatMap freeVars
def captured (lhs : Pattern) (qs : List Call) := freeVars lhs ++ qs.flatMap names

def compileReads : Nat → List Call → Option (List Read)
  | _,[] => some []
  | i,q::qs => do
    let row ← lowerList? q.2
    let rest ← compileReads (i+1) qs
    return ⟨q.1,i,row⟩ :: rest

structure Code where
  origin : Nat
  input : Tm
  output : Tm
  reads : List Read

def compile (lhs rhs : Pattern) (qs : List Call) : Option Code :=
  let bound := captured lhs qs
  if (freeVars rhs).all (fun n => bound.contains n) then do
    let origin := bound.toFinset.sup labelCode + 1
    let input ← lower? lhs
    let output ← lower? rhs
    let reads ← compileReads (origin+1) qs
    return ⟨origin,input,output,reads⟩
  else none

private inductive Layout : Nat → List Call → List Read → Prop where
  | nil (i) : Layout i [] []
  | cons {i q qs t rs} (lowered : lowerList? q.2 = some t) (tail : Layout (i+1) qs rs) :
      Layout i (q::qs) (⟨q.1,i,t⟩::rs)

private theorem layouts {i qs rs} (ok : compileReads i qs = some rs) : Layout i qs rs := by
  induction qs generalizing i rs with
  | nil => obtain rfl := Option.some.inj ok; exact .nil _
  | cons q qs ih =>
    obtain ⟨t,h,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rs',hr,finished⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := Option.some.inj finished
    exact .cons h (ih hr)

private theorem checked {lhs rhs : Pattern} {qs code} (ok : compile lhs rhs qs = some code) :
    (∀ n ∈ freeVars rhs, n ∈ captured lhs qs) ∧ code.origin = (captured lhs qs).toFinset.sup labelCode + 1 ∧
    lower? lhs = some code.input ∧ lower? rhs = some code.output ∧ Layout (code.origin+1) qs code.reads := by
  simp only [compile] at ok
  split at ok
  · rename_i bounded
    obtain ⟨input,hin,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨output,hout,ending⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨reads,hread,h⟩ := Option.bind_eq_some_iff.mp ending
    obtain rfl := Option.some.inj h
    exact ⟨fun n mem => List.contains_iff_mem.mp (List.all_eq_true.mp bounded n mem),rfl,hin,hout,layouts hread⟩
  · contradiction

theorem range_restricted {lhs rhs : Pattern} {qs code} (ok : compile lhs rhs qs = some code) :
    ∀ n ∈ freeVars rhs, n ∈ freeVars lhs ++ qs.flatMap (fun q => q.2.flatMap freeVars) := (checked ok).1

private theorem capturedReads {θ : Nat → Expr} {facts : List Fact} {qs rs i ids}
    (layout : Layout i qs rs) (selected : Selected θ facts rs ids) :
    ∀ n ∈ qs.flatMap names, ∃ v, θ (labelCode n) = encode v := by
  induction layout generalizing ids with
  | nil => simp
  | @cons i q qs t rs lower tail ih =>
    cases selected with
    | cons h hs =>
      obtain ⟨vs,_,_,met⟩ := h
      intro n mem
      rcases List.mem_append.mp mem with now | later
      · exact capturesList θ _ _ vs lower met n now
      · exact ih hs n later

private theorem select_rows {θ : Nat → Expr} {facts : List Fact} {qs rs i ids} (b : Bindings)
    (layout : Layout i qs rs) (agree : ∀ n ∈ qs.flatMap names, θ (labelCode n) = encode (applyBindings b (.fvar n)))
    (selected : Selected θ facts rs ids) : IndexedQueryInstances.Selects facts b qs ids := by
  induction layout generalizing ids with
  | nil => cases selected; exact .nil
  | @cons i q qs t rs lower tail ih =>
    cases selected with
    | cons h hs =>
      obtain ⟨vs,atIndex,_,met⟩ := h
      have actual := inst_lowerList θ b _ _ lower (fun n mem => agree n (List.mem_append_left _ mem))
      have same := encodeList_inj _ _ (met.symm.trans actual)
      exact .cons (same ▸ atIndex) (ih (fun n mem => agree n (List.mem_append_right _ mem)) hs)

private theorem fill_reads {θ : Nat → Expr} {facts : List Fact} {qs rs i ids} (b : Bindings)
    (layout : Layout i qs rs) (agree : ∀ n ∈ qs.flatMap names, θ (labelCode n) = encode (applyBindings b (.fvar n)))
    (slots : ∀ k j, ids[k]? = some j → θ (i+k) = numeral j)
    (chosen : IndexedQueryInstances.Selects facts b qs ids) : Selected θ facts rs ids := by
  induction layout generalizing ids with
  | nil => cases chosen; exact .nil
  | @cons i q qs t rs lower tail ih =>
    cases chosen with
    | @cons _ j _ js atIndex rest =>
      refine .cons ⟨_,atIndex,by simpa using slots 0 j rfl,
        inst_lowerList θ b _ _ lower (fun n mem => agree n (List.mem_append_left _ mem))⟩ ?_
      apply ih (fun n mem => agree n (List.mem_append_right _ mem)) _ rest
      intro k a found
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using slots (k+1) a found

/-- A source rule instance selecting actual rows at these ordered indices. -/
def Instance (facts : List Fact) (lhs rhs : Pattern) (qs : List Call) (ids : List Nat) (s t : Pattern) :=
  ∃ b : Bindings, applyBindings b lhs = s ∧ applyBindings b rhs = t ∧ IndexedQueryInstances.Selects facts b qs ids

theorem fires_decode {lhs rhs : Pattern} {qs code} (ok : compile lhs rhs qs = some code)
    (R : Relations) (ordinal : Nat) (facts : List Fact) (origin : Expr) (source : Pattern) (result : Expr) (ids : List Nat) :
    (∃ next, RelationStep R (IndexedFactFirings.emit ordinal code.origin code.input code.output code.reads)
       (IndexedFactFirings.bag origin (encode source) facts) next ∧
      IndexedFactFirings.edge ordinal (IndexedFactFirings.rowList (ids.map numeral)) origin result ∈ next) ↔
      ∃ target, result = encode target ∧ Instance facts lhs rhs qs ids source target := by
  obtain ⟨bound,base,left,right,layout⟩ := checked ok
  rw [IndexedFactFirings.fires_iff]
  constructor
  · rintro ⟨θ,_,met,made,selected⟩
    obtain ⟨b,agrees⟩ := exists_bindings θ (captured lhs qs) (by
      intro n member
      rcases List.mem_append.mp member with l | q
      · exact captures θ lhs _ source left met n l
      · exact capturedReads layout selected n q)
    exact ⟨applyBindings b rhs,made.symm.trans (inst_lower θ b rhs _ right (fun n mem => agrees n (bound n mem))),
      b,encode_inj _ _ ((inst_lower θ b lhs _ left (fun n mem => agrees n (List.mem_append_left _ mem))).symm.trans met),
      rfl,select_rows b layout (fun n mem => agrees n (List.mem_append_right _ mem)) selected⟩
  · rintro ⟨_,rfl,b,rfl,rfl,selected⟩
    let user := Function.extend labelCode (fun n => encode (applyBindings b (.fvar n))) (fun _ => Expr.sym 0)
    let θ (n : Nat) : Expr := if n < code.origin then user n else if n = code.origin then origin
      else numeral (ids[n-(code.origin+1)]?.getD 0)
    have agree (n) (inside : n ∈ captured lhs qs) : θ (labelCode n) = encode (applyBindings b (.fvar n)) := by
      have lt : labelCode n < code.origin := base ▸ Nat.lt_succ_of_le (Finset.le_sup (List.mem_toFinset.mpr inside))
      simp only [θ,ite_eq_left lt]
      exact labelCode_injective.extend_apply _ _ n
    refine ⟨θ,by simp [θ],inst_lower θ b lhs _ left (fun n mem => agree n (List.mem_append_left _ mem)),
      inst_lower θ b rhs _ right (fun n mem => agree n (bound n mem)),
      fill_reads b layout (fun n mem => agree n (List.mem_append_right _ mem)) ?_ selected⟩
    intro k j found
    have le : ¬ code.origin+1+k < code.origin := by omega
    have ne : code.origin+1+k ≠ code.origin := by omega
    simp [θ,le,ne,found]

theorem fires_exact {lhs rhs : Pattern} {qs code} (ok : compile lhs rhs qs = some code)
    (R : Relations) (ordinal : Nat) (facts : List Fact) (origin : Expr) (source target : Pattern) (ids : List Nat) :
    (∃ next, RelationStep R (IndexedFactFirings.emit ordinal code.origin code.input code.output code.reads)
       (IndexedFactFirings.bag origin (encode source) facts) next ∧
      IndexedFactFirings.edge ordinal (IndexedFactFirings.rowList (ids.map numeral)) origin (encode target) ∈ next) ↔
      Instance facts lhs rhs qs ids source target := by
  rw [fires_decode ok]
  simp [encode_injective.eq_iff]

/-- Every new edge in an arbitrary resulting bag decodes, including its endpoint. -/
theorem no_junk {lhs rhs : Pattern} {qs code} (ok : compile lhs rhs qs = some code)
    {R : Relations} {ordinal : Nat} {facts : List Fact} {o : Expr} {source : Pattern} {after : Multiset Expr}
    (firing : RelationStep R (IndexedFactFirings.emit ordinal code.origin code.input code.output code.reads)
      (IndexedFactFirings.bag o (encode source) facts) after) :
    ∃ ids t, after = {IndexedFactFirings.edge ordinal (IndexedFactFirings.rowList (ids.map numeral)) o (encode t)} +
        IndexedFactFirings.bag o (encode source) facts ∧ Instance facts lhs rhs qs ids source t := by
  obtain ⟨ids,y,form⟩ := IndexedFactFirings.fired_edge firing
  obtain ⟨t,rfl,spec⟩ := (fires_decode ok R ordinal facts o source y ids).mp ⟨after,firing,by simp [form]⟩
  exact ⟨ids,t,form,spec⟩

end Mettapedia.GSLT.Compilation.IndexedQueryCompiler
