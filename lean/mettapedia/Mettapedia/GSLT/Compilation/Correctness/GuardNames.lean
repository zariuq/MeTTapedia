module

public import Mettapedia.GSLT.Compilation.Correctness.TemplateNames

/-!
# Fresh names in guards and scoped answers

A relation may have literal parameters. Outside their support a
renaming of a request carries each offered tuple to a tuple available
at the renamed request. The order in which the provider offers
tuples is immaterial to this inclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreeNames

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Substitution (freeVars)
open Engine (RelationEnv builtinRelationTuples)

variable (σ : Equiv.Perm String)

def Offers (env : RelationEnv) : Prop :=
  ∀ n xs ys, ys ∈ env.tuples n xs → ys.map (renameFVars σ) ∈ env.tuples n (xs.map (renameFVars σ))

theorem empty : Offers σ RelationEnv.empty := fun _ _ _ m => by cases m

theorem builtin (l : LanguageDef.Source) (n : String) (ps : List Pattern) :
    builtinRelationTuples l n (ps.map (renameFVars σ)) =
      (builtinRelationTuples l n ps).map (List.map (renameFVars σ)) := by
  by_cases e : n = "eq"
  · subst n
    match ps with
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ => rfl
  · unfold builtinRelationTuples
    split <;> try contradiction
    split <;> try contradiction
    rfl

variable {σ} {f : Frame}

theorem AtFrame.receive (ok : AtFrame σ f) (bs : Bindings) (i : Nat) (a t : Pattern) :
    f.receive (values σ bs) i a (renameFVars σ t) =
      (f.receive bs i a t).map (values σ) := by
  cases a <;> try exact matching (agrees σ) (ok.compare bs i) ..
  rename_i x
  simp only [Frame.receive,lookup]
  cases bs.lookup x with
  | none => exact matching (eq := (· == ·)) (fun _ _ => (injective σ).beq_eq) (ok.back i) ..
  | some v =>
    simp only [Option.map_some,sent σ f bs i x [] f.depth v,Option.any_map,agrees]
    split <;> rfl

theorem AtFrame.fields (ok : AtFrame σ f) (bs : Bindings) (i : Nat) :
    ∀ ps ts, f.readFields (values σ bs) i ps (ts.map (renameFVars σ)) =
      (f.readFields bs i ps ts).map (values σ)
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [Frame.readFields,values]
  | p :: ps, t :: ts => by
    rw [List.map_cons,Frame.readFields,Frame.readFields,ok.receive,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro x _
    simp only [merge_exact]
    cases mergeBindings bs x with
    | none => rfl
    | some more =>
      simp only [Option.map_some,ok.fields more _ ps ts,List.filterMap_map,List.map_filterMap,
        Function.comp_def,merge_exact]
termination_by ps => ps.length

theorem AtFrame.outputs (ok : AtFrame σ f) (d : Nat) (p t : Pattern) (bs : Option Bindings) :
    Inputs.schematic.outputs f d p (renameFVars σ t) (bs.map (values σ)) =
      (Inputs.schematic.outputs f d p t bs).map (values σ) := by
  simp only [Inputs.outputs]
  cases f.address with
  | none => exact matching (agrees σ) (atSite σ _) ..
  | some a =>
    cases bs with
    | none => rfl
    | some b => exact matching (agrees σ) (ok.compare b 1) ..

theorem Fixes.offer (f : Frame) (bs : Bindings) (i : Nat) :
    ∀ ps : List Pattern, Fixes σ (ps.flatMap freeVars) →
      f.offer (values σ bs) i ps = (f.offer bs i ps).map (List.map (renameFVars σ))
  | [], _ => rfl
  | p :: ps, ok => by
    rw [List.flatMap_cons] at ok
    simp only [Frame.offer,ok.append.1.instantiate,Fixes.offer _ _ _ ps ok.append.2,
      Option.bind_eq_bind,Option.bind_map,Option.map_bind,Function.comp_def,
      Option.pure_def,Option.map_some,List.map_cons]

theorem Offers.provided {env : RelationEnv} (service : Offers σ env)
    {l : LanguageDef.Source} {n : String} {ps ts : List Pattern} {bs : Bindings}
    (ok : Fixes σ (ps.flatMap freeVars))
    (seen : ts ∈ Guard.provided (some f) env l bs n ps) :
    ts.map (renameFVars σ) ∈ Guard.provided (some f) env l (values σ bs) n ps := by
  simp only [Guard.provided,Guard.offer,Fixes.offer _ _ _ ps ok] at seen ⊢
  cases h : f.offer bs 0 ps <;> rw [h] at seen
  case none => contradiction
  case some req =>
    simp only [Option.map_some,builtin,List.mem_append] at seen ⊢
    exact seen.imp (fun m => List.mem_map.mpr ⟨_,m,rfl⟩) (service n req ts)

theorem Offers.query {env : RelationEnv} (service : Offers σ env) (frame : AtFrame σ f)
    {l : LanguageDef.Source} {n : String} {ps : List Pattern} {bs result : Bindings}
    (ok : Fixes σ (ps.flatMap freeVars))
    (hit : result ∈ Guard.query (some f) env l bs n ps) :
    values σ result ∈ Guard.query (some f) env l (values σ bs) n ps := by
  obtain ⟨tuple,seen,proof⟩ := List.mem_flatMap.mp hit
  obtain ⟨more,kept,join⟩ := List.mem_filterMap.mp proof
  refine List.mem_flatMap.mpr ⟨_,service.provided ok seen,List.mem_filterMap.mpr ⟨values σ more,?_,?_⟩⟩
  · simp only [Guard.accept,frame.fields]
    exact List.mem_map.mpr ⟨_,kept,rfl⟩
  · rw [merge_exact,join,Option.map_some]

private theorem lifted (p : Pattern) (i n : Nat) :
    freeVars (Substitution.liftBVars i n p) = freeVars p := by
  induction p using Pattern.inductionOn generalizing i <;>
    simp_all only [Substitution.liftBVars,Substitution.liftBVarsList_eq_map,freeVars,List.flatMap_map]
  · split <;> simp only [freeVars]
  all_goals exact List.flatMap_congr fun t h => by apply_assumption; exact h

theorem Fixes.freshSubject {p : Pattern} (ok : Fixes σ (freeVars p)) (bs : Bindings) (f : Frame) :
    Guard.subject (some f) (values σ bs) p =
      (Guard.subject (some f) bs p).map (renameFVars σ) := by
  simp only [Guard.subject]
  obtain ⟨n,g⟩ := Guard.Support.prepare f p
  cases n with
  | zero => exact ok.instantiate ..
  | succ k =>
    have free : Fixes σ (freeVars (Substitution.liftBVars 0 (k+1) p)) := by rwa [lifted]
    simp only [Guard.Support.read,free.instantiate,Option.map_map,Function.comp_def,renameFVars]

theorem Fixes.fresh {c : FreshnessCondition} (ok : Fixes σ (c.varName :: freeVars c.term))
    (bs : Bindings) (f : Frame) :
    Guard.fresh (some f) (values σ bs) c =
      (Guard.fresh (some f) bs c).map (values σ) := by
  have term : Fixes σ (freeVars c.term) := fun x m => ok x (List.mem_cons_of_mem _ m)
  have read : Guard.nameAt (some f) (values σ bs) c.varName =
      (Guard.nameAt (some f) bs c.varName).map (renameFVars σ) := by
    simp only [Guard.nameAt,lookup]
    cases bs.lookup c.varName <;> simp only [Option.map_none,Option.map_some,renameFVars,
      ok c.varName List.mem_cons_self,move]
  simp only [Guard.fresh,term.freshSubject,read]
  cases Guard.subject (some f) bs c.term <;> cases Guard.nameAt (some f) bs c.varName <;>
    simp only [Option.map_some,Option.map_none,List.map_nil,test]
  split <;> rfl

theorem localValue (σ : Equiv.Perm String) (bs : Bindings) (x : String) (t : Pattern) :
    bindParameter (values σ bs) x (renameFVars σ t) = values σ (bindParameter bs x t) := by
  simp only [bindParameter,values,List.map_cons]
  rw [List.filter_map]
  rfl

#print axioms Offers.query
#print axioms Fixes.fresh

end Mettapedia.GSLT.Compilation.Correctness.FreeNames
