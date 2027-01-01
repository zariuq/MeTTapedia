module

public import Mettapedia.GSLT.Compilation.EvaluationNativeRootFallback
import Mathlib.Data.List.Nodup

/-! # The root menu observed by the source and emitted rule scanners

Source callbacks can ask recursive questions elsewhere. At a qualified root,
each matching occurrence has no remaining premise. The ordered reference
scanner therefore agrees with the checked complete root table, with a
separate administrative tag on the unique return.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.NativeRootFallback
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open EvaluationPremiseMachine (run runAt scan table row? requests? Clause resume)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight sourceListHeight)
open EvaluationMachineLowering
open EvaluationStructuralValues

def label (l : LanguageDef.Source) (tag : RewriteRule → Option String) : Witness × Pattern → Option (Option String × Pattern)
  | (.rule i ..,u) => l.rewrites[i]?.map fun r => (tag r,u)
  | _ => none

def scanEvents (l : LanguageDef.Source) (tag : RewriteRule → Option String) (s : Pattern) :=
  (run (table l) s).filterMap (label l tag)

private theorem indexed {A B : Type} (xs : List A) (f : A → List B) :
    (List.range xs.length).flatMap (fun i => xs[i]?.toList.flatMap f) = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.toList_some,List.flatMap_nil,List.append_nil,ih]

theorem scanEvents_exact (l : LanguageDef.Source) (tag : RewriteRule → Option String) (head : String) (args : List Pattern)
    (ready : ∀ r ∈ l.rewrites, ∀ b ∈ matchRule r (.apply head args), r.premises = []) :
    scanEvents l tag (.apply head args) = edges l.rewrites tag (.apply head args) := by
  unfold scanEvents run
  rw [sourceHeight,runAt]
  simp only [scan,table,List.length_map,List.getElem?_map,List.filterMap_flatMap]
  unfold edges
  rw [← indexed l.rewrites]
  apply List.flatMap_congr
  intro i _
  cases found : l.rewrites[i]? with
  | none => rfl
  | some r =>
    by_cases empty : matchRule r (.apply head args) = []
    · cases read : row? r with
      | none => simp [read,LinearRootPatterns.outcomes,empty]
      | some row =>
        obtain ⟨qs,_,eq⟩ := Option.map_eq_some_iff.mp read
        cases eq
        simp [read,Clause.fire,LinearRootPatterns.outcomes,empty]
    · obtain ⟨b,matched⟩ := List.exists_mem_of_ne_nil _ empty
      have prems := ready r (List.mem_of_getElem? found) b matched
      have req : requests? r = some [] := by simp [requests?,prems,pure]
      simp only [row?,req,Option.map_some,Option.join_some,Clause.fire,resume,
        LinearRootPatterns.outcomes,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.filterMap_flatMap,List.map_filterMap]
      generalize matchRule r (.apply head args) = bindings
      induction bindings with
      | nil => rfl
      | cons b bs ih =>
        cases red : ruleReduct? r b <;> simp [red,label,found,ih]


private theorem Installed.unconditional_at_root {p mode head tbl} (cert : Installed p mode head tbl)
    (xs : List Pattern) (r : RewriteRule) (mem : r ∈ p.presentation.rewrites) (b : Bindings)
    (ok : b ∈ matchRule r (.apply head xs)) : r.premises = [] := by
    have inSrc : r ∈ cert.group.hits.map (fun h => h.arm.rule) :=
      cert.original.symm ▸ List.mem_filter.mpr ⟨mem,EvaluationLocalWords.ValueRoots.matched_candidate ok⟩
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp inSrc
    exact h.arm.unconditional

theorem Installed.scan {p mode head tbl} (cert : Installed p mode head tbl) (xs : List Pattern)
    (arity : xs.length = cert.group.arity)
    (typed : Control.Conforms (signature p.presentation) cert.sort (.apply head xs)) (k : Pattern) :
    let t := Pattern.apply head xs
    let guest := scanEvents p.presentation (fun r => some r.name) t
    let tags := fun r : RewriteRule => if (p.presentation.rewrites.map RewriteRule.name).contains r.name then some r.name else none
    let target := {p.presentation with rewrites := tbl.rows}
    scanEvents target tags (.apply cert.stage [t,k]) =
      if guest.isEmpty then [(none,.apply (NativeTable.layout.ret cert.sort) [t,k])]
      else guest.map (fun (id,v) => (id,.apply (NativeTable.layout.eval cert.sort) [v,k])) := by
  intro t guest tags target
  have physical (r) (mem : r ∈ tbl.rows) (b) (ok : b ∈ matchRule r (.apply cert.stage [t,k])) : r.premises = [] := by
    let ctl := Administration.ControlShape.first cert.stage head
    have inside : r ∈ tbl.rows.filter (fun q => ctl.admits q.left) := List.mem_filter.mpr ⟨mem,ctl.admits_of_match r xs k ok⟩
    have all_ : cert.group.hits.map (fun h => h.physical.row) ++ cert.group.misses.map (fun m => m.physical.row) =
        tbl.rows.filter (fun q => ctl.admits q.left) := cert.physical
    rw [←all_] at inside
    cases List.mem_append.mp inside with
    | inl h => obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; exact x.physical.unconditional
    | inr h => obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; exact x.physical.unconditional
  rw [scanEvents_exact target tags cert.stage [t,k] physical]
  have source : guest = edges p.presentation.rewrites (fun r => some r.name) t := scanEvents_exact p.presentation _ head xs (cert.unconditional_at_root xs)
  rw [source]
  exact cert.rows xs arity typed k

/-- The selected source rule at each position survives with its successor.
The relation below keeps separate occurrences in the same list. -/
def Delivers (l : LanguageDef.Source) (stage : String) (k : Pattern) (e : Witness × Pattern)
    (reported : Option String × Pattern) : Prop :=
  ∃ i initial premises r, e.1 = .rule i initial premises ∧ l.rewrites[i]? = some r ∧
    reported = (some r.name,.apply stage [e.2,k])

private theorem root_label (p : EvaluationLocalWords.Program) (t : Pattern) (e : Witness × Pattern)
    (mem : e ∈ p.interface.roots t) :
    ∃ i b ps r, e.1 = .rule i b ps ∧ p.presentation.rewrites[i]? = some r := by
  obtain ⟨w,u⟩ := e
  have move := (EvaluationLocalWords.root_occurrences p Engine.RelationEnv.empty t u w).mp mem
  cases move with
  | rule found _ _ _ => exact ⟨_,_,_,_,rfl,found⟩

private theorem deliver_list (p : EvaluationLocalWords.Program) (t : Pattern) (stage : String) (k : Pattern)
    (es : List (Witness × Pattern)) (included : ∀ e ∈ es, e ∈ p.interface.roots t) :
    List.Forall₂ (Delivers p.presentation stage k) es
      ((es.filterMap (label p.presentation (fun r => some r.name))).map
        (fun (id,v) => (id,Pattern.apply stage [v,k]))) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    obtain ⟨i,b,ps,r,shape,found⟩ := root_label p t e (included _ List.mem_cons_self)
    have read : label p.presentation (fun q => some q.name) e = some (some r.name,e.2) := by
      obtain ⟨w,u⟩ := e; simp only at shape; subst w; simp [label,found]
    simp only [List.filterMap_cons,read,List.map_cons]
    exact .cons ⟨i,b,ps,r,shape,found,rfl⟩ (ih (fun x mem => included x (List.mem_cons_of_mem _ mem)))

/-- Once its required fields have supplied values, the authored final
instruction and the physical boundary give the same offer. An administrative
return publishes the original payload. A successful offer retains every rule
witness in its source position, including repeated endpoints. -/
theorem Installed.offer {p mode head tbl} (cert : Installed p mode head tbl) (xs : List Pattern)
    (arity : xs.length = cert.group.arity)
    (typed : Control.Conforms (signature p.presentation) cert.sort (.apply head xs))
    (returned : ∀ i ∈ cert.atRoot.fields, ∃ v, xs[i]? = some v ∧ p.interface.accepts mode v = true)
    (k : Pattern) :
    let t := Pattern.apply head xs
    let tags := fun r : RewriteRule => if (p.presentation.rewrites.map RewriteRule.name).contains r.name then some r.name else none
    let rows := scanEvents {p.presentation with rewrites := tbl.rows} tags (.apply cert.stage [t,k])
    match Control.LocalStrategy.inspect p.interface mode t [.root] with
    | .value => rows = [(none,.apply (NativeTable.layout.ret cert.sort) [t,k])]
    | .root e es => List.Forall₂ (Delivers p.presentation (NativeTable.layout.eval cert.sort) k) (e :: es) rows
    | _ => False := by
  intro t tags rows
  have ready := cert.atRoot.ready xs returned
  have reads := cert.scan xs arity typed k
  let f := label p.presentation (fun r => some r.name)
  have scan : p.interface.roots t = run (table p.presentation) t :=
    EvaluationLocalWords.RootScan.run_eq_of_unconditional _ _ (cert.unconditional_at_root xs)
  change rows = (if ((run (table p.presentation) t).filterMap f).isEmpty then _ else _) at reads
  rw [← scan] at reads
  have closed : p.interface.closed t = true := rfl
  cases h : p.interface.roots t with
  | nil =>
    simp [h] at reads
    simpa [Control.LocalStrategy.inspect,h,closed,ready,t] using reads
  | cons e es =>
    obtain ⟨i,b,ps,r,shape,found⟩ := root_label p t e (h ▸ List.mem_cons_self)
    have first : f e = some (some r.name,e.2) := by
      obtain ⟨w,u⟩ := e; simp only at shape; subst w; simp [f,label,found]
    have keep := deliver_list p t (NativeTable.layout.eval cert.sort) k (e::es) (fun _ x => h ▸ x)
    simp only [Control.LocalStrategy.inspect,h]
    simp only [h,List.filterMap_cons,first,List.isEmpty_cons,Bool.false_eq_true,ite_false] at reads
    rw [reads]
    change List.Forall₂ _ _ (((run (table p.presentation) t).filterMap f).map _)
    rw [← scan, h]
    exact keep

end Mettapedia.GSLT.Compilation.NativeRootFallback
