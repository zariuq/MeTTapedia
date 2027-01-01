module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecursion
public import Mettapedia.Languages.Lean.Spec.NestedPreservation

/-!
# Typed public projection from written discovery

The temporary declaration has the ordinary admission rule. The public
records, computation equations and their typing can be read from it
even if distinct written specializations have the same erasure.
The direct layout test on erased containers has a sharper boundary
given by the single-valuedness theorem below.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open Block Check

variable {input : Input} {E : Env} {src : InductDecl} {fuel replay : Nat} {b : Batch}
    {ext : Bool} {safety : _root_.Lean.DefinitionSafety} {eqs : Equation → Prop}
    {eqL : List Equation} {pg : ProjGuardPolicy} {p : Expansion} {prior : List InductDecl}

private theorem unique_projection {xs : List (Container × List Term)} (fresh : xs.Nodup) :
    (xs.map (fun x => some x.1)).Nodup ↔ Unambiguous xs := by
  induction xs with
  | nil => simp [Unambiguous]
  | cons x xs ih =>
    obtain ⟨single,tail⟩ := List.nodup_cons.mp fresh
    rw [List.map_cons,List.nodup_cons,ih tail]
    constructor
    · rintro ⟨different,unique⟩ a first c second same
      rcases List.mem_cons.mp first with rfl | earlier <;>
        rcases List.mem_cons.mp second with rfl | later
      · rfl
      · exact (different (List.mem_map.mpr ⟨_,later,congrArg some same.symm⟩)).elim
      · exact (different (List.mem_map.mpr ⟨_,earlier,congrArg some same⟩)).elim
      · exact unique _ earlier _ later same
    · intro unique
      constructor
      · intro clash
        obtain ⟨z,mem,same⟩ := List.mem_map.mp clash
        have first := Option.some.inj same
        have second := unique z (.tail _ mem) x List.mem_cons_self first
        exact single (Prod.ext first second ▸ mem)
      · exact fun a ha c hc => unique a (.tail _ ha) c (.tail _ hc)

/-- The old no-duplicates clause is equivalent to being able to
decode each actual spelling from its semantic key, on precisely this
generated collection. No claim concerns arbitrary erased expressions. -/
theorem Realized.once_iff (done : Realized input E src fuel ext safety eqL pg p b) :
    (((restore p).types.drop (restore p).norig).map InductiveType.container).Nodup ↔
      Unambiguous (b.book.entries.map Entry.pair) := by
  rw [restored_containers _ (Nat.le_of_lt done.shape.positive)]
  have keys : p.copies.map (fun c => some c.container) =
      (b.book.entries.map Entry.pair).map (fun p => some p.1) := by
    rw [done.copies,List.map_map,List.map_map]
    have out := congrArg (List.map some) done.toPrepared.keys
    rw [List.map_map,List.map_map] at out
    exact out
  rw [keys]
  exact unique_projection done.toPrepared.valid.distinct

theorem Realized.no_direct_layout (done : Realized input E src fuel ext safety eqL pg p b)
    (collision : ¬ Unambiguous (b.book.entries.map Entry.pair)) (old : InductDecl → Prop) :
    ¬ LaidOut old (restore p) := fun layout => collision (done.once_iff.mp layout.once)

/-- The spelling-sensitive entry point uses separate budgets for
discovery and for the existing checker of the public interface. -/
def check (input : Input) (E : Env) (eqL : List Equation) (prior : List InductDecl)
    (src : InductDecl) (fuel replay : Nat) (ext : Bool := true)
    (pg : ProjGuardPolicy := .strictNeverZero) : Except Error (Res Expansion) :=
  (Spelling.expand input E fuel src ext .safe eqL pg).map fun expansion =>
    (checkExpansion E eqL prior expansion replay ext pg).map fun _ => expansion

theorem check_iff :
    check input E eqL prior src fuel replay ext pg = .ok (.ok p) ↔
    Spelling.expand input E fuel src ext .safe eqL pg = .ok p ∧
      checkExpansion E eqL prior p replay ext pg = .ok () := by
  unfold check
  cases h : Spelling.expand input E fuel src ext .safe eqL pg with
  | error => simp [Except.map]
  | ok other =>
    cases status : checkExpansion E eqL prior other replay ext pg <;>
      simp [Except.map,Res.map,Res.bind,status,eq_comm (a := other)] <;>
      grind

/-- Conditions obtained without any assumption that a spelling
decoder exists. The projected records are checked in their own
environment and the equations are typed before registration. -/
structure Certified (E : Env) (eqs : Equation → Prop) (ext : Bool) (pg : ProjGuardPolicy)
    (src : InductDecl) (p : Expansion) : Prop where
  shape : Shape src p
  layout : Layout p
  recursion : recursiveB p.auxiliary
  step : ∀ policy, TypedDeclStep ext pg policy (E,eqs)
    (published E p.auxiliary,equations eqs p.auxiliary)
  fresh : Fresh E (restore p)
  uniform : RawUniform (restore p)
  staged : Staged (typedJ ext pg E eqs .safe) (InEnvOf E eqs .safe)
    (typedJ ext pg (headers E (restore p)) eqs .safe) (restore p)
  output : Output (typedJ ext pg (published E (restore p)) eqs .safe) (restore p)
  records : (blockInfos p.auxiliary false).filterMap (projectInfo p) =
    blockInfos (restore p) false
  rules : (blockEqns p.auxiliary false).map (restoreEquation p) = blockEqns (restore p) false

/-- All permissions on prior equations are supplied by the initial
theory. Nothing about the correctness of a proposed result is assumed. -/
theorem sound (licensed : ∀ df ∈ eqL, eqs df)
    (ok : check input E eqL prior src fuel replay ext pg = .ok (.ok p)) :
    Certified E eqs ext pg src p ∧
      ∃ b, Realized input E src fuel ext .safe eqL pg p b ∧
        (b.book.entries.map Entry.pair).Nodup := by
  obtain ⟨generated,checked⟩ := check_iff.mp ok
  obtain ⟨batch,read⟩ := realize_sound generated
  obtain ⟨_,start,more⟩ := Res.bind_eq_ok checked
  obtain ⟨beginning,written⟩ := Bool.and_eq_true_iff.mp (Res.guard_eq_ok start)
  obtain ⟨nonempty,names⟩ := Bool.and_eq_true_iff.mp beginning
  obtain ⟨_,views,more⟩ := Res.bind_eq_ok more
  obtain ⟨_,aux,more⟩ := Res.bind_eq_ok more
  obtain ⟨_,staged,out⟩ := Res.bind_eq_ok more
  have aux := Check.verdict_ok_iff.mp aux
  simp only [Check.checkDecl,Bool.and_eq_true] at aux
  have fresh := freshB_sound (d := p.auxiliary) (E := E)
    (Bool.and_eq_true_iff.mpr ⟨aux.1.1.2,aux.1.2⟩)
  have wf := Check.checkB_wf licensed aux.2 (InEnvOf E eqs .safe)
  have nested := of_decide_eq_true nonempty
  have layout : Layout p :=
    ⟨read.shape.ordinary,read.shape.positive,nested,fresh.distinct,read.shape.arguments⟩
  have recursive := read.recursive nested
  obtain ⟨preserved,uniform⟩ := checkDomains_ok views
  refine ⟨⟨read.shape,layout,recursive,?_,freshB_sound names,uniform,checkStaged_sound licensed staged,
    checkOutput_sound licensed out,layout.blockInfos wf preserved false,
    layout.blockEqns wf recursive false⟩,batch,read,read.toPrepared.valid.distinct⟩
  intro policy
  rw [published_eq]
  rw [Check.extendN_eq] at wf
  exact .addInductive false p.auxiliary (fun e => nomatch e)
    fresh.ordinary fresh.unused fresh.distinct wf
    (.ordinary read.ordinary written (Check.checkB_uniform aux.2))

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
