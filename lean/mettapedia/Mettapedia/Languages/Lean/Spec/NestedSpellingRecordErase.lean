module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordBuild

/-!
# Projection of a written recursor

After erasing record annotations, the whole signature, every
constructor clause and both sides and type of every computation law
are those of the selected elimination policy. The assumptions are
about the local input telescopes and the saved arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record.Plan

open InductDecl Recursors

structure Supplied (p : Plan) : Prop where
  sites : Aligned p.block p.sites
  saved : Prefixes p.block p.stored

variable (p : Plan)

theorem erase_level (t : Term) :
    (p.level t).erase = p.policy.liftLevels p.block t.erase := Term.erase_instL ..

theorem erase_list (xs : List Term) :
    (xs.map p.level).map Term.erase =
      (xs.map Term.erase).map (p.policy.liftLevels p.block) := by
  simp [Function.comp_def,erase_level]

theorem erase_locals (xs : List Term) :
    (p.localTypes xs).map Term.erase =
      ((domains xs).map Term.erase).map (p.policy.liftLevels p.block) := p.erase_list _

private theorem inserted (xs : List Term) (a b k i : Nat) :
    (xs.map fun e => (e.liftN a k).liftN b i).map Term.erase =
      (xs.map Term.erase).map (fun e => (e.liftN a k).liftN b i) := by
  simp [Function.comp_def,Term.erase_lift]

theorem erase_head (j k : Nat) :
    (p.head j k).erase = p.policy.head p.block j k := by
  simp only [head,Policy.head,Term.appN_erase,Term.erase,List.map_append,Term.erase_vars]

private theorem length_of_erasure {xs : List Term} {ys : List Expr}
    (same : xs.map Term.erase = ys) : xs.length = ys.length := by
  rw [← same,List.length_map]

namespace Supplied

variable {p} (ok : Supplied p)
include ok

theorem indices {j : Nat} (inside : j < p.block.ntypes) :
    (p.localTypes (p.sites.indices j)).map Term.erase =
      (p.block.indicesOf j).map (p.policy.liftLevels p.block) := by
  rw [erase_locals,ok.sites.indices j inside]

theorem motive {j : Nat} (inside : j < p.block.ntypes) :
    (p.motive j).erase = p.policy.motive p.block j := by
  simp only [Plan.motive,Policy.motive,Term.erase_forallTel,Term.erase,ok.indices inside,
    length_of_erasure (ok.indices inside),erase_level,erase_type ok.saved,Term.erase_vars]
  unfold Policy.target
  split <;> rfl

theorem recursive {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.block.ctors)
    (call : Bool) {r : RecursiveField} (used : r ∈ recFields c.fields) :
    (p.recursive j c call r).erase =
      p.policy.recursiveField p.block call c.fields.length r := by
  obtain ⟨ds,is⟩ := (ok.sites.constructors j c mem).2.2.2 r used
  have tel := p.erase_locals (p.sites.hypotheses j c.name r.1)
  rw [ds] at tel
  obtain ⟨i,xs,next,args⟩ := r
  cases call <;>
    simp only [Plan.recursive,Policy.recursiveField,Bool.false_eq_true,ite_true,ite_false,
      Term.erase_lamTel,Term.erase_forallTel,Term.erase,Term.appN_erase,Term.erase_vars,
      Term.erase_liftTel,inserted,erase_head,erase_list,is,tel,length_of_erasure tel]

theorem recursive_list {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.block.ctors)
    (call : Bool) :
    ((recFields c.fields).map (p.recursive j c call)).map Term.erase =
      (recFields c.fields).map (p.policy.recursiveField p.block call c.fields.length) := by
  rw [List.map_map]
  exact List.map_congr_left (fun _ used => ok.recursive mem call used)

theorem fields {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.block.ctors) :
    (p.localTypes (p.sites.fields j c.name)).map Term.erase =
      c.fields.map (fun f => p.policy.liftLevels p.block f.type) := by
  rw [erase_locals,(ok.sites.constructors j c mem).2.1,List.map_map]
  rfl

theorem minor {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.block.ctors) :
    (p.minor j c).erase = p.policy.minor p.block j c := by
  simp only [Plan.minor,Policy.minor,Term.erase_forallTel,List.map_append,
    Term.erase_liftTel,ok.fields mem,Term.erase_indepTel,ok.recursive_list mem,Term.erase,
    Term.appN_erase,inserted,erase_list,(ok.sites.constructors j c mem).2.2.1,
    erase_level,erase_ctor ok.saved,Term.erase_vars]

theorem front : p.front.map Term.erase = p.policy.prefixTel p.block := by
  have motives : ((List.range p.block.ntypes).map p.motive).map Term.erase =
      (List.range p.block.ntypes).map (p.policy.motive p.block) := by
    rw [List.map_map]
    exact List.map_congr_left fun _ mem => ok.motive (List.mem_range.mp mem)
  have minors : (p.block.ctors.map (fun (j,c) => p.minor j c)).map Term.erase =
      p.block.ctors.map (fun (j,c) => p.policy.minor p.block j c) := by
    rw [List.map_map]
    exact List.map_congr_left fun (j,c) mem => ok.minor mem
  simp only [Plan.front,Policy.prefixTel,Policy.motives,List.map_append,
    erase_locals,ok.sites.parameters,Term.erase_indepTel,motives,minors]

theorem signature {j : Nat} (inside : j < p.block.ntypes) :
    (p.signature j).erase = p.policy.signature p.block j := by
  simp only [Plan.signature,Policy.signature,Term.erase_forallTel,List.map_append,ok.front,
    Term.erase_liftTel,ok.indices inside,length_of_erasure (ok.indices inside),Term.erase,
    erase_level,erase_type ok.saved,Term.appN_erase,Term.erase_vars]

theorem binders {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.block.ctors) :
    (p.binders j c).map Term.erase = p.policy.prefixTel p.block ++
      Expr.liftTel (p.block.ntypes + p.block.nminors) 0
        (c.fields.map fun f => p.policy.liftLevels p.block f.type) := by
  rw [Plan.binders,List.map_append,ok.front,Term.erase_liftTel,ok.fields mem]

theorem rhs {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.block.ctors) (m : Nat) :
    (p.rhs m j c).erase = p.policy.rhs p.block m c := by
  simp only [Plan.rhs,Policy.rhs,Term.erase_lamTel,ok.binders mem,Term.appN_erase,
    Term.erase,List.map_append,Term.erase_vars,ok.recursive_list mem]

theorem rules (j : Nat) : (p.rules j).map Clause.erase = p.policy.rules p.block j := by
  unfold Plan.rules Policy.rules
  split
  · rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨⟨k,c⟩,m⟩ member
    have used := (List.mem_filter.mp member).1
    have mem : (k,c) ∈ p.block.ctors :=
      List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp used)
    simp only [Function.comp_def,Clause.erase,ok.rhs mem]
  · rfl

theorem publicAt (risk : Bool) {j : Nat} (inside : j < p.block.ntypes) :
    (p.publicAt risk j).erase = p.policy.record p.block risk j := by
  simp only [Plan.publicAt,Public.erase,Header.publish,ok.signature inside,ok.rules,Policy.record]

theorem records (risk : Bool) :
    (p.records risk).map Public.erase = (List.range p.block.ntypes).map (p.policy.record p.block risk) := by
  rw [Plan.records,List.map_map]
  exact List.map_congr_left fun _ m => ok.publicAt risk (List.mem_range.mp m)

theorem equation {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.block.ctors)
    (risk : Bool) (m : Nat) :
    (p.equation risk m j c).erase = { p.policy.equation p.block m j c with isUnsafe := risk } := by
  let nf := c.fields.length
  have arguments :
      ((p.sites.result j c.name).map fun e => (p.level e).liftN
        (p.block.ntypes + p.block.nminors) nf).map Term.erase =
      c.ret.map fun e => (p.policy.liftLevels p.block e).liftN
        (p.block.ntypes + p.block.nminors) nf := by
    rw [← (ok.sites.constructors j c mem).2.2.1]
    simp [Function.comp_def,Term.erase_lift,erase_level]
  unfold nf at arguments
  simp only [Plan.equation,Law.erase,Policy.equation,Term.erase_lamTel,
    Term.erase_forallTel,ok.binders mem,ok.rhs mem,Term.erase,Term.appN_erase,
    erase_head,erase_level,erase_ctor ok.saved,Term.erase_vars,arguments]

theorem equations (risk : Bool) :
    (p.equations risk).map Law.erase = p.policy.equations p.block risk := by
  unfold Plan.equations Policy.equations
  split
  · rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨⟨j,c⟩,m⟩ used
    exact ok.equation (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp used)) risk m
  · rfl

end Supplied
end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record.Plan
