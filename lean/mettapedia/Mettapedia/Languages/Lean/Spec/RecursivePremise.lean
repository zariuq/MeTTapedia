module

public import Mettapedia.Languages.Lean.Spec.ConstructorStage
public import Mettapedia.Languages.Lean.Spec.TelescopeSegments

/-!
# The argument of a recursive call

A recursive field may be a function into another type in the same
mutual block. Its own binders and indices can depend on earlier
fields. A method needs the induction hypothesis for this field. The
computation equation later needs an actual recursive call. Inserting
one extra segment between fields and parameters treats both cases.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursivePremise

open Expr Lean4Lean Revision Block
open ConstructorStage (Data)
open TelescopeMovement (reindex reindex_arguments reindex_domains)
open TelescopeSegments (under raised subject total)
open Recursors (Policy)
open MotiveTyping (indices base params)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {r : Layout.Request} {s : DefinitionSafety}
    {d : InductDecl} {p : Policy} {Γ Δ xs ys args : List Expr} {marked : Bool}
    {i j k : Nat} {c : Constructor} {fs : List Field}

theorem domain_at (h : FieldsWF (familyJ t s) d Γ fs marked) (pos : i < fs.length) :
    FieldWF (familyJ t s) d (((fs.take i).map Field.type).reverse ++ Γ) fs[i] marked := by
  induction fs generalizing i Γ with
  | nil => cases pos
  | cons f fs ih =>
    cases i with
    | zero => exact h.1
    | succ i =>
      have here := ih h.2 (show i < fs.length by simpa using pos)
      simpa only [List.take_succ_cons,List.map_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.getElem_cons_succ] using here

theorem field_domains (h : FieldsWF (familyJ t s) d Γ fs marked) :
    (familyJ t s).TelWF d.uvars Γ (fs.map Field.type) := by
  induction fs generalizing Γ with
  | nil => trivial
  | cons f fs ih =>
    have v := h.1.2.1
    exact ⟨⟨f.level,Derives.trans v (Derives.symm v)⟩,ih h.2⟩

def types (d : InductDecl) (p : Policy) (fs : List Field) :=
  fs.map fun f => p.liftLevels d f.type

theorem types_length (d : InductDecl) (p : Policy) (fs : List Field) :
    (types d p fs).length = fs.length := List.length_map ..

def fields (d : InductDecl) (p : Policy) (n : Nat) (fs : List Field) :=
  liftTel n 0 (types d p fs)

theorem fields_length (d : InductDecl) (p : Policy) (n : Nat) (fs : List Field) :
    (fields d p n fs).length = fs.length :=
  (length_liftTel ..).trans (types_length ..)

theorem at_fields (stage : Data t r) (entry : (j,c) ∈ r.d.ctors)
    (p : Policy) (Δ : List Expr) :
    (familyJ t r.safety).TelWF (p.arity r.d) (Δ ++ params r.d p)
      (fields r.d p Δ.length c.fields) := by
  have original := field_domains (stage.constructor entry).1
  have moved := reindex_domains (d := r.d) p original
  rw [List.map_reverse,List.map_map] at moved
  exact TelescopeMovement.shift_domains stage.closed (TelescopeMovement.insert _ Δ) moved

/-- All information needed at the point where a recursive field is
supplied, without choosing between an induction hypothesis and a call. -/
structure InstanceAt (t : Theory) (s : DefinitionSafety)
    (d : InductDecl) (p : Policy) (Γ : List Expr) (n nf i : Nat)
    (xs : List Expr) (j : Nat) (args : List Expr) : Prop where
  bound : j < d.ntypes
  domains : (familyJ t s).TelWF (p.arity d) Γ (under n nf i (xs.map (p.liftLevels d)))
  indicesTyped : (familyJ t s).ArgsWF (p.arity d)
    ((under n nf i (xs.map (p.liftLevels d))).reverse ++ Γ)
    (raised n nf i xs.length (args.map (p.liftLevels d)))
    (liftTel (xs.length+nf+n) 0 (indices d p j))
  element :
    let obj := subject nf i xs.length
    familyJ t s (p.arity d) ((under n nf i (xs.map (p.liftLevels d))).reverse ++ Γ)
      obj obj (((base d p j).liftN (xs.length+nf+n)).appN
        (raised n nf i xs.length (args.map (p.liftLevels d))))

theorem recover (closed : EnvClosed t.visible t.equations)
    (wf : FieldsWF (familyJ t s) d d.params.reverse fs marked)
    (hit : (i,xs,j,args) ∈ InductDecl.recFields fs) (p : Policy) (Δ : List Expr) :
    InstanceAt t s d p (total (params d p) Δ (types d p fs)) Δ.length fs.length i xs j args := by
  obtain ⟨pos,kind⟩ := InductDecl.mem_recFields hit
  change i < fs.length at pos
  change fs[i].kind = .recursive xs j args at kind
  have body := (domain_at wf pos).2.2.2
  rw [kind] at body
  obtain ⟨bound,tel,values,_,_,defn⟩ := body
  have length : (((fs.take i).map Field.type).reverse ++ d.params.reverse).length - d.nparams = i := by
    simp [InductDecl.nparams,List.length_take,Nat.min_eq_left (Nat.le_of_lt pos)]
  rw [length] at values defn
  let ts := types d p fs
  have width : ts.length = fs.length := types_length ..
  have early : i < ts.length := width.symm ▸ pos
  have aligned :
      (((fs.take i).map Field.type).reverse ++ d.params.reverse).map (p.liftLevels d) =
        (ts.take i).reverse ++ params d p := by
    simp only [ts,types,params,List.map_append,List.map_reverse,List.map_take,List.map_map,
      Function.comp_def]
  have doms := reindex_domains (d := d) p tel
  have actual := reindex_arguments (d := d) p values
  have result := reindex (d := d) p defn
  rw [aligned] at doms result
  rw [List.map_append,aligned,List.map_reverse] at actual
  have domains := TelescopeSegments.telescope closed Δ (Nat.le_of_lt early) doms
  unfold Recursors.Policy.liftLevels at actual
  rw [MotiveSpecialization.liftTel_map,show i+xs.length = i+(xs.map (p.liftLevels d)).length by simp] at actual
  have argsHere := TelescopeSegments.arguments (ys := xs.map (p.liftLevels d))
    closed Δ (Nat.le_of_lt early) (indices d p j) actual
  have term : ts[i] = p.liftLevels d fs[i].type := by simp [ts,types]
  rw [← term] at result
  have applied : p.liftLevels d (forallTel xs (d.typeApp j (i+xs.length) args)) =
      forallTel (xs.map (p.liftLevels d))
        (((base d p j).liftN (i + (xs.map (p.liftLevels d)).length)).appN
          (args.map (p.liftLevels d))) := by
    rw [List.length_map,← MotiveTyping.at_indices]
    exact instL_forallTel _ _ _
  rw [applied] at result
  have elem := TelescopeSegments.application closed Δ early (xs.map (p.liftLevels d))
    (args.map (p.liftLevels d)) (base d p j) (u := fs[i].level.inst (p.levels d)) result
  rw [width] at domains
  rw [width,List.length_map] at elem
  rw [width,List.length_map] at argsHere
  exact ⟨bound,domains,argsHere,elem⟩


open MotiveTyping (context)

def hypotheses (d : InductDecl) (p : Policy) (fs : List Field) :=
  (InductDecl.recFields fs).map (p.recursiveField d false fs.length)

theorem hypothesis (closed : EnvClosed t.visible t.equations)
    (wf : FieldsWF (familyJ t s) d d.params.reverse fs marked)
    (hit : (i,xs,j,args) ∈ InductDecl.recFields fs) (p : Policy) :
    (familyJ t s).IsType (p.arity d) (context d p (fields d p d.ntypes fs).reverse)
      (p.recursiveField d false fs.length (i,xs,j,args)) := by
  have data := recover closed wf hit p (p.motives d).reverse
  unfold total at data
  rw [List.length_reverse,MotiveTyping.amount,← List.append_assoc] at data
  let values := under d.ntypes fs.length i (xs.map (p.liftLevels d))
  let before := (fields d p d.ntypes fs).reverse
  have size : (values.reverse ++ before).length = xs.length + fs.length := by
    simp [values,before,under,fields_length]
  have result := MotiveTyping.use (Γ := values.reverse ++ before) (p := p) (d := d)
    (U := p.arity d) (s := s) (t := t) (args := raised d.ntypes fs.length i xs.length
      (args.map (p.liftLevels d))) (x := subject fs.length i xs.length) data.bound
  rw [size] at result
  have applyIt := result (by
    simpa only [values,before,fields,context,List.append_assoc] using data.indicesTyped)
    (by simpa only [values,before,fields,context,List.append_assoc] using data.element)
  rw [MotiveTyping.target] at applyIt
  have whole := FamilyDomains.close data.domains
    (B := ((MotiveTyping.variableAt d j (xs.length + fs.length)).appN
      (raised d.ntypes fs.length i xs.length (args.map (p.liftLevels d)))).app
        (subject fs.length i xs.length))
    ⟨_,by simpa only [Judgment.HasType,values,before,fields,context,List.append_assoc] using applyIt⟩
  simpa only [Policy.recursiveField,Bool.false_eq_true,ite_false,List.length_map,context,
    values,before,fields,subject,under,raised,MotiveTyping.variableAt] using whole

theorem all (closed : EnvClosed t.visible t.equations)
    (wf : FieldsWF (familyJ t s) d d.params.reverse fs marked) (p : Policy) :
    (familyJ t s).TelWF (p.arity d) (context d p (fields d p d.ntypes fs).reverse)
      (indepTel 0 (hypotheses d p fs)) := by
  refine TelescopeMovement.independent (Γ := context d p (fields d p d.ntypes fs).reverse)
    (xs := hypotheses d p fs) closed ?_ []
  intro X present
  obtain ⟨⟨a,xs,b,is⟩,found,rfl⟩ := List.mem_map.mp present
  exact hypothesis closed wf found p

end Mettapedia.Languages.Lean.Spec.RecursivePremise
