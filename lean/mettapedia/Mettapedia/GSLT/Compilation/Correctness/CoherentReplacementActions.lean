module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacements
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementPositions

/-!
# Execution of a replacement plan

The rule used by the executable interpreter specializes the positions
computed by the declaration reader. Both permutation and packing give
the same pattern as the typed map. A selected step can use the linear
address interpreter precisely in the permutation case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.Replacement

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Ctx Term Args MetaArity DerivedSigMor ContextualAssignment
  castArgsArity bind bind_id mapArities withMetas)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
open Mettapedia.GSLT.LanguageDef.ModuleSource (namedArguments? checkReplacementTyping_packed)
open Mettapedia.GSLT.Control.OperatorTemplates (term Linear position lookup locatedAt found)
open CompilationMorphisms (RealizesAction)
open ReplacementInterpretations (Image)

variable {b : List (String × Nat)}
  {d : String → MetaArity (aritySignature b)} {Γ : Ctx (aritySignature b)}

private theorem size : ∀ {as : List (MetaArity (aritySignature b))}
    (xs : Args (signature (aritySignature b) d) as Γ), (readbackArgs xs).length = as.length
  | _, .nil => rfl
  | _, .cons _ xs => congrArg Nat.succ (size xs)

private theorem slot : ∀ {n : Nat}
    (xs : Args (signature (aritySignature b) d) (List.replicate n ([],())) Γ) (i : Fin n),
    (readbackArgs xs)[i.val]? =
      some (readbackTerm (DerivedSigMor.slots xs ⟨i.val, by simp⟩))
  | 0, _, i => Fin.elim0 i
  | _+1, .cons _ _, ⟨0,_⟩ => rfl
  | _+1, .cons _ xs, ⟨i+1,hi⟩ => slot xs ⟨i,Nat.lt_of_succ_lt_succ hi⟩

private theorem slot_fill {n : Nat}
    (xs : Args (signature (aritySignature b) d) (List.replicate n ([],())) Γ) (i : Fin n) :
    readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
      (DerivedSigMor.relabel d (unitSlot (declared := b) i))) =
        (readbackArgs xs)[i.val]?.getD (.bvar i.val) := by
  have empty {bs : Ctx (aritySignature b)} (e : bs = [])
      (values : Args (signature (aritySignature b) d) (bs.map fun s => ([],s)) Γ)
      (x : Term (signature (aritySignature b) d) (bs ++ Γ) ()) :
      readbackTerm (bind (ContextualAssignment.joinSub
        (Mettapedia.OSLF.Binding.argsToSub values) (fun _ z => Term.var z)) x) = readbackTerm x := by
    subst bs
    exact congrArg readbackTerm (bind_id x)
  rw [slot xs i]
  simp only [DerivedSigMor.fill, unitSlot, metaSlotTerm, castTermSort, DerivedSigMor.relabel,
    ContextualAssignment.instantiate, ContextualAssignment.apply, Option.getD_some]
  exact empty (by simp [List.get_eq_getElem]) _ (DerivedSigMor.slots xs ⟨i.val, by simp⟩)

private theorem spine {n : Nat}
    (xs : Args (signature (aritySignature b) d) (List.replicate n ([],())) Γ) :
    ∀ ps : List (Fin n),
      readbackArgs (DerivedSigMor.fillArgs (DerivedSigMor.slots xs)
        (DerivedSigMor.relabelArgs d (unitSlotArgs (declared := b) ps))) =
          ps.map fun i => (readbackArgs xs)[i.val]?.getD (.bvar i.val)
  | [] => rfl
  | i::ps => congrArg₂ List.cons (slot_fill xs i) (spine xs ps)

private theorem spine_as {n : Nat}
    (xs : Args (signature (aritySignature b) d) (List.replicate n ([],())) Γ)
    (ps : List (Fin n)) {as : List (MetaArity (aritySignature b))}
    (e : List.replicate ps.length ([],()) = as) :
    readbackArgs (DerivedSigMor.fillArgs (DerivedSigMor.slots xs)
      (DerivedSigMor.relabelArgs d (castArgsArity
        (T := withMetas (aritySignature b) (List.replicate n ([],()))) e (unitSlotArgs ps)))) =
          ps.map fun i => (readbackArgs xs)[i.val]?.getD (.bvar i.val) := by
  subst as
  exact spine xs ps

variable {old new : GrammarRule} (plan : Image old new)

private theorem expression (ok : ∀ k, (new.label,k) ∈ b → new.params.length = k)
    (xs : Args (signature (aritySignature b) d) (List.replicate old.params.length ([],())) Γ) :
    readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
      (DerivedSigMor.relabel d (replacementErasedTemplate plan ok))) =
        .apply new.label (plan.assign (readbackArgs xs)) := by
  cases plan with
  | permute os ns hOld _ _ _ _ ps _ _ _ =>
    let ps' : List (Fin old.params.length) :=
      ps.map fun i => ⟨i.val, paramSlots_length hOld ▸ i.isLt⟩
    unfold replacementErasedTemplate
    apply congrArg (Pattern.apply new.label)
    exact (spine_as xs ps' _).trans (by unfold ps'; rw [List.map_map]; rfl)
  | pack k elem _ _ _ _ hOld _ =>
    unfold replacementErasedTemplate
    refine (congrArg readbackTerm (fill_castTemplateSlots (U := aritySignature b)
      (M := List.replicate 2 ([],())) (s := ()) _ xs _)).trans ?_
    generalize seen : castArgsArity _ xs = ys
    have same : readbackArgs ys = readbackArgs xs := by rw [← seen, readbackArgs_castArgsArity]
    rw [← same]
    match ys with
    | .cons x (.cons y .nil) =>
      let pair := Args.cons (bs := []) x (Args.cons (bs := []) y .nil)
      exact congrArg (fun terms => Pattern.apply new.label [.collection k terms none])
        (congrArg₂ List.cons (slot_fill (n := 2) pair ⟨0,by decide⟩)
          (congrArg (fun p => [p]) (slot_fill (n := 2) pair ⟨1,by decide⟩)))

variable {r : List GrammarRule}
  (selected : ∀ i : Fin r.length, (r.get i).label = old.label → r.get i = old)
  (present : (old.label, old.params.length) ∈ declaredArities r)
  (fresh : ∀ x ∈ r, x.label = new.label → x.label = old.label)

theorem realizes :
    RealizesAction (replacementErasedMor r old new plan present fresh) plan.action where
  sort_id := rfl
  on_lambda {_ name} xs := readback_fill_strict_op (.lambda name) xs
  on_multiLambda {_ n names} xs := readback_fill_strict_op (.multiLambda n names) xs
  on_subst xs := readback_fill_strict_op .subst xs
  on_collection {_ k n rest} xs := readback_fill_strict_op (.collection k n rest) xs
  on_apply := by
    intro Δ op n ok xs
    dsimp only [replacementErasedMor, replacementErasedOpTemplate]
    by_cases label : op = old.label
    · subst op
      have count : (readbackArgs xs).length = old.params.length := by
        have mem : (old.label, old.params.length) ∈ replacementSourceArities r old new := by
          unfold replacementSourceArities
          split
          · exact present
          · exact List.mem_cons_of_mem _ present
        rw [size]
        simp [aritySignature,arityOpArity,mapArities,ok _ mem]
      erw [dite_eq_left rfl, plan.selects _ count, fill_castTemplateSlots, expression]
      erw [readbackArgs_castArgsArity]
      rfl
    · erw [dite_eq_right label, plan.retains label]
      exact readback_fill_strict_op (.apply op n _) xs

theorem readback (table : consistent r)
    {v : String → ValueSort} {Γ : List ValueSort} {s : ValueSort} (x : Term (Scoped r v) Γ s) :
    let I := SourceInterpretation.ofReplacement r old new plan selected present fresh
    pattern (v := v) (act I.typed x) = term plan.action (pattern x) ∧
      I.applyPattern (pattern x) = .ok (pattern (v := v) (act I.typed x)) := by
  let coh := OnGenerators.ofReplacement plan selected present fresh table
  let real := (realizes plan present fresh).toRealizesPattern
  exact ⟨coh.readback real x, coh.applyErased_eq real x⟩

section Addresses

open Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementOccurrences (child)
open Mettapedia.GSLT.Control.OperatorTemplates (find field)
open ReplacementInterpretations (parameters)

private theorem find_marker {n : Nat} (i : Nat) (ps : List (Fin n)) :
    (ps.map (fun p => Pattern.bvar p.val)).findIdx? (· == Pattern.bvar i) =
      ps.findIdx? (fun p => p.val == i) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.findIdx?_cons, ih]

private theorem marker_route {n m : Nat} (e : n = m) (ps : List (Fin n)) (i : Nat) :
    child (fun xs => ps.map fun p => xs[p.val]?.getD (.bvar p.val)) m i =
      (ps.findIdx? (fun p => p.val == i)).map fun j => [j] := by
  subst m
  have markers : (ps.map fun p => (parameters n)[p.val]?.getD (.bvar p.val)) =
      ps.map fun p => Pattern.bvar p.val := by
    apply List.map_congr_left
    intro p _
    simp [parameters, p.isLt]
  unfold child
  dsimp only
  unfold parameters at markers
  rw [markers]
  split
  · rename_i k xs rest eq
    cases ps <;> simp at eq
  · rw [find_marker]
    cases ps.findIdx? (fun p => p.val == i) <;> rfl

/-- The index found in the named argument list is the executable address,
including on an occurrence whose neighbors have identical values. -/
theorem named_route (named : namedArguments? old new) (i : Nat) (lt : i < old.params.length) :
    plan.childPath i = some (position plan.action old.label old.params.length i) := by
  refine Eq.trans ?_ (plan.same_position named i lt)
  cases plan with
  | permute _ _ ok _ _ _ _ ps _ _ _ => exact (marker_route (paramSlots_length ok) ps i).symm
  | pack _ _ _ _ no _ _ _ => exact (Bool.false_ne_true (no.symm.trans named)).elim

/-- Packing has a meaningful path through a collection. The linear
application interpreter only follows application arguments. -/
theorem linear_iff : Linear plan.action ↔ namedArguments? old new := by
  refine ⟨?_, plan.linear_action⟩
  intro linear
  by_contra notNamed
  have no := Bool.eq_false_iff.mpr notNamed
  obtain ⟨_,_,_,shape,pack⟩ := plan.packed no
  have two := (checkReplacementTyping_packed plan.typed no shape).2.1
  have issued : lookup plan.action old.label old.params.length = some plan.rule := by
    simp [lookup, Image.action, Image.rule]
  have visit := found (locatedAt linear (i := 0) (by rw [two]; decide) issued).1
  have absent : find 0 plan.body = none := by
    rw [Image.body,pack,find,field]
    split <;> rfl
  cases absent.symm.trans visit

theorem routes (named : namedArguments? old new) :
    OnSlots (SourceInterpretation.ofReplacement r old new plan selected present fresh) plan.action := by
  have mem : (old.label, old.params.length) ∈ replacementSourceArities r old new := by
    unfold replacementSourceArities
    split
    · exact present
    · exact List.mem_cons_of_mem _ present
  constructor
  · intro row rowMem
    obtain rfl := List.mem_singleton.mp rowMem
    exact mem
  · intro op n ok i lt
    by_cases label : op = old.label
    · subst op
      have len := ok _ mem
      subst n
      simpa only [SourceInterpretation.ofReplacement, ↓reduceIte] using named_route plan named i lt
    · simp [SourceInterpretation.ofReplacement,label,position,lookup,Image.action,Image.rule,Ne.symm label]

end Addresses

#print axioms realizes
#print axioms readback
#print axioms routes
#print axioms linear_iff

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.Replacement
