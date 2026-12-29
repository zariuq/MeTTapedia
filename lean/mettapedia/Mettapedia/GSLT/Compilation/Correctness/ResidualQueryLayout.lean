module

public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.GSLT.Compilation.Correctness.RequestInputs

/-!
# Layout of an issued condition

A generated query contributes an addressable input but never a capture.
Compute the binding sites without its columns, and perform occurrence
lookup on the complete lowered row. The original source is unnecessary,
including for unaddressed applications under nested quantifiers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction OrderedQueries

namespace Scoped

open ScopedPremiseCorrespondence
open ReferenceStep (Address Frame Inputs)
open DeclaredInstantiation (bindingArguments?)

variable (k : Nat)

/-- A generated relation never captures a quantified body's variables.
Its subject is still present in the declaration for address lookup. -/
def captureSite : Premise → Premise
  | .relationQuery label args =>
    if (read? k label).isSome then .relationQuery label [] else .relationQuery label args
  | other => other

theorem nested {p : Premise} (safe : avoids k p) (f : Frame) (xs x : String) :
    Inputs.schematic.localSites f xs x (captureSite k (lower k p)) =
      Inputs.schematic.localSites f xs x p := by
  cases p with
  | freshness c =>
    simp only [lower, captureSite, read_key, Option.isSome_some, ite_true]
    rfl
  | relationQuery label args =>
    have plain : read? k label = none := safe (label,args.length) List.mem_cons_self
    simp [lower,captureSite,plain]
  | _ => rfl


namespace Layout

def address (a : Address) : Address := {a with rule := rule k a.rule}

def frame (f : Frame) : Frame := {f with address := f.address.map (address k)}

theorem bound (r : RewriteRule) (b : RuleBindingSpec) (d : Nat) (x : String) :
    bindingArguments? (rule k r) b d x = bindingArguments? r b d x := by
  simp only [bindingArguments?,OrderedQueries.arguments]
  rfl

theorem binding (a : Address) (x : String) (d : Nat) :
    (address k a).binding? x d = a.binding? x d := by
  simp only [Address.binding?,address,bound]

theorem passage (sites : Pattern) (a : Option Address) (i : Nat) (received : Bool)
    (x : String) (path : List Nat) (d : Nat) :
    ReferenceStep.atUse sites (a.map (address k)) i received x path d =
      ReferenceStep.atUse sites a i received x path d := by
  cases a with
  | none => rfl
  | some a =>
    simp only [ReferenceStep.atUse,Option.map_some,binding]
    simp only [address,OrderedQueries.arguments]

theorem parameter (f : Frame) (x : String) (d : Nat) :
    (frame k f).parameter x d = f.parameter x d := by
  simp only [Frame.parameter,frame]
  cases f.address with
  | none => rfl
  | some a =>
    simp only [Option.map_some,binding]
    rfl

theorem annotation (f : Frame) :
    ScopedPatterns.parameterAt (frame k f) = ScopedPatterns.parameterAt f := by
  funext x path d
  simp only [ScopedPatterns.parameterAt,parameter]

theorem operand (f : Frame) (op : ReferenceStep.Passage) :
    ScopedPatterns.operand (frame k f) op = ScopedPatterns.operand f op := by
  cases op <;> simp only [ScopedPatterns.operand,annotation]

theorem forward (f : Frame) (i : Nat) : (frame k f).forward i = f.forward i :=
  funext fun _ => funext fun _ => funext fun _ => passage k _ _ _ _ _ _ _

theorem backward (f : Frame) (i : Nat) : (frame k f).backward i = f.backward i :=
  funext fun _ => funext fun _ => funext fun _ => passage k _ _ _ _ _ _ _

theorem send (f : Frame) (i : Nat) :
    ScopedPatterns.sendAt (frame k f) i = ScopedPatterns.sendAt f i := by
  funext x path d
  simp only [ScopedPatterns.sendAt,forward,operand]

theorem cell (f : Frame) (i : Nat) :
    ScopedPatterns.cell (frame k f) i = ScopedPatterns.cell f i := by
  funext x path d
  simp only [ScopedPatterns.cell,forward,backward,operand]

theorem request (f : Frame) (d : Nat) (s : Pattern) :
    ScopedPatterns.request .schematic (frame k f) d s = ScopedPatterns.request .schematic f d s := by
  simp only [ScopedPatterns.request,send]
  cases f with
  | mk sites a depth => cases a <;> rfl

theorem reply (f : Frame) (d : Nat) (t : Pattern) :
    ScopedPatterns.replyPattern .schematic (frame k f) d t = ScopedPatterns.replyPattern .schematic f d t := by
  simp only [ScopedPatterns.replyPattern,cell]
  cases f with
  | mk sites a depth => cases a <;> rfl

theorem level (f : Frame) (p : Premise) :
    Inputs.schematic.level (frame k f) p = Inputs.schematic.level f p := by
  cases f with
  | mk sites a depth => cases a <;> rfl

theorem step (f : Frame) (p : Premise) (context : Option (List TypeExpr × TypeExpr)) (s t : Pattern) :
    RequestInputs.stepPort .schematic (frame k f) (Inputs.schematic.level (frame k f) p) context s t =
      RequestInputs.stepPort .schematic f (Inputs.schematic.level f p) context s t := by
  simp only [RequestInputs.stepPort,level,request,reply]

theorem field (f : Frame) (i : Nat) (p : Pattern) :
    ScopedPatterns.atField (frame k f) i p = ScopedPatterns.atField f i p := by
  cases p <;> simp only [ScopedPatterns.atField,forward,backward,operand,cell] <;> rfl

theorem fields (f : Frame) (i : Nat) (ps : List Pattern) :
    ScopedPatterns.ports (frame k f) i ps = ScopedPatterns.ports f i ps := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => simp only [ScopedPatterns.ports,field,send,ih]; rfl

theorem columns (f : Frame) (ps : List Pattern) :
    ScopedPatterns.columns (some (frame k f)) ps = ScopedPatterns.columns (some f) ps := by
  simp only [ScopedPatterns.columns,fields]

theorem prepare (f : Frame) (p : Pattern) :
    ReferenceStep.Guard.Support.prepare (frame k f) p =
      Prod.map id (frame k) (ReferenceStep.Guard.Support.prepare f p) := by
  cases f with
  | mk sites a d => cases a <;> rfl

theorem next (f : Frame) :
    Inputs.schematic.next (frame k f) = frame k (Inputs.schematic.next f) := by
  cases f with
  | mk sites a d => cases a <;> rfl

theorem localSites (f : Frame) (xs x : String) (body : Premise) :
    Inputs.schematic.localSites (frame k f) xs x body =
      frame k (Inputs.schematic.localSites f xs x body) := by
  cases f with
  | mk sites a d => cases a <;> rfl

def masked (r : RewriteRule) : RewriteRule :=
  {r with premises := r.premises.map (captureSite k)}

def start (r : RewriteRule) : Frame :=
  ⟨Inputs.schematic.sites (masked k r), Address.start r, 0⟩

private theorem next_site {p : Premise} (safe : avoids k p) (xs : List Pattern) :
    Inputs.inputSites (captureSite k (lower k p)) ++
        ReferenceStep.premiseSites xs (captureSite k (lower k p)) =
      Inputs.inputSites p ++ ReferenceStep.premiseSites xs p := by
  cases p with
  | freshness c =>
    simp only [lower,captureSite,read_key,Option.isSome_some,ite_true]
    rfl
  | relationQuery label args =>
    have plain : read? k label = none := safe (label,args.length) List.mem_cons_self
    simp [lower,captureSite,plain]
  | _ => rfl

theorem sitesOf (xs : Pattern) (ps : List Premise) (safe : ∀ p ∈ ps, avoids k p) :
    Inputs.schematic.sitesOf xs ((ps.map (lower k)).map (captureSite k)) =
      Inputs.schematic.sitesOf xs ps := by
  let extend := fun seen p => seen ++ Inputs.inputSites p ++ ReferenceStep.premiseSites seen p
  have fold (base : List Pattern) :
      ((ps.map (lower k)).map (captureSite k)).foldl extend base = ps.foldl extend base := by
    induction ps generalizing base with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons,List.map_cons,List.foldl_cons,List.foldl_cons]
      have h : extend base (captureSite k (lower k p)) = extend base p := by
        simp only [extend,List.append_assoc,next_site k (safe _ List.mem_cons_self)]
      rw [h]
      exact ih (fun q h => safe q (List.mem_cons_of_mem _ h)) _
  exact congrArg (Pattern.apply "") (fold [xs])

theorem sites (r : RewriteRule) (safe : ∀ p ∈ r.premises, avoids k p) :
    Inputs.schematic.sites (masked k (rule k r)) = Inputs.schematic.sites r := by
  simp only [Inputs.sites,masked,rule,ReferenceStep.dependencySites,List.isEmpty_map,
    sitesOf k r.left r.premises safe]
  rfl

theorem start_exact (r : RewriteRule) (safe : ∀ p ∈ r.premises, avoids k p) :
    start k (rule k r) = frame k (Inputs.schematic.start r) := by
  simp only [start,sites k r safe,frame,Inputs.start]
  cases b : r.bindings with
  | none => simp [Address.start,rule,b]
  | some spec =>
    simp only [Address.start,rule,b,List.isEmpty_map]
    split <;> first | rfl | split <;> simp [address,rule,b]

theorem entry (r : RewriteRule) :
    ScopedPatterns.entry .schematic (rule k r) = ScopedPatterns.entry .schematic r := by
  have eq : ScopedPatterns.leftSlot .schematic (rule k r) = ScopedPatterns.leftSlot .schematic r := by
    funext x path d
    cases b : r.bindings with
    | none => simp [ScopedPatterns.leftSlot,rule,b]
    | some spec =>
      have same : (rule k r).bindings = some spec := b
      simp only [ScopedPatterns.leftSlot,ScopedPatterns.capture,bound,OrderedQueries.arguments,b,same]
      rfl
  rw [ScopedPatterns.entry,eq]
  rfl

/-- Checked declarations cover every parameter and their occurrence
arguments are ground. Only later, computed source applications need
the final environment to determine an argument. -/
theorem static_result {r : RewriteRule} {b : RuleBindingSpec} (ok : admittedFor r b) :
    ReferenceStep.computedResult r b = false := by
  have explicit (x : String) : implicitCapture r b x = false := by
    have coverage := ok
    simp only [admittedFor,Bool.and_eq_true] at coverage
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [implicitCapture,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨v,present,same⟩ := List.any_eq_true.mp h.1.1
    have given := List.all_eq_true.mp coverage.1.2 v present
    rw [beq_iff_eq.mp same] at given
    exact Bool.eq_false_iff.mp h.1.2 given
  simp [ReferenceStep.computedResult,List.any_eq_false,explicit]
  intro _ o member _
  exact ScopedRuleMatching.admitted_occurrence_arguments_free r b ok o member

def result (r : RewriteRule) : ScopedPatterns.Result :=
  let places := Inputs.schematic.sites (masked k r)
  match r.bindings with
  | none => .move (ScopedPatterns.lowerAt (ScopedPatterns.moved places) [] 0 r.right)
  | some spec =>
    .apply (ScopedPatterns.depths places)
      (ScopedPatterns.lowerAt (ScopedPatterns.application r spec places) [] 0 r.right)

theorem application (r : RewriteRule) (b : RuleBindingSpec) (slots : Pattern) :
    ScopedPatterns.application (rule k r) b slots = ScopedPatterns.application r b slots := by
  funext x path d
  simp only [ScopedPatterns.application,bound,OrderedQueries.arguments]

theorem result_exact (r : RewriteRule) (safe : ∀ p ∈ r.premises, avoids k p)
    {b : RuleBindingSpec} (found : r.bindings = some b) (ok : admittedFor r b) :
    result k (rule k r) = RequestInputs.result .schematic r := by
  have after : (rule k r).bindings = some b := found
  simp only [result,RequestInputs.result,sites k r safe,found,after,static_result ok,
    Bool.false_eq_true,ite_false,application]
  rfl

#print axioms start_exact
#print axioms result_exact
#print axioms prepare
#print axioms entry
#print axioms columns

end Layout

end Scoped

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries
