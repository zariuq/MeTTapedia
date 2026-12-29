module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordPortRules
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordGuestReadback
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordGuestWire
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSestoft

/-! # Register-independent readback of generated local strategy frames

The constructor signature fixes every sibling slot and binder wrapper.
The push, test and return templates save a hole and restore the specified
child there. Register spelling can vary bijectively within each rule.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Frames
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax

def vars : Atom → List String
  | .var x => [x]
  | .expression xs => xs.attach.flatMap fun x => vars x.val
  | _ => []
termination_by a => sizeOf a
decreasing_by have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

def rename (f : String → String) : Atom → Atom
  | .var x => .var (f x)
  | .expression xs => .expression (xs.attach.map fun x => rename f x.val)
  | a => a
termination_by a => sizeOf a
decreasing_by have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

/-- Only variable spelling changes; names of terms, fields and modes are
data and retain their exact representation. -/
def canonical (a : Atom) : Atom := rename (fun x => toString ((vars a).idxOf x)) a

private theorem rename_back (f g : String → String) (a : Atom) (recover : ∀ x ∈ vars a, g (f x) = x) :
    rename g (rename f a) = a := by
  cases a with
  | var x => simp [rename,recover x (by simp [vars])]
  | symbol s => simp [rename]
  | grounded v => simp [rename]
  | expression xs =>
    rw [rename,rename]
    congr 1
    apply List.ext_getElem (by simp)
    intro i within old
    simp only [List.getElem_map,List.getElem_attach]
    apply rename_back
    intro x member
    apply recover
    rw [vars,List.mem_flatMap]
    exact ⟨⟨xs[i],List.getElem_mem old⟩,List.mem_attach ..,member⟩
termination_by sizeOf a
decreasing_by
  subst_vars
  have := List.sizeOf_lt_of_mem (List.getElem_mem old)
  simp_wf
  omega

theorem canonical_reversible (a : Atom) :
    ∃ restore : String → String, rename restore (canonical a) = a := by
  let names := vars a
  let restore (s : String) := ((names[s.toNat?.getD names.length]?).getD s)
  refine ⟨restore,rename_back _ _ a ?_⟩
  intro x mem
  have bound : names.idxOf x < names.length := List.idxOf_lt_length_iff.mpr mem
  simp [restore,names,List.getElem?_eq_getElem bound,List.getElem_idxOf]

/-- Simultaneous substitution into a first-order Transform schema. -/
def substitute (σ : String → Atom) : Atom → Atom
  | .var x => σ x
  | .expression xs => .expression (xs.attach.map (fun x => substitute σ x.val))
  | a => a
termination_by a => sizeOf a
decreasing_by have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

@[simp] theorem substitute_var (σ : String → Atom) (x) : substitute σ (.var x) = σ x := by rw [substitute]
@[simp] theorem substitute_symbol (σ : String → Atom) (x) : substitute σ (.symbol x) = .symbol x := by simp [substitute]
@[simp] theorem substitute_form (σ : String → Atom) (tag : String) (xs : List Atom) :
    substitute σ (Publication.form tag xs) = Publication.form tag (xs.map (substitute σ)) := by
  simp [Publication.form,substitute,List.map_attach_eq_pmap]

private theorem substitute_rename (σ : String → Atom) (f : String → String) (a : Atom) :
    substitute σ (rename f a) = substitute (σ ∘ f) a := by
  cases a with
  | var | symbol | grounded => simp [substitute,rename,Function.comp_def]
  | expression xs =>
    rw [rename,substitute,substitute]
    congr 1
    apply List.ext_getElem (by simp)
    intro i good old
    simp only [List.getElem_map,List.getElem_attach]
    have within : i < xs.length := by simpa using old
    exact substitute_rename σ f xs[i]
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem (List.getElem_mem within); simp_wf; omega

private def Instances (a : Atom) : Set Atom := Set.range (fun σ => substitute σ a)

private theorem rename_subset (f : String → String) (a : Atom) : Instances (rename f a) ⊆ Instances a := by
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ ∘ f,(substitute_rename ..).symm⟩

private theorem canonical_instances (a : Atom) : Instances (canonical a) = Instances a := by
  apply Set.Subset.antisymm (rename_subset _ _)
  obtain ⟨restore,eq⟩ := canonical_reversible a
  have back := rename_subset restore (canonical a)
  rwa [eq] at back

def frameRow : Atom → Bool
  | .expression (.symbol "transform" :: .symbol label :: _) =>
    ["words.push.","words.pop.","words.guard."].any (fun stem => label.startsWith stem)
  | _ => false

def expected (p : Program) := p.presentation.terms.zipIdx.flatMap fun (g,number) =>
  (List.finRange g.params.length).flatMap (PortRules.port g number)

def check (p : Program) (text : List Atom) :=
  decide (((text.filter frameRow).map canonical).Perm ((expected p).map canonical))

/-- The selected native rows cover each entire expected push, pop and
guard body with the same occurrence count, modulo register spelling. -/
theorem counts {p : Program} {text : List Atom} (checked : check p text = true) (template : Atom) :
    ((text.filter frameRow).map canonical).count (canonical template) =
    ((expected p).map canonical).count (canonical template) := by
  unfold check at checked
  exact (of_decide_eq_true checked).count_eq _

/-- The entire public export, including all data and transfers. -/
def completeProgram (p : Program) (n : Beta.Names) : Option (List Atom) := do
  let guest ← Guest.Wire.rules n
  return [Protocol.betaFact n] ++ Inventory.expectedPlans p ++ expected p ++
    Protocol.rules ++ [Protocol.tryRule n] ++ guest

def checkComplete (p : Program) (n : Beta.Names) (rows : List Atom) : Bool :=
  (completeProgram p n).any (fun generated => decide ((rows.map canonical).Perm (generated.map canonical)))

theorem checkComplete_iff (p : Program) (n : Beta.Names) (rows : List Atom) : checkComplete p n rows = true ↔
    ∃ generated, completeProgram p n = some generated ∧ (rows.map canonical).Perm (generated.map canonical) := by
  cases h : completeProgram p n <;> simp [checkComplete,h]

/-- A controller may issue helper demands. Only the helper program may
produce its answers and intermediate stages. A register-valued output is
checked separately by the saved-continuation invariant. -/
def requestOnly (p : List Uniform.DemandTransformation.Clause) : Atom → Bool
  | .var _ => true
  | .expression (.symbol h :: _) => match Guest.Readback.portKind p h with
    | none | some .request => true
    | _ => false
  | _ => false

def checkWriters (n : Beta.Names) (rows : List Atom) := rows.all fun r =>
  Guest.Readback.helper r || (Publication.parse r).any (fun c => requestOnly (Guest.program n) c.output)

/-- The selected program and the exact parsed export share the root test, port transfers, controller and guest substitution library. -/
structure Inspected (p : Program) (n : Beta.Names) (text : String) where
  rows : List Atom
  parsed : Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource text = .ok rows
  plans : Inventory.inspect p n rows = true
  frames : check p rows = true
  complete : checkComplete p n rows = true
  substitution : Guest.Readback.check n rows = true
  publication : Publication.check rows = true
  distinctNames : (rows.filterMap Inventory.ruleName).Nodup
  predecessor : Publication.checkPredecessors rows = true
  writers : checkWriters n rows = true

/-- Every instantiation of an emitted row is an instantiation of a generated
row, and conversely. This includes the reads, optional check and complete
write together under one assignment. -/
theorem Inspected.instances {p n text} (image : Inspected p n text) {generated}
    (made : completeProgram p n = some generated) (row : Atom) :
    (∃ schema ∈ image.rows, ∃ σ, substitute σ schema = row) ↔
      ∃ schema ∈ generated, ∃ σ, substitute σ schema = row := by
  obtain ⟨g,found,permutation⟩ := (checkComplete_iff ..).mp image.complete
  obtain rfl := Option.some.inj (found.symm.trans made)
  have project {xs ys : List Atom} (perm : (xs.map canonical).Perm (ys.map canonical))
      {a} (w : ∃ t ∈ xs, a ∈ Instances t) : ∃ t ∈ ys, a ∈ Instances t := by
    obtain ⟨t,mem,sub⟩ := w
    obtain ⟨u,inside,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem mem))
    exact ⟨u,inside,canonical_instances u ▸ eq.symm ▸ (canonical_instances t).symm ▸ sub⟩
  exact ⟨project permutation,project permutation.symm⟩

private theorem same_member {rows : List Atom} (unique : (rows.filterMap Inventory.ruleName).Nodup)
    {r s : Atom} {key : String} (one : r ∈ rows) (two : s ∈ rows)
    (first : Inventory.ruleName r = some key) (second : Inventory.ruleName s = some key) : r = s := by
  induction rows with
  | nil => cases one
  | cons h tail ih =>
    cases tag : Inventory.ruleName h with
    | none =>
      have clean : (tail.filterMap Inventory.ruleName).Nodup := by simpa [tag] using unique
      rcases List.mem_cons.mp one with rfl | a
      · simp_all
      rcases List.mem_cons.mp two with rfl | b
      · simp_all
      exact ih clean a b
    | some name =>
      obtain ⟨absent,clean⟩ := (by simpa [tag] using unique : name ∉ tail.filterMap Inventory.ruleName ∧ _)
      rcases List.mem_cons.mp one with rfl | a
      · rcases List.mem_cons.mp two with rfl | b
        · rfl
        · obtain rfl := Option.some.inj (tag.symm.trans first)
          exact False.elim (absent (List.mem_filterMap.mpr ⟨s,b,second⟩))
      · rcases List.mem_cons.mp two with rfl | b
        · obtain rfl := Option.some.inj (tag.symm.trans second)
          exact False.elim (absent (List.mem_filterMap.mpr ⟨r,a,first⟩))
        · exact ih clean a b

private theorem Inspected.label_fixed {p n text} (image : Inspected p n text) {r : Atom}
    (member : r ∈ image.rows) (σ : String → Atom) : Inventory.ruleName (substitute σ r) = Inventory.ruleName r := by
  obtain ⟨c,read,_⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp image.publication r member)
  rw [Publication.parsed read]
  cases c <;> simp only [Publication.Cmd.syntax,substitute_form,substitute_symbol,List.map_cons,List.map_nil] <;> rfl

/-- Selection by a physical rule label identifies precisely the joint
instantiations of that one template in a checked public program. -/
theorem Inspected.named_instance {p n text} (image : Inspected p n text) {generated template key}
    (built : completeProgram p n = some generated) (present : template ∈ generated)
    (fixed : ∀ σ, Inventory.ruleName (substitute σ template) = some key)
    {cmd : Atom} (named : Inventory.ruleName cmd = some key) :
    (∃ r ∈ image.rows, ∃ σ, substitute σ r = cmd) ↔ ∃ σ, substitute σ template = cmd := by
  obtain ⟨_,code,perm⟩ := (checkComplete_iff ..).mp image.complete
  obtain rfl := Option.some.inj (built.symm.trans code)
  obtain ⟨src,inside,variant⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map_of_mem present))
  have variants : Instances src = Instances template := by
    rw [←canonical_instances src,variant,canonical_instances template]
  constructor
  · rintro ⟨r,mem,σ,eq⟩
    have rname := (image.label_fixed mem σ).symm.trans (eq ▸ named)
    have sample : substitute Atom.var template ∈ Instances src := variants.symm ▸ (show _ ∈ Instances template from ⟨_,rfl⟩)
    obtain ⟨τ,ground⟩ := sample
    have sname := (image.label_fixed inside τ).symm.trans (ground ▸ fixed Atom.var)
    obtain rfl := same_member image.distinctNames mem inside rname sname
    change cmd ∈ Instances template
    rw [←variants]
    exact ⟨σ,eq⟩
  · intro h
    refine ⟨src,inside,?_⟩
    change cmd ∈ Instances src
    rwa [variants]

def inspectText (p : Program) (n : Beta.Names) (text description : String) : Except String (Inspected p n text) :=
  match parsed : Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource text with
  | .error msg => .error msg
  | .ok rows =>
    if plans : Inventory.inspect p n rows then
      if frames : check p rows then
        if full : checkComplete p n rows then
          if decoded : Guest.Readback.check n rows then
            if pub : Publication.check rows then
              if distinct : (rows.filterMap Inventory.ruleName).Nodup then
                if prior : Publication.checkPredecessors rows then
                  if writers : checkWriters n rows then .ok ⟨rows,parsed,plans,frames,full,decoded,pub,distinct,prior,writers⟩
                  else .error s!"{description}: the controller can write a helper answer or stage"
                else .error s!"{description}: a controller transition fails the single-predecessor check"
              else .error s!"{description}: emitted rule name is ambiguous"
            else .error s!"{description}: a publication lacks its required read"
          else .error s!"{description}: the substitution transfers decode to a different demand program"
        else .error s!"{description}: controller, guest scope rules or initial facts differ"
      else .error s!"{description}: emitted field frames differ"
    else .error s!"{description}: emitted plans or root discriminator differ"

def rootNames (p : Program) (theoryName : String) : Except String Beta.Names := do
  let [r] := p.presentation.rewrites | throw s!"{theoryName}: expected one beta rule"
  let some n := Beta.read r | throw s!"{theoryName}: unrecognized beta rule"
  return n

def verify (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (mode theoryName text : String) :
    Except String (Nat × Nat) := do
  let p ← compileLocal lib d mode (some theoryName)
  let n ← rootNames p theoryName
  let _ ← inspectText p n text s!"{theoryName}.{mode}"
  return ((Inventory.expectedPlans p).length,(expected p).length)

structure CheckedReading (m : Control.Sestoft.Reading) (text : String) where
  functionLast : Bool
  source : SestoftAgreement.Verified m functionLast
  installed : Inspected source.program (SestoftAgreement.names functionLast) text

/-- Check the emitted tables against the very same machine whose finite
and infinite behaviour can be read from the seven independent semantics.
The function field order comes from the source rewrite. -/
def verifyReading (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (m : Control.Sestoft.Reading)
    (theoryName text : String) : Except String (CheckedReading m text) := do
  let p ← compileLocal lib d m.key (some theoryName)
  let n ← rootNames p theoryName
  let source ← SestoftAgreement.qualify m n.functionLast p
  let installed ← inspectText source.program (SestoftAgreement.names n.functionLast) text s!"{theoryName}.{m.key}"
  return ⟨n.functionLast,source,installed⟩

def verifyReadingCounts (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (mode theoryName text : String) :
    Except String (Nat × Nat) := do
  let some m := SestoftAgreement.modes.find? (fun m => m.key == mode) | throw s!"unknown lambda strategy {mode}"
  let inspected ← verifyReading lib d m theoryName text
  let p := inspected.source.program
  return ((Inventory.expectedPlans p).length,(expected p).length)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Frames
