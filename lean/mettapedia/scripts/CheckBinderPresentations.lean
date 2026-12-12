import Mettapedia.GSLT.Compilation.Correctness.ScopedReplyMatching
import Mettapedia.GSLT.Compilation.ModuleAdmission
import Mettapedia.GSLT.Compilation.ComposedTranslationReplay
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import Lean

/-!
Run from the Lean package root. The optional BINDER_ONLY substring selects
files by relative name. Each selected file is read by the module elaborator.
The nominal reading is preserved. Indexed admission, static or positive
interface checks and an origin-qualified application of ComposeOver have
their own entries. A language with no rewrites is reported separately.
A loader diagnostic cannot mask a failed proof replay.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Lean Elab Command
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness.CoreRewrites
open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.Correctness.RightElaborationOfTyping

namespace BinderCensus

abbrev Library := List (String × Mettapedia.GSLT.LanguageDef.ModuleSource.ModuleData)

/-- Resolve each import relative to its own source before building a library.
The internal keys distinguish different files with the same basename. -/
unsafe def load (roots : List System.FilePath) (cache : IO.Ref Library)
    (path : System.FilePath) (active : List String := []) : CommandElabM Mettapedia.GSLT.LanguageDef.ModuleSource.ModuleData := do
  let path ← IO.FS.realPath path
  let key := path.toString
  if let some previous := (← cache.get).lookup key then return previous
  if active.contains key then throwError "cyclic module import"
  let src ← Commands.readModuleText (← IO.FS.readFile path) key
  let mut edges := #[]
  for edge in src.imports do
    let child ← Loader.Resolution.importPath (path.parent.getD ".") edge.file roots
    let id ← IO.FS.realPath child
    let _ ← load roots cache id (key :: active)
    edges := edges.push {edge with file := id.toString}
  let resolved := {src with imports := edges.toList}
  cache.modify ((key, resolved) :: ·)
  return resolved

def reason (l : LanguageDef) (r : RewriteRule) : String := Id.run do
  let some b := r.bindings | return "no-binding-declaration"
  if !sourceBinderRule r then
    for i in List.finRange r.premises.length do
      if !sourceBinderPremise r b i then
        return match r.premises.get i with
        | .scopedStep _ => if (binderEndpoints (r.premises.get i)).isNone then
                              "compound-endpoints" else "premise-spine"
        | .congruence (.fvar _) (.fvar _) => "ordinary-variable-premise"
        | .congruence _ (.fvar _) => "ordinary-computed-input"
        | .congruence .. => "ordinary-structured-result"
        | .forAll .. => "quantified-premise"
        | .relationQuery .. => "relation"
        | .freshness .. => "freshness"
    if !(decide (binderTargets r).Nodup) then return "repeated-output"
    let supplied := fun x => r.left.freeFvarNames.contains x || (binderTargets r).contains x
    if !r.right.freeFvarNames.all supplied then return "free-output-name"
    if !r.right.hasCanonicalBinderMetadata then return "display-name"
    return "unused-declaration"
  if typedBinderRule l r then return "accepted"
  let .apply head _ := r.left | return "unheaded"
  if !RuleBinding.admittedFor r b then return "binding"
  if !RuleBinding.dependencySortsDeclared l b then return "dependency-sort"
  if !(restNames r.left).isEmpty then return "input-rest"
  if !isObjectPattern r.right.eraseBinderMetadata then return "substitution-or-rest"
  if !bagFree r.right then return "bag-or-set"
  if (redexSorts l head).isEmpty then return "unknown-head"
  return "typing"

def safe (text : String) : String :=
  ((text.replace "\n" " ").replace "\t" " ").take 180 |>.toString

def inspectLanguage (explicit : Bool) (file entry : String) (original : LanguageDef) : IO Unit := do
  let kind := if explicit then "inferred" else "binder"
  let l := if explicit then withBindings original else original
  let typed := if explicit then acceptsBindings original else typedBinderLanguage original
  let globalIssue :=
    if !(decide (l.terms.map (·.label)).Nodup) then some "constructor-label"
    else if l.terms.any fun c => (vectorConstructorCandidates l c.category).length > 1 then
      some "ambiguous-vector"
    else none
  let mut counts : Std.HashMap String Nat := {}
  let mut first := globalIssue
  let mut offending := ""
  for r in l.rewrites, authored in original.rewrites do
    let why := if explicit && !sameCapture authored r then "changed-capture" else reason l r
    counts := counts.insert why (counts.getD why 0 + 1)
    if first.isNone && why != "accepted" then
      first := some why
      offending := r.name
  if typed != first.isNone then throw (IO.userError s!"diagnosis disagrees with typedBinderLanguage in {file}")
  let result := first.getD (if l.rewrites.isEmpty then "no-rewrites" else "accepted")
  let histogram := String.intercalate "," (counts.toList.map fun (key,n) => s!"{key}={n}").mergeSort
  IO.println s!"{kind}\t{file}\t{entry}\t{result}\t{l.rewrites.length}\t{safe offending}\t{histogram}"

open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence

/-- Count actual entry clauses and their ports, irrespective of the
additional restrictions of the intrinsically typed presentation.
For one matchable premise-free rule per language ask for the first proof layer and
replay every reply, including alternative matches of that input. -/
def inspectCalls (file entry : String) (l : LanguageDef) : IO Unit := do
  let env := Engine.RelationEnv.empty
  let image := ToTransform.translate env l
  let mut ports := 0
  let mut n := 0
  let mut probe : Option (Nat × RewriteRule) := none
  let mut forms : Std.HashMap String Nat := {}
  for i in List.finRange l.rewrites.length do
    let r := l.rewrites.get i
    let code := image.rules.get i
    let ps := code.tests
    unless ps.length == r.premises.length do throw (IO.userError s!"premise count changed at {r.name}")
    ports := ports + ps.length
    n := n + 1
    for p in ps do
      let kind := match p with
        | .step none .. => "ordinary"
        | .step (some _) .. => "scoped"
        | .fresh .. => "freshness"
        | .relation .. => "relation"
        | .each .. => "forall"
      forms := forms.insert kind (forms.getD kind 0 + 1)
    if probe.isNone && ps.isEmpty && (restNames r.left).isEmpty &&
        !(Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns.run code.left r.left).isEmpty then
      probe := some (i.val, r)
  let summary := String.intercalate "," (forms.toList.map fun (k,v) => s!"{k}={v}").mergeSort
  let mut checked := 0
  let mut selected := ""
  if let some (index, r) := probe then
    let outputs := ToTransform.enumerate image 1 (.inl (.step r.left))
    for reply in outputs do
      let .inl (.reduced (proof, target)) := reply | throw (IO.userError "step returned a local response")
      unless ReferenceStep.checkStep env l r.left proof == some target do
        throw (IO.userError s!"failed replay at {r.name}")
      checked := checked + 1
      if let .rule used _ _ := proof then
        if used == index then selected := r.name
  IO.println s!"calls\t{file}\t{entry}\t{n}\t{ports}\t{summary}\t{safe selected}\t{checked}"

def inspectEntry (file entry : String) (result : Except Error LanguageDef) : IO Unit :=
  match result with
  | .ok l => do
    inspectLanguage false file entry l
    if !l.rewrites.isEmpty then
      inspectLanguage true file entry l
      inspectCalls file entry l
  | .error e => IO.println s!"binder\t{file}\t{entry}\telaboration\t0\t{safe (reprStr e)}\t"

/-- Preserve each nominal diagnostic. A different application is recorded
under its own name. An indexed backend is counted separately from a
LanguageDef compiled by the scoped rewrite compiler. -/
def inspectApplication (file : String) (library : Library)
    (src : Mettapedia.GSLT.LanguageDef.ModuleSource.ModuleData) : IO Unit := do
  let basic := elaborate library src
  inspectEntry file "" basic
  match basic with
  | .error .requiresIndexedAdmission =>
    match Mettapedia.GSLT.Compilation.ModuleAdmission.prepare .registeredDefault library src with
    | .ok (.indexed selection) =>
      IO.println s!"indexed\t{file}\t{reprStr selection.origin}\toperations\t{selection.operations.length}\t{reprStr selection.backend}"
    | .ok (.indexedData program) =>
      IO.println s!"indexed\t{file}\tdeclared\tformation\t{program.schemas.length}\t"
    | _ => IO.println s!"indexed\t{file}\t\trefused\t0\t"
  | .error (.notInstance ..) =>
    let checked := elaborate library src .staticInclusion
    inspectEntry file "static" checked
    if let .error (.notInstance ..) := checked then
      inspectEntry file "positive" (elaborate library src .positiveInclusion)
  | _ => pure ()

namespace Qualified

open Mettapedia.GSLT.LanguageDef.ModuleSource

/-- Distinguish imported rule labels without touching constructors,
binding occurrences or any part of the proof obligations. This separate
reading is tried only after the literal join has reported a collision. -/
def mapBlock (label : String → String) : Block → Block
  | .rewrites rs => .rewrites (rs.map fun r => {r with name := label r.name})
  | block => block

partial def mapExpr (label : String → String) :
    Mettapedia.GSLT.LanguageDef.ModuleSource.Expr → Mettapedia.GSLT.LanguageDef.ModuleSource.Expr
  | .ref x => .ref x
  | .apply f args => .apply f (args.map (mapExpr label))
  | .join p q => .join (mapExpr label p) (mapExpr label q)
  | .extend base blocks => .extend (base.map (mapExpr label)) (blocks.map (mapBlock label))
  | .letIn x v body => .letIn x (mapExpr label v) (mapExpr label body)

partial def rules : Mettapedia.GSLT.LanguageDef.ModuleSource.Expr → List RewriteRule
  | .ref _ => []
  | .apply _ args => args.flatMap rules
  | .join p q => rules p ++ rules q
  | .extend base blocks => base.toList.flatMap rules ++ blocks.flatMap fun
    | .rewrites rs => rs
    | _ => []
  | .letIn _ value body => rules value ++ rules body

def qualify (lib : Library) : Library := Id.run do
  let mut first : Std.HashMap String RewriteRule := {}
  let mut shared : Std.HashSet String := {}
  for (_,m) in lib do
    for r in m.theories.flatMap (fun t => rules t.body) do
      -- Literal copies of an interface declaration must keep their name.
      if let some earlier := first[r.name]? then
        if earlier != r then shared := shared.insert r.name
      first := first.insert r.name r
  let names := shared
  return lib.map fun (file,m) =>
    let qualify := fun name => if names.contains name then s!"{m.name}:{name}" else name
    (file,{m with theories := m.theories.map fun t => {t with body := mapExpr qualify t.body}})

end Qualified

/-- Use the same input and constants as the earlier composition example,
and execute the scoped instruction vector directly. -/
def inspectComposition (l : LanguageDef) : IO Unit := do
  let env := Engine.RelationEnv.empty
  let image := ToTransform.translate env l
  let literal := Mettapedia.GSLT.Compilation.ComposedTranslationReplay.zero
  let names := Mettapedia.GSLT.Compilation.ComposedTranslationReplay.reading
  let num := Mettapedia.GSLT.Compilation.ComposedTranslationReplay.numName
  let empty := Mettapedia.GSLT.Compilation.ComposedTranslationReplay.emptyName
  let subject := Pattern.apply "m2mg.expr"
    [.apply "l2le.nil" [], names, .apply "m2le.nil" [], .apply "ma.nat" [literal]]
  let expected := Pattern.apply "Tm.app" [num, empty]
  let swapped := Pattern.apply "Tm.app" [empty, num]
  let mut count := 0
  for result in ToTransform.enumerate image 14 (.inl (.step subject)) do
    let .inl (.reduced (proof, target)) := result | throw (IO.userError "expected a step")
    unless ReferenceStep.checkStep env l subject proof == some target do
      throw (IO.userError "composite witness did not replay")
    if target == swapped then throw (IO.userError "the numeral and zero changed places")
    unless target == expected do throw (IO.userError "unexpected translation of zero")
    count := count + 1
  unless count == 1 do throw (IO.userError s!"expected one translation of zero, got {count}")
  IO.println s!"composition\t{l.rewrites.length}\t{count}\tM2MG-EXPR"

unsafe def check : CommandElabM Unit := do
  let root : System.FilePath := "../../metta/gslt/module"
  let roots := [root, root / "../examples", "artifacts/upstream-authoring-20261008", "artifacts/oslf-languages"]
  let files := (← root.walkDir).filter (·.extension == some "module")
  let only := (← IO.getEnv "BINDER_ONLY").getD ""
  let cache ← IO.mkRef ([] : Library)
  for path in files.qsort (fun x y => x.toString < y.toString) do
    let file := (path.toString.drop (root.toString.length + 1)).toString
    if !file.contains only then continue
    let input ← try
      pure (some (← load roots cache path))
    catch failure =>
      let message := (← failure.toMessageData.toString).replace path.toString file
      let first := (message.splitOn "\n").headD ""
      let detail := (first.splitOn "/").getLast?.getD first
      IO.println s!"binder\t{file}\t\treader\t0\t{safe detail}\t"
      pure none
    let some src := input | continue
    let library ← cache.get
    if src.entry.isSome then
      inspectApplication file library src
    else
      for t in src.theories do
        inspectEntry file t.name (elaborateTheory library src [t.name])
      if file == "MeTTaToMegalodon.module" then
        let dependencies ← IO.mkRef ([] : Library)
        let application ← load roots dependencies (root / "../examples/MeTTaMegalodonComposition.module")
        let linked ← dependencies.get
        let composed := elaborate linked application .positiveInclusion
        inspectEntry file "ComposeOver@Translation" composed
        if let .error (.collision _) := composed then
          let withLabels := elaborate (Qualified.qualify linked) application .positiveInclusion
          inspectEntry file "ComposeOver@qualified" withLabels
          if let .ok l := withLabels then inspectComposition l
        if let .ok l := composed then inspectComposition l

#eval check

end BinderCensus
