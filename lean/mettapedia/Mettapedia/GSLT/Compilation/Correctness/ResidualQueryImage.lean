module

public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryLayout

/-!
# Input-only scoped relation requests

The source frame determines the binding sites before any guard is
lowered. At the same premise ordinal the resulting relation receives
the actual scoped subject and operand as two compiled input fields.
Its successful reply is one fixed closed tuple matched by two closed
patterns. No returned field can bind a caller's variable. The target
uses the existing compiled relation table and the ordinary code vector.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction OrderedQueries

namespace Scoped

open ScopedPremiseCorrespondence
open ToTransform (Image Provider Test Code perform queryResults enumerate menu initialReplies)
open ScopedPatterns (Template ReadSlot Columns Field build buildList supply NameOperand Subject)
open ReferenceStep (Frame Inputs Witness)
open Match (Bindings)
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers traverse answersFrom scan)
open CallFirings (visit)

/-- Internal responses are closed, and carry no part of the subject. -/
def unitField := Pattern.apply "yes" []
def reply : List Pattern := [unitField,unitField]
def accept : Field := .shape (ScopedPatterns.outputPattern unitField)

def columns (port : ScopedPatterns.Port) (body : Template ReadSlot) : Columns :=
  .scoped [(body,accept),(.unknown (port.name,.plain port.action), accept)]

def table (k : Nat) (old : Provider) : Provider := fun label request =>
  match read? k label with
  | none => old label request
  | some _ =>
    match request with
    | [body,x] => if NameApartness.permits body x then [reply] else []
    | _ => []

variable (k : Nat) (old : Provider)

/-- Read the operand without converting an unbound free atom into an
output slot. An unavailable movement of scope fails the whole request. -/
theorem offer (x : ScopedPatterns.Port) (body : Template ReadSlot) (bs : Bindings) :
    (columns x body).offer bs = (do
      let value ← (Subject.scoped body).offer bs
      let name ← (NameOperand.scoped x).read bs
      pure [value,name]) := by
  simp only [columns, Columns.offer, List.map_cons, List.map_nil, buildList, build,
    supply, ScopedPatterns.useBindings, ScopedPatterns.Operand.ready, NameOperand.read,
    Bindings.lookup, Subject.offer]
  cases bs.find? (·.1 == x.name) with
  | none => rfl
  | some entry =>
    rcases entry with ⟨_,v⟩
    simp only [Option.map_some]
    cases x.action.read v <;> rfl

theorem no_outputs (bs : Bindings) :
    ScopedPatterns.tuple bs [accept,accept] reply = [[]] := by
  have one : ScopedPatterns.run (ScopedPatterns.outputPattern unitField) unitField = [[]] := by
    rw [ScopedPatterns.output_exact]
    decide +kernel
  simp [accept, reply, ScopedPatterns.tuple, ScopedPatterns.Field.matchesAt, one, Match.mergeBindings]

theorem ordinary {label : String} (safe : read? k label = none) (bs : Bindings) (args : Columns) :
    queryResults (table k old) label bs args = queryResults old label bs args := by
  have same : table k old label = old label := by funext input; simp [table,safe]
  rw [queryResults, same]
  rfl

theorem generated (x : ScopedPatterns.Port) (t : Template ReadSlot) (bs : Bindings) :
    queryResults (table k old) (key k x.name) bs (columns x t) =
      (Inspection.fresh bs (.scoped x) (.scoped t)).results.map fun z =>
        (RuleId.relation (key k x.name) 0 0, Reply.related reply z) := by
  rw [queryResults, Columns.read, offer]
  have fields : (columns x t).fields = [accept, accept] := rfl
  simp only [fields, Inspection.results, Option.bind_eq_bind]
  cases (Subject.scoped t).offer bs with
  | none => rfl
  | some v =>
    cases (NameOperand.scoped x).read bs with
    | none => rfl
    | some name =>
      simp only [Option.bind_some, Option.pure_def, table, read_key]
      split
      · simp only [List.zipIdx_cons,List.zipIdx_nil,List.flatMap_cons,List.flatMap_nil,
          no_outputs,List.filterMap_cons,List.filterMap_nil]
        rfl
      · rfl

/-- The same support preparation used by the scoped reader is done
once during compilation. -/
def expression (sites : Frame) (p : Pattern) : Template ReadSlot :=
  let (n,g) := ReferenceStep.Guard.Support.prepare sites p
  match n with
  | 0 => ScopedPatterns.lowerAt (ScopedPatterns.sendAt g 0) [] g.depth p
  | m+1 => .bindMany (m+1) [] (ScopedPatterns.lowerAt (ScopedPatterns.sendAt g 0) []
      (g.depth + (m+1)) (Substitution.liftBVars 0 (m+1) p))

def operand (sites : Frame) (x : String) : ScopedPatterns.Port :=
  ⟨x, ScopedPatterns.displacement (some ((Match.captureDepth x 0 sites.sites).getD 0)) sites.depth⟩

theorem expression_correct (sites : Frame) (p : Pattern) :
    Subject.scoped (expression sites p) = ScopedPatterns.subject (some sites) p := by
  simp only [expression, ScopedPatterns.subject]
  obtain ⟨n,g⟩ := ReferenceStep.Guard.Support.prepare sites p
  cases n <;> rfl

/-- Compile from the actual lowered premise. Binder sites are carried
through nested quantifiers and input-only relations cannot add a capture. -/
def port (sites : Frame) : Premise → Test
  | .forAll xs x body =>
    .each ((Match.captureDepth xs 0 sites.sites).getD 0) xs x
      (port (Inputs.schematic.localSites sites xs x (captureSite k body)) body)
  | .relationQuery label args =>
    match read? k label,args with
    | some x,[term] => .relation label (columns (operand sites x) (expression sites term))
    | _,_ => .relation label (ScopedPatterns.columns (some sites) args)
  | p => RequestInputs.port .schematic sites p

def ports (sites : Frame) : List Premise → List Test
  | [] => []
  | p :: ps => port k sites p :: ports (Inputs.schematic.next sites) ps

def compile (r : RewriteRule) : Code :=
  ⟨ScopedPatterns.entry .schematic r,
    ports k (Inputs.schematic.start r) (rule k r).premises,
    RequestInputs.result .schematic r⟩

/-- The relation service itself. Selecting it must not build the
template vector of the presentation as a side effect. -/
def provider (env : Engine.RelationEnv) (l : LanguageDef.Source) : Provider := fun label args =>
  Engine.builtinRelationTuples l label args ++ env.tuples label args

def translate (env : Engine.RelationEnv) (l : LanguageDef.Source) : Image l.rewrites.length where
  rules := Vector.ofFn fun i => compile (width l) (l.rewrites.get i)
  query := table (width l) (provider env l)

theorem expression_frame (f : Frame) (p : Pattern) :
    expression (Layout.frame k f) p = expression f p := by
  simp only [expression,Layout.prepare]
  obtain ⟨n,g⟩ := ReferenceStep.Guard.Support.prepare f p
  cases n <;> simp only [Prod.map,id_eq,Layout.send] <;> rfl

/-- Issue one intrinsic condition, preserving each member binder. A
relation input never binds a variable. Other relations expose the
same typed reply columns as the source reader. -/
def condition (sites : Frame) : Condition → Test
  | ⟨[], .inl (s,t)⟩ =>
      RequestInputs.stepPort .schematic sites (Inputs.schematic.level sites (.congruence s t)) none s t
  | ⟨[], .inr (.inl p)⟩ =>
      RequestInputs.stepPort .schematic sites (Inputs.schematic.level sites (.scopedStep p))
        (some (p.binders,p.resultType)) p.source p.target
  | ⟨[], .inr (.inr (label,args))⟩ =>
      match read? k label,args with
      | some x,[term] => .relation label (columns (operand sites x) (expression sites term))
      | _,_ => .relation label (ScopedPatterns.columns (some sites) args)
  | ⟨(xs,x)::others, call⟩ =>
      let body : Condition := ⟨others,call⟩
      .each ((Match.captureDepth xs 0 sites.sites).getD 0) xs x
        (condition (Inputs.schematic.localSites sites xs x (captureSite k body.premise)) body)
termination_by q => q.members.length

def conditions (sites : Frame) : List Condition → List Test
  | [] => []
  | q :: qs => condition k sites q :: conditions (Inputs.schematic.next sites) qs

theorem condition_exact (f : Frame) (p : Premise) (safe : avoids k p) :
    condition k (Layout.frame k f) (Condition.issue k p) = port k f (lower k p) := by
  induction p generalizing f with
  | freshness c =>
    rw [Condition.issue,condition.eq_3 _ _ _ _ _ (read_key _ _)]
    simp only [lower,port,read_key,expression_frame]
    rfl
  | relationQuery label args =>
    have plain : read? k label = none := safe (label,args.length) List.mem_cons_self
    rw [Condition.issue,condition.eq_4 _ _ _ _ (by simp [plain])]
    simp only [lower,port,plain,Layout.columns]
  | congruence s t | scopedStep _ =>
    simp only [Condition.issue,condition,lower,port,Layout.step]
    rfl
  | forAll xs x body ih =>
    have project : (⟨(Condition.issue k body).members,(Condition.issue k body).call⟩ : Condition).premise =
        lower k body := Condition.emit k body
    simp only [Condition.issue,condition,lower,port,project,Layout.localSites]
    exact congrArg (Test.each _ xs x) (ih _ safe)

theorem conditions_exact (f : Frame) (ps : List Premise) (safe : ∀ p ∈ ps, avoids k p) :
    conditions k (Layout.frame k f) (ps.map (Condition.issue k)) =
      ports k f (ps.map (lower k)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,conditions,ports,condition_exact k _ p (safe _ List.mem_cons_self),
      Layout.next,ih _ (fun t h => safe t (List.mem_cons_of_mem _ h))]

/-- Compile a checked clause directly. The projected row supplies
operand addresses. Only the instruction telescope supplies tests. -/
def encode (k : Nat) (c : OrderedQueries.Clause) : Code :=
  let r := c.rewrite
  ⟨ScopedPatterns.entry .schematic r,conditions k (Layout.start k r) c.conditions,
    Layout.result k r⟩

def install (env : Engine.RelationEnv) (c : CoreLanguageDef) : Image c.rewrites.length where
  rules := Vector.ofFn fun i => encode c.namespaceWidth (c.rewrites.get i)
  query := table c.namespaceWidth (provider env c.language)

theorem encoded (k : Nat) {l : LanguageDef.Source} (r : RewriteRule)
    (ok : coreRule l r) (safe : ∀ p ∈ r.premises, avoids k p) :
    encode k (OrderedQueries.Clause.ofRule k r) = compile k r := by
  cases found : r.bindings with
  | none => simp [coreRule,found] at ok
  | some spec =>
    simp only [coreRule,found,Bool.and_eq_true] at ok
    have admitted : admittedFor r spec := ok.1.1.2
    have tests : (OrderedQueries.Clause.ofRule k r).conditions = r.premises.map (Condition.issue k) := rfl
    simp only [encode,OrderedQueries.Clause.project_rule,Layout.entry,Layout.start_exact k r safe,
      tests,conditions_exact k _ _ safe,Layout.result_exact k r safe found admitted,compile]
    rfl

/-- Two possibly differently indexed code vectors agree at all
observations if their ordered declarations and providers agree. -/
private theorem observed {α : Type} (observe : {n : Nat} → Image n → α) {m n : Nat}
    (a : Image m) (b : Image n) (rules : a.rules.toList = b.rules.toList)
    (query : a.query = b.query) : observe a = observe b := by
  have length : m = n := by simpa using congrArg List.length rules
  subst n
  have same : a.rules = b.rules := by
    apply Vector.ext
    intro i hi
    have eq := congrArg (fun xs => xs[i]?) rules
    simpa [hi] using eq
  cases a
  cases b
  simp only at same query
  cases same
  cases query
  rfl

theorem installed {α : Type} (observe : {n : Nat} → Image n → α)
    (env : Engine.RelationEnv) (l : LanguageDef.Source) (ok : isResolved l) :
    observe (install env (CoreLanguageDef.ofResolved l ok)) = observe (translate env l) := by
  apply observed
  · apply List.ext_getElem
    · simp [CoreLanguageDef.ofResolved]
    · intro i hi hj
      have inside : i < l.rewrites.length := by simpa using hj
      have safe : ∀ p ∈ l.rewrites[i].premises, avoids (width l) p := fun p hp =>
        separated (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,List.getElem_mem inside,hp⟩))
      have approved := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp ok).1).2 _ (List.getElem_mem inside)
      simp [install,translate,CoreLanguageDef.ofResolved,encoded _ _ approved safe]
  · rfl

def noGuard : Test → Bool
  | .fresh .. => false
  | .each _ _ _ inner | .solve _ inner => noGuard inner
  | .step .. | .relation .. => true

theorem intrinsic_condition (sites : Frame) (q : Condition) : noGuard (condition k sites q) := by
  obtain ⟨members,call⟩ := q
  induction members generalizing sites with
  | nil =>
    rcases call with ⟨s,t⟩ | (p | ⟨label,args⟩)
    · rw [condition]
      rfl
    · rw [condition]
      rfl
    · cases h : read? k label with
      | none => rw [condition.eq_4 _ _ _ _ (by simp [h])]; rfl
      | some x =>
        rcases args with _ | ⟨p,_ | _⟩
        · rw [condition.eq_4 _ _ _ _ (by simp)]
          rfl
        · rw [condition.eq_3 _ _ _ _ _ h]
          rfl
        · rw [condition.eq_4 _ _ _ _ (by simp)]
          rfl
  | cons pair tail ih =>
    obtain ⟨xs,x⟩ := pair
    rw [condition,noGuard]
    exact ih _

theorem intrinsic_tests (sites : Frame) (qs : List Condition) : (conditions k sites qs).all noGuard := by
  induction qs generalizing sites with
  | nil => rfl
  | cons q qs ih => simp only [conditions,List.all_cons,intrinsic_condition,ih,Bool.and_self]

theorem noGuard_port (sites : Frame) (p : Premise) : noGuard (port k sites (lower k p)) := by
  induction p generalizing sites with
  | relationQuery label args =>
    simp only [lower, port]
    split <;> rfl
  | freshness => simp [lower,port,read_key,noGuard]
  | forAll _ _ _ ih => exact ih _
  | _ => rfl

theorem noGuard_ports (sites : Frame) (ps : List Premise) :
    (ports k sites (ps.map (lower k))).all noGuard = true := by
  induction ps generalizing sites with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, ports, List.all_cons, noGuard_port, ih, Bool.and_self]

theorem compiled_without_guards (env : Engine.RelationEnv) (l : LanguageDef.Source)
    (i : Fin l.rewrites.length) :
    ((translate env l).rules.get i).tests.all noGuard = true := by
  simp [translate, Vector.get, compile, rule, noGuard_ports]

#print axioms condition_exact
#print axioms encoded
#print axioms offer
#print axioms generated
#print axioms compiled_without_guards

end Scoped

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

namespace Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

open Mettapedia.GSLT.Compilation.Correctness.ResidualQueries.Scoped
  (install installed translate encode intrinsic_tests noGuard)
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.ToTransform (Image)

/-- Compile from stored declarations, including their private query namespace. -/
def compile (c : CoreLanguageDef) (env : Engine.RelationEnv) : Image c.rewrites.length :=
  install env c

theorem compile_exact {α : Type} (observe : {n : Nat} → Image n → α)
    (c : CoreLanguageDef) (env : Engine.RelationEnv) :
    observe (c.compile env) = observe (translate env c.presentation) := by
  induction c using CoreLanguageDef.induction with
  | step source checked =>
    rw [presentation_ofResolved]
    exact installed observe env source checked

theorem compiled (c : CoreLanguageDef) (env : Engine.RelationEnv) (i : Fin c.rewrites.length) :
    ((c.compile env).rules.get i).tests.all noGuard = true := by
  simp [compile,install,Vector.get,encode,intrinsic_tests]

#print axioms compiled
#print axioms compile_exact

end Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
