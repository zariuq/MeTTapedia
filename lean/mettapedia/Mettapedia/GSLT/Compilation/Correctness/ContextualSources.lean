module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualMovement
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementBinders
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.DenialSignatures
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.InferenceBindings

/-!
# Checked source of a contextual rule theory

Read mixed movement and inference declarations from one parse, retaining
the original site of every context permission. A provider specializes a
declared judgment by a step on two of its arguments. The provider names
and selectors are checked at installation. The parent and child sequents
must separately pass dependent formation at each use.

Admission of a proposed parse and a finite formation receipt is decidable.
Enumerating those receipts keeps the completeness statement independent
of a particular allowance for type synthesis.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files Reader)
open MovementTelescopes (Site)
open DependentJudgments
open LbnfDecode (Decode)
open SortReadback (bind_ok)

namespace Program

variable (P : Program)

def licensed (s : Site) : Bool :=
  match position s with
  | none => true
  | some p => (p.field P.root.entry s).isSome

/-- A well-typed auxiliary table can mention a relation absent from
the selected theory. It has no call site and cannot discharge a premise. -/
def unused (s : Service) := match s.types with
  | .table ts rows => rows.all (Service.wellTyped P.root.entry ts)
  | _ => false

def declared (s : Service) : Bool :=
  match P.root.judgments.filter (·.header.name == s.name) with
  | [] => P.unused s
  | [j] => s.valid P.root.entry j
  | _ => false

/-- All permissions and all dependencies of negative premises are
checked, including those outside the current question. -/
def validLayout : Bool :=
  P.source.sites.all P.licensed && (P.services.map Service.key).Nodup &&
    P.services.all P.declared && P.readDenials.toOption.isSome &&
    (InferenceBindings.checkTheory P.root).toOption.isSome

theorem licensed_iff (s : Site) :
    P.licensed s ↔ ∀ p, position s = some p → (p.field P.root.entry s).isSome := by
  cases h : position s <;> simp [licensed,h]

theorem declared_iff (s : Service) :
    P.declared s ↔
      (P.root.judgments.filter (·.header.name == s.name) = [] ∧ P.unused s) ∨
      ∃ j, P.root.judgments.filter (·.header.name == s.name) = [j] ∧ s.valid P.root.entry j := by
  unfold declared
  generalize P.root.judgments.filter _ = ds
  match ds with
  | [] | [_] | _::_::_ => simp

theorem validLayout_iff :
    P.validLayout ↔
      (∀ s ∈ P.source.sites, ∀ p, position s = some p → (p.field P.root.entry s).isSome) ∧
      (P.services.map Service.key).Nodup ∧
      (∀ s ∈ P.services, (P.root.judgments.filter (·.header.name == s.name) = [] ∧ P.unused s) ∨
        ∃ j, P.root.judgments.filter (·.header.name == s.name) = [j] ∧ s.valid P.root.entry j) ∧
      P.readDenials.toOption.isSome ∧ (InferenceBindings.checkTheory P.root).toOption.isSome := by
  simp only [validLayout,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    licensed_iff,declared_iff,and_assoc]

/-- Even a well-typed external table cannot answer an unrelated
judgment or license a step if its name was never declared. -/
theorem undeclared {s : Service}
    (missing : P.root.judgments.filter (·.header.name == s.name) = [])
    (x : Motion.Query P.root) (i : Nat) (ps : List (Motion.Query P.root)) :
    s.supports P.root x i ps = false ∧ s.child P.root x = none := by
  rcases x with ⟨n,Γ,hs,goal⟩
  have absent (c : Call P.root.judgments n) :
      (P.root.judgments.get c.index).header.name ≠ s.name := by
    intro same
    have mem : P.root.judgments.get c.index ∈ P.root.judgments.filter (·.header.name == s.name) :=
      List.mem_filter.mpr ⟨List.get_mem _ _,beq_iff_eq.mpr same⟩
    rw [missing] at mem
    contradiction
  cases goal with
  | judgment c =>
    have diff := absent c
    have b : ((P.root.judgments.get c.index).header.name == s.name) = false :=
      beq_eq_false_iff_ne.mpr diff
    cases t : s.types <;> simp [Service.supports,Service.child,Service.picks,t,b,diff,guard,-List.get_eq_getElem]
  | _ => cases t : s.types <;> simp [Service.supports,Service.child,Service.picks,t]

def accepts (h : Receipts P.root.declarations) : Bool :=
  P.validLayout && replay P.root.entry _ h

theorem accepts_iff :
    (∃ h, P.accepts h) ↔ P.validLayout ∧ P.root.Formed := by
  simp only [accepts,Bool.and_eq_true,← P.root.verified,exists_and_left]

def atRank (n : Nat) : Bool :=
  ((Listing.receipts P.root.declarations).atRank n).any P.accepts

theorem atRank_iff :
    (∃ n, P.atRank n) ↔ P.validLayout ∧ P.root.Formed := by
  unfold atRank
  rw [Mettapedia.Computability.PrefixEnumeration.Enumeration.search_iff,P.accepts_iff]

end Program

/-- The selected theory, endpoint hints and the reader of the offered
services belong to the input. They are fixed before any query is sent. -/
structure Selection where
  name : Option String
  advice : Motion.Advice
  providers : Motion.Theory → Decode (List Service)
  /-- If supplied, expand exactly this notation in the indexed
  application. Failure never falls back to another vocabulary. -/
  indexed? : Option IndexedSource.Notation := none
  /-- Rigid objects shared by a family of selected presentations. These
  are separate from the caller's bound variables. -/
  objects : List (String × String) := []

namespace Selection

variable (s : Selection) (docs : Files Atom)

def services (T : Motion.Theory) : Decode (List Service) := do
  return T.judgments.filterMap Service.ofDeclaration ++ (← s.providers T)

def selectedSites : Decode MovementTelescopes.Selection :=
  match s.indexed? with
  | none => Motion.selectSites docs.library docs.main s.name
  | some forms => Indexed.select docs.library docs.main s.name forms

def declarations : Decode MovementTelescopes.Selection :=
  match s.objects with
  | [] => s.selectedSites docs
  | names => (s.selectedSites docs).map (Ordinary.withObjects names)

theorem origins {src result : MovementTelescopes.Selection}
    (read : s.selectedSites docs = .ok src) (loaded : s.declarations docs = .ok result) :
    result.sites.map Site.origin = src.sites.map Site.origin := by
  unfold declarations at loaded
  rw [read] at loaded
  split at loaded
  · cases loaded; rfl
  · cases loaded
    exact Ordinary.object_sites _ _

/-- The two defaults that recover the ordinary movement reader. -/
def OrdinaryReading : Prop := s.indexed? = none ∧ s.objects = []

theorem ordinary_sites (base : s.OrdinaryReading) :
    s.declarations docs = Motion.selectSites docs.library docs.main s.name := by
  simp only [declarations,base.2,selectedSites,base.1]

def read : Decode Program := do
  let src ← s.declarations docs
  let base ← compile src [] s.advice
  let offers ← s.services base.root
  return {base with services := offers}

def Provides (P : Program) :=
  s.declarations docs = .ok P.source ∧
    Motion.compile (contractions P.source) s.advice = .ok P.root ∧
    s.services P.root = .ok P.services

theorem read_iff (P : Program) :
    s.read docs = .ok P ↔ s.Provides docs P := by
  unfold read Provides
  constructor
  · intro ok
    obtain ⟨sites,selected,ok⟩ := bind_ok ok
    obtain ⟨base,loaded,ok⟩ := bind_ok ok
    obtain ⟨offers,provided,result⟩ := bind_ok ok
    cases result
    unfold compile at loaded
    split at loaded
    · contradiction
    · rename_i theory built
      cases loaded
      exact ⟨selected,built,provided⟩
  · rintro ⟨selected,built,provided⟩
    have base : compile P.source [] s.advice = .ok {P with services := []} := by
      unfold compile
      split
      · rename_i failed
        rw [built] at failed
        contradiction
      · rename_i theory loaded
        cases Except.ok.inj (loaded.symm.trans built)
        rfl
    simp [selected,base,provided,bind,Except.bind]
    rfl

/-- Search past failed formation proposals. The search rank is for the
formation certificate, independent of the grammar search. -/
def offer (n : Nat) : Option Program :=
  (s.read docs).toOption.filter fun p => p.atRank n

theorem offer_iff (P : Program) :
    (∃ n, s.offer docs n = some P) ↔
      s.Provides docs P ∧ P.validLayout ∧ P.root.Formed := by
  have get : (s.read docs).toOption = some P ↔ s.read docs = .ok P := by
    cases s.read docs <;> simp [Except.toOption]
  simp only [offer,Option.filter_eq_some_iff,exists_and_left,get,read_iff,P.atRank_iff]

end Selection

structure Source where
  parser : Reader
  input : Files String
  pick : Selection

namespace Source

variable (s : Source)

def Supplies (P : Program) :=
  ∃ docs, s.parser.Parses s.input docs ∧ s.pick.Provides docs P

def trial (p : Reader.Parse) (n : Nat) : Option Program :=
  s.parser.interpret s.input (fun docs => s.pick.offer docs n) p

theorem trial_iff (P : Program) :
    (∃ n p, s.trial p n = some P) ↔ s.Supplies P ∧ P.validLayout ∧ P.root.Formed := by
  unfold trial Supplies
  simp only [Reader.interpret_iff]
  rw [exists_comm]
  simp only [exists_and_left,Selection.offer_iff,← and_assoc,← exists_and_right]

/-- The diagonal enumerates finite parser searches and formation codes. -/
def enumerate (rank : Nat) :=
  let (n,h) := Mettapedia.GSLT.Scope.DisparitySearch.diagonal rank
  s.parser.enumerate s.input (fun docs => s.pick.offer docs n) h

theorem enumerate_iff (P : Program) :
    (∃ i p, (p,P) ∈ s.enumerate i) ↔ s.Supplies P ∧ P.validLayout ∧ P.root.Formed := by
  rw [← s.trial_iff]
  constructor
  · rintro ⟨i,p,offered⟩
    exact ⟨_,p,(s.parser.enumerate_at s.input _ p P).mp ⟨_,offered⟩⟩
  · rintro ⟨n,p,replayed⟩
    obtain ⟨h,listed⟩ := (s.parser.enumerate_at s.input (fun docs => s.pick.offer docs n) p P).mpr replayed
    obtain ⟨i,both⟩ := Mettapedia.GSLT.Scope.DisparitySearch.exists_diagonal_eq n h
    exact ⟨i,p,by simpa only [enumerate,both]⟩

/-- A successful completed chart yields the same programs as replay.
Unfinished charts carry no negative conclusion. -/
theorem packed_iff (rounds : Nat) {xs : List (Reader.Parse × Files Atom)}
    (done : s.parser.packed s.input rounds some = some xs) (P : Program) :
    (∃ n p docs, (p,docs) ∈ xs ∧ s.pick.offer docs n = some P) ↔
      s.Supplies P ∧ P.validLayout ∧ P.root.Formed := by
  rw [← s.trial_iff]
  simp only [s.parser.packed_at s.input rounds done,trial,Reader.interpret,
    Option.bind_eq_some_iff,Option.some.injEq,exists_eq_right]

end Source

/-- A stage is tied to the input and the actual providers. Its claim
type is the dependent sequent type of the installed declarations. -/
structure Installation where
  source : Source
  program : Program
  original : source.Supplies program
  layout : program.validLayout
  formed : program.root.Formed

namespace Installation

def check (s : Source) (p : Reader.Parse) (n : Nat) : Option Installation :=
  match hit : s.trial p n with
  | none => none
  | some P =>
    let ok := (s.trial_iff P).mp ⟨n,p,hit⟩
    some ⟨s,P,ok.1,ok.2.1,ok.2.2⟩

/-- The selected reading may be checked once for several selectors.
The evidence names this very parser, input and family of source trees. -/
def submitParsed (s : Source) (p : Reader.Parse) (docs : Files Atom)
    (seen : s.parser.fileTrees s.input p = some docs)
    (get : ∀ T : Motion.Theory, Option (Receipts T.declarations)) : Decode Installation := do
  match ready : s.pick.read docs with
  | .error msg => throw msg
  | .ok P =>
    let some h := get P.root | throw "incomplete declaration formation search"
    if ok : P.accepts h then
      let admitted := P.accepts_iff.mp ⟨h,ok⟩
      return ⟨s,P,⟨docs,(s.parser.fileTrees_iff ..).mp ⟨p,seen⟩,
        (s.pick.read_iff ..).mp ready⟩,admitted.1,admitted.2⟩
    else throw (match P.readDenials, InferenceBindings.checkTheory P.root with
      | .error reason, _ | _, .error reason => reason
      | .ok _, .ok _ => "invalid context field, provider selection or formation receipt")

/-- An installation can also be presented by a concrete parse, a rule
reading and a specific formation certificate. -/
def submit (s : Source) (p : Reader.Parse)
    (get : ∀ T : Motion.Theory, Option (Receipts T.declarations)) : Decode Installation := do
  match seen : s.parser.fileTrees s.input p with
  | none => throw "the syntax certificate does not describe this input"
  | some docs =>
    submitParsed s p docs seen get

theorem submit_eq (s : Source) (p : Reader.Parse) (docs : Files Atom)
    (seen : s.parser.fileTrees s.input p = some docs)
    (get : ∀ T : Motion.Theory, Option (Receipts T.declarations)) :
    submit s p get = submitParsed s p docs seen get := by
  unfold submit
  split
  · rename_i failed
    rw [seen] at failed
    contradiction
  · rename_i other found
    cases Option.some.inj (found.symm.trans seen)
    rfl

/-- The selected source, parser certificate and submitted formation
evidence refer to the same installation, including the service list. -/
theorem submitted (s : Source) (p : Reader.Parse)
    (get : ∀ T : Motion.Theory, Option (Receipts T.declarations)) {A : Installation}
    (ok : submit s p get = .ok A) :
    A.source = s ∧
      (∃ docs, s.parser.fileTrees s.input p = some docs ∧ s.pick.Provides docs A.program) ∧
      ∃ cert, get A.program.root = some cert ∧ A.program.accepts cert := by
  unfold submit at ok
  split at ok
  · contradiction
  · rename_i docs parsed
    unfold submitParsed at ok
    split at ok
    · contradiction
    · rename_i P issued
      split at ok
      · rename_i h given
        split at ok
        · rename_i accepted; cases ok
          exact ⟨rfl,⟨docs,parsed,(s.pick.read_iff ..).mp issued⟩,h,given,accepted⟩
        · contradiction
      · contradiction

variable (A : Installation)

theorem issued : ∃ n p, check A.source p n = some A := by
  obtain ⟨n,p,found⟩ := (A.source.trial_iff A.program).mpr ⟨A.original,A.layout,A.formed⟩
  refine ⟨n,p,?_⟩
  unfold check
  split
  · rename_i h; rw [found] at h; contradiction
  · rename_i P h
    cases Option.some.inj (h.symm.trans found)
    rfl

theorem listed : ∃ n p, (p,A.program) ∈ A.source.enumerate n :=
  (A.source.enumerate_iff _).mpr ⟨A.original,A.layout,A.formed⟩

/-- The source itself installs each computed judgment exactly once.
An external provider cannot replace it or introduce another route
with the same key. -/
theorem computed_site (d : Declaration) (present : d ∈ A.program.root.judgments)
    (mode : d.header.observation ≠ .ordinary) :
    ∃! i : Fin A.program.services.length,
      some (A.program.services.get i) = Service.ofDeclaration d := by
  obtain ⟨_,_,_,_,loaded⟩ := A.original
  unfold Selection.services at loaded
  obtain ⟨extra,_,built⟩ := bind_ok loaded
  let svc : Service := ⟨d.header.name,.declared⟩
  have seen : Service.ofDeclaration d = some svc := by simp [Service.ofDeclaration,mode,svc]
  have mem : svc ∈ A.program.services := by
    rw [← Except.ok.inj built]
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨d,present,seen⟩)
  obtain ⟨i,found⟩ := List.mem_iff_get.mp mem
  refine ⟨i,(congrArg some found).trans seen.symm,?_⟩
  intro j hit
  have eq := Option.some.inj (hit.trans seen)
  have distinct := (A.program.validLayout_iff.mp A.layout).2.1
  let names := A.program.services.map Service.key
  let a : Fin names.length := ⟨i.val,by simp [names]⟩
  let b : Fin names.length := ⟨j.val,by simp [names]⟩
  have atNames : names.get b = names.get a := by
    simpa [names,a,b] using congrArg Service.key (eq.trans found.symm)
  have same := congrArg Fin.val (List.nodup_iff_injective_get.mp distinct atNames)
  exact Fin.ext same

end Installation

#print axioms Installation.computed_site
#print axioms Installation.submitted
#print axioms Installation.issued
#print axioms Installation.listed
#print axioms Program.validLayout_iff
#print axioms Program.undeclared
#print axioms Program.atRank_iff
#print axioms Selection.read_iff
#print axioms Source.trial_iff
#print axioms Source.enumerate_iff
#print axioms Source.packed_iff

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
