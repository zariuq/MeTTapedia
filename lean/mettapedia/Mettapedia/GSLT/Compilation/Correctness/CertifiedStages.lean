module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawPrograms
public import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource

/-!
# Installing an authored application with its inference family

A selection changes only the root application. The original certificates,
the complete library and the ownership of unselected declarations survive.
The application policy here is nominal, as in the owned evaluator.

Inference formation is separate from recognizing a declaration. The direct
reader requires a reconstructible sort assignment at each inference.
For rewrite and equation choices the reader accepts a finite list of
proposals or any level of the independent enumeration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Control (FrameSet)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ModuleGrammar ModuleGrammar.Proofs
open AuthoredCompilation (Declaration Proposals Signatures DeclaredImage)
open FormationLaws (relations ready prepared)
open TypedSourceContexts (ruleBody equationBody)

abbrev Request := Option (Path × List Expr)

def choose (q : Request) (docs : Files Authored) : Files Authored :=
  match q with
  | none => docs
  | some (path,args) => {docs with main := docs.main.select path args}

theorem change_entry (docs : Files Authored) (path : Path) (args : List Expr) :
    let ds := choose (some (path,args)) docs
    ds.library = docs.library ∧ ds.main.declarations = docs.main.declarations ∧
    ds.main.document.presentation.theories = docs.main.document.presentation.theories ∧
    ds.main.document.presentation.entry = some (path,args) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def assemble (q : Request) (trees : Files Atom) :=
  (Proofs.decode trees).bind (fun docs => Proofs.select (choose q docs))

theorem written (trees : Files Atom) : assemble none trees = Proofs.assemble trees := rfl

/-- An independent characterization by the owned application, including
the check of *all* inference sites against the selected vocabulary. -/
def Selected (q : Request) (trees : Files Atom) (s : Assembly) : Prop :=
  (∃ docs, Proofs.decode trees = some docs ∧ Proofs.Selected (choose q docs) s) ∧
  ready s.typed.context.signature

def read (q : Request) (trees : Files Atom) : Option Assembly :=
  (assemble q trees).filter (fun s => ready s.typed.context.signature)

theorem read_iff (q : Request) (trees : Files Atom) (s : Assembly) :
    read q trees = some s ↔ Selected q trees s := by
  simp only [read,Option.filter_eq_some_iff,assemble,Option.bind_eq_some_iff,
    Proofs.select_iff,Selected]

theorem selected_entry {q : Request} {trees : Files Atom} {s : Assembly}
    (h : Selected q trees s) :
    ∃ docs, Proofs.decode trees = some docs ∧
      Entry.choose (modules (choose q docs)) .nominal = some s.entry ∧
      Owned.apply docs.library (choose q docs).main = .ok s.family ∧
      s.family.objects = s.entry.value := by
  obtain ⟨⟨docs,decoded,_,same,chosen,used,agree,_⟩,_⟩ := h
  refine ⟨docs,decoded,(Entry.choose_iff ..).mpr ⟨same,chosen⟩,?_,agree⟩
  cases q <;> exact used

/-- The selected root cannot be exchanged for another at the same
entry, even when the lengths of both declaration tables coincide. -/
theorem application {trees : Files Atom} {s : Assembly} {p : Path} {args : List Expr}
    (h : Selected (some (p,args)) trees s) :
    s.entry.files.main.presentation.entry = some (p,args) := by
  obtain ⟨⟨_,_,_,same,_⟩,_⟩ := h
  rw [← same]
  rfl

theorem distinct {trees others : Files Atom} {s : Assembly} {p q : Path} {xs ys : List Expr}
    (h : Selected (some (p,xs)) trees s) (ne : p ≠ q) :
    ¬ Selected (some (q,ys)) others s := by
  intro k
  exact ne (Prod.mk.inj (Option.some.inj ((application h).symm.trans (application k)))).1

/-- Common fragment at one certificate. Projection checks the entire
library of ordinary documents before reusing its entry choice. -/
theorem ordinary (R : Reader) (input : Files String) (p : Reader.Parse)
    {trees : Files Atom} {s : Assembly}
    (parsed : R.fileTrees input p = some trees) (h : Selected none trees s)
    (plain : Reader.readFiles trees = some s.entry.files) :
    R.entry input .nominal p = some s.entry := by
  obtain ⟨⟨_,_,_,_,chosen,_⟩,_⟩ := h
  rw [← R.interpret_ordinary,Reader.interpret,parsed,Option.bind_some,Reader.ordinary,
    plain,Option.bind_some]
  exact (Entry.choose_iff ..).mpr ⟨rfl,chosen⟩

theorem blocked (R : Reader) (input : Files String) (p : Reader.Parse)
    {trees : Files Atom} {err : String}
    (parsed : R.fileTrees input p = some trees)
    (refused : LbnfDecode.decodeDocument trees.main = .error err)
    (policy : ApplicationPolicy) : R.entry input policy p = none := by
  rw [← R.interpret_ordinary,Reader.interpret,parsed,Option.bind_some,Reader.ordinary]
  cases ds : Reader.documents trees.library <;> simp [Reader.readFiles,ds,refused,Except.toOption]

abbrev Offers := Assembly → Proposals

def direct : Offers := fun s => AuthoredCompilation.selections [.source (relations s)]

def signatures (s : Assembly) : Signatures :=
  AuthoredCompilation.signatures [.source (relations s)]

def atLevel (n : Nat) : Offers := fun s => AuthoredCompilation.proposalsAt (signatures s) n

/-- The receiver must use precisely the argument declarations chosen
by this application, even if a custom proposer is used. -/
def installs (offers : Offers) (s : Assembly) : List Declaration :=
  (AuthoredCompilation.declarations (offers s) s.entry).filter fun d =>
    d.installation.receiver.relations == relations s

def Installed (offers : Offers) (s : Assembly) (d : Declaration) : Prop :=
  d.source = s.entry ∧ d.submitted ∈ offers s d.source ∧
    d.installation.receiver.relations = relations s

theorem installs_iff (offers : Offers) (s : Assembly) (d : Declaration) :
    d ∈ installs offers s ↔ Installed offers s d := by
  simp [installs,Installed,AuthoredCompilation.declarations_iff,and_assoc]

theorem levels_iff (s : Assembly) (d : Declaration) :
    (∃ n, d ∈ installs (atLevel n) s) ↔
      d.source = s.entry ∧ d.submitted.signature ∈ signatures s d.source ∧
      d.installation.receiver.relations = relations s := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨eq,member,same⟩ := (installs_iff ..).mp h
    exact ⟨eq,AuthoredCompilation.signature_of (signatures s) member,same⟩
  · rintro ⟨eq,chosen,same⟩
    obtain ⟨n,here⟩ := AuthoredCompilation.offered (signatures s) d chosen
    exact ⟨n,(installs_iff ..).mpr ⟨eq,
      ((AuthoredCompilation.declarations_iff ..).mp (here n le_rfl)).2,same⟩⟩

abbrev Output := Reader.Parse × Assembly × Declaration

def issue (offers : Offers) (batch : List (Reader.Parse × Assembly)) : List Output :=
  batch.flatMap fun (p,s) => (installs offers s).map fun d => (p,s,d)

def discover (R : Reader) (input : Files String) (q : Request) (offers : Offers) (n : Nat) :=
  (R.packed input n (read q)).map (issue offers)

def Accepted (R : Reader) (input : Files String) (q : Request) (offers : Offers)
    (p : Reader.Parse) (s : Assembly) (d : Declaration) : Prop :=
  (∃ trees, R.fileTrees input p = some trees ∧ Selected q trees s) ∧ Installed offers s d

/-- Chart saturation is the only bound required for the fixed proposals.
No first parse or first installation is preferred over another. -/
theorem discover_iff {R : Reader} {input : Files String} {q : Request} {offers : Offers}
    {n : Nat} {out : List Output} (done : discover R input q offers n = some out)
    (p : Reader.Parse) (s : Assembly) (d : Declaration) :
    (p,s,d) ∈ out ↔ Accepted R input q offers p s d := by
  obtain ⟨batch,packed,rfl⟩ := Option.map_eq_some_iff.mp done
  have found : (p,s) ∈ batch ↔ ∃ trees, R.fileTrees input p = some trees ∧ Selected q trees s := by
    rw [R.packed_at input n packed,Reader.interpret,Option.bind_eq_some_iff]
    exact exists_congr fun t => and_congr_right (fun _ => read_iff q t s)
  rw [Accepted,← found,← installs_iff]
  constructor
  · intro h
    obtain ⟨⟨_,_⟩,mem,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨_,here,eq⟩ := List.mem_map.mp hit
    cases eq
    exact ⟨mem,here⟩
  · exact fun ⟨mem,here⟩ => List.mem_flatMap.mpr ⟨(p,s),mem,List.mem_map_of_mem here⟩

theorem enumerate_iff (R : Reader) (input : Files String) (q : Request) (offers : Offers)
    (p : Reader.Parse) (s : Assembly) (d : Declaration) :
    (∃ n, (p,s,d) ∈ issue offers (R.enumerate input (read q) n)) ↔
      Accepted R input q offers p s d := by
  have first : (∃ n, (p,s) ∈ R.enumerate input (read q) n) ↔
      ∃ trees, R.fileTrees input p = some trees ∧ Selected q trees s := by
    rw [R.enumerate_at,Reader.interpret,Option.bind_eq_some_iff]
    exact exists_congr fun t => and_congr_right (fun _ => read_iff q t s)
  rw [Accepted,← first,← installs_iff]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨⟨_,_⟩,mem,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨_,here,eq⟩ := List.mem_map.mp hit
    cases eq
    exact ⟨⟨n,mem⟩,here⟩
  · rintro ⟨⟨n,mem⟩,here⟩
    exact ⟨n,List.mem_flatMap.mpr ⟨(p,s),mem,List.mem_map_of_mem here⟩⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages
