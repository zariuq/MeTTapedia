module

public import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementFamily
public import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementSource
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementDeclarations

/-!
# Replacements at the point of a module application

A theory parameter can be instantiated more than once, with different
visible field names. The application plan identifies the parent values
of each occurrence. Elaborate the attached declaration blocks against
those particular parents. Sharing a value through a let retains its
origins. Distinct calls get disjoint origins, including across imports.

The same lookup, order, scoping and transport apply to a constructor
used in a movement, a condition or a judgment. A join of alternative
spellings must agree on every common declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed.Modules

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LanguageDef.ModuleSource
open LanguageDef.ModuleSource.Movements (Section)
open LbnfDecode (Decode)
open ModuleGrammar (Files Reader)
open ModuleGrammar.Reader (Parse)

abbrev Page := Frame Section

inductive Instruction where
  | introduce (block : Block)
  | replace (rows : List Written)

def instruction (owner : String) (atom : Atom) : Decode Instruction := do
  if (← LbnfDecode.node atom).1 = "BReplacements" then
    return .replace (← declarations atom)
  return .introduce (← (LbnfDecode.block atom).run' (owner,0))

def execute (inst : Nat) (page : Page) : Instruction → Option Page
  | .introduce b => do
    let family ← (page.family.act inst b).toOption
    return {page with family}
  | .replace rows => page.traverse rows

theorem typed_extension {inst : Nat} {before after : Page} {rows : List Written}
    (ok : execute inst before (.replace rows) = some after)
    (coherent : ReplacementTransport.TermLabelsCoherent before.family.objects)
    (valid : LanguageDef.ModuleAlgebra.Valid before.family.objects.entries.toFinset)
    (name : String) :
    before.origins = after.origins ∧
    ∃ ops, emit before.scope rows = some (after.scope,ops) ∧ ops.length = rows.length ∧
      ∀ {F Γ x T}, LanguageDef.WellSorted.HasType (flattenRaw name before.family.objects) F Γ x T →
        LanguageDef.WellSorted.HasType (flattenRaw name after.family.objects) F Γ (transfer ops x) T := by
  change before.traverse rows = some after at ok
  exact ⟨(Frame.projection ok).2.1,Frame.typed ok coherent valid name⟩

/-- A body is attached to one instance, even when it contains no
ordinary syntax blocks. Positions also distinguish adjacent clauses. -/
structure Body where
  owner : String
  blocks : List Atom

def extend (inst : Nat) (base : Page) (body : Body) : Option Page := do
  let (program,extra) ← (Movements.layout body.owner body.blocks Instruction.introduce
    (instruction body.owner)).toOption
  let put := fun (current : Page) i =>
    {current with family := current.family.attach inst body.owner extra i}
  let mut page := put base 0
  for (op,i) in program.zipIdx do
    page := put (← execute inst page op) (i+1)
  return page

abbrev Table := List (Nat × Page)

def visible (done : Table) : List Nat → Option Page
  | [] => some ⟨.empty,[]⟩
  | [i] => done.lookup i
  | i :: j :: tail => do
    let left ← done.lookup i
    left.join (← visible done (j :: tail))

/-- The declarations in scope at an application are exactly those
of the parent occurrences. In particular evaluating another argument
earlier does not put its declarations in scope. -/
theorem visible_iff {done : Table} {ids : List Nat} {page : Page}
    (found : visible done ids = some page) (item : Owned.Item Section) :
    item ∈ page.family.items ↔
      ∃ i ∈ ids, ∃ p, done.lookup i = some p ∧ item ∈ p.family.items := by
  induction ids generalizing page with
  | nil =>
    cases found
    simp [Owned.Family.empty]
  | cons i is ih =>
    cases is with
    | nil =>
      rw [visible] at found
      simp [found]
    | cons j tail =>
      rw [visible] at found
      obtain ⟨l,atLeft,rest⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨r,atRight,shared⟩ := Option.bind_eq_some_iff.mp rest
      rw [Frame.join_origins shared,ih atRight]
      constructor
      · rintro (mem | ⟨k,used,s,seen,mem⟩)
        · exact ⟨i,.head _,l,atLeft,mem⟩
        · exact ⟨k,.tail _ used,s,seen,mem⟩
      · rintro ⟨k,used,s,seen,mem⟩
        rcases List.mem_cons.mp used with rfl | later
        · obtain rfl := Option.some.inj (atLeft.symm.trans seen)
          exact .inl mem
        · exact .inr ⟨k,later,s,seen,mem⟩

theorem unused (done : Table) (i : Nat) (other : Page) (ids : List Nat)
    (away : i ∉ ids) : visible ((i,other) :: done) ids = visible done ids := by
  induction ids with
  | nil => rfl
  | cons j js ih =>
    have ne : i ≠ j := by intro eq; exact away (List.mem_cons.mpr (.inl eq))
    have rest : i ∉ js := fun mem => away (List.mem_cons_of_mem _ mem)
    have lookup : ((i,other) :: done).lookup j = done.lookup j := by
      have diff : (j == i) = false := by simp [Ne.symm ne]
      simp only [List.lookup,diff]
    cases js with
    | nil => exact lookup
    | cons k ks =>
      rw [visible,visible,lookup,ih rest]

/-- Group raw blocks *after* reading the qualified declaration names.
No field lookup is performed while reading the formal parameter list. -/
def source (tree : Atom) : Option (ParametricAssembly.Source Body) := do
  let d ← (ParametricAssembly.decompose tree).toOption
  return ⟨d.spine,d.blocks.map fun (name,blocks) =>
    (name,[⟨d.spine.name ++ "." ++ name,blocks⟩])⟩

abbrev Applications := ParametricAssembly.Entry Body
abbrev ImportPage := String → String → StateT Nat Option Page

/-- Imported applications receive their own interval of introduction
numbers. A reserved interval of the caller never overlaps a child. -/
def run (load : ImportPage) (plan : Applications) : StateT Nat Option Page := do
  let start ← get
  set (start + plan.nodes.length)
  let mut table : Table := []
  for (site,layer) in plan.nodes do
    guard (site.id < plan.nodes.length && (table.lookup site.id).isNone)
    let some base := visible table site.parents | failure
    let next ← match layer with
      | .own [body] => do
        let some result := extend (start + site.id) base body | failure
        pure result
      | .own _ => failure
      | .imported file name => do
        guard site.parents.isEmpty
        load file name
    table := (site.id,next) :: table
  for ids in plan.checks do
    guard (visible table ids).isSome
  let (_,root) :: _ := table | failure
  return root

/-- Closed imports use exactly the same application reader. The
number of available files bounds acyclic import depth. -/
def assemble (library : List (String × Atom)) : Nat →
    ParametricAssembly.Source Body → StateT Nat Option Page
  | 0, _ => failure
  | fuel + 1, d => do
    let .ok p := ParametricAssembly.plan d | failure
    run (fun file name => do
      let some tree := library.lookup file | failure
      let some imported := source tree | failure
      assemble library fuel {imported with spine := {imported.spine with entry := some ([name],[])}}) p

theorem selected_only (library : List (String × Atom)) (fuel : Nat)
    (s : ParametricAssembly.Source Body) {entry p}
    (selection : ParametricAssembly.applications s.spine = .ok (entry,p)) :
    assemble library fuel (s.restrict p) = assemble library fuel s := by
  cases fuel with
  | zero => rfl
  | succ n => rw [assemble,assemble,ParametricAssembly.plan_restrict s selection]

def receive (docs : Files Atom) : Option Page := do
  guard (docs.library.map Prod.fst).Nodup
  (assemble docs.library (docs.library.length+1) (← source docs.main)).run' 0

def read (r : Reader) (input : Files String) (rounds : Nat) :=
  r.packed input rounds receive

theorem read_iff {r : Reader} {input : Files String} {rounds : Nat} {out : List (Parse × Page)}
    (compiled : read r input rounds = some out) (p : Page) :
    (∃ derivation, (derivation,p) ∈ out) ↔
      ∃ docs, r.Parses input docs ∧ receive docs = some p :=
  r.packed_iff input rounds compiled p

#print axioms typed_extension
#print axioms visible_iff
#print axioms selected_only
#print axioms read_iff

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed.Modules
