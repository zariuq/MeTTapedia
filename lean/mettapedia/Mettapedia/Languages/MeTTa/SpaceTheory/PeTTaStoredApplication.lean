module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTa

/-! # PeTTa application from physical stored declarations
The entered call has its argument values. Scan its captured atoms, retain
the physical ID and the actual one-way argument bindings in each hit, and
classify absence using the arities of this head (including its misses).
The bag of citations and the ordered activations are distinct observers.
This is the existing value matcher, not open or cyclic two-way unification. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStoredApplication
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open PeTTaPresentation (readEquation)

abbrev Slot := Nat × Equation
def declarations (atoms : List Atom) (offset : Nat := 0) : List Slot :=
  (atoms.zipIdx offset).filterMap fun (a,i) => (readEquation a).map (i,·)

private theorem indexed {atoms : List Atom} {program : Program} (h : Indexes atoms program)
    (offset : Nat) : (declarations atoms offset).map Prod.snd = program.equations := by
  induction h generalizing offset with
  | nil => rfl
  | equation head args body tail ih =>
    simpa [declarations,List.zipIdx_cons,List.filterMap_cons] using ih (offset+1)
  | declaration subject type_ tail ih =>
    simpa [declarations,List.zipIdx_cons,List.filterMap_cons] using ih (offset+1)
  | fact form ref _ tail ih =>
    simpa [declarations,List.zipIdx_cons,PeTTaPresentation.readEquation_eq_none ref] using ih (offset+1)

def named (atoms : List Atom) (head : String) : List Slot :=
  (declarations atoms).filter (fun x => x.2.head == head)

theorem named_exact (atoms : List Atom) (head : String) :
    (named atoms head).map Prod.snd = ((index atoms).equations.filter (fun e => e.head == head)) := by
  rw [← indexed (index_exact atoms) 0]
  simp [named,List.filter_map,Function.comp_def]

structure Hit where
  id : Nat
  equation : Equation
  bindings : Subst
  deriving Repr

def select (args : List Atom) (s : Slot) : Option Hit :=
  (matchValue.matchValues [] s.2.arguments args).map (fun b => ⟨s.1,s.2,b⟩)
def hits (atoms : List Atom) (head : String) (values : List Atom) :=
  (named atoms head).filterMap (select values)
def activate (h : Hit) : Eval.Control := .evaluate h.bindings h.equation.body
def arities (atoms : List Atom) (head : String) :=
  (named atoms head).map (fun s => s.2.arguments.length)

theorem slot_iff (atoms : List Atom) (i : Nat) (e : Equation) :
    (i,e) ∈ declarations atoms ↔ ∃ atom, atoms[i]? = some atom ∧ readEquation atom = some e := by
  simp only [declarations,List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,j⟩,atJ,h⟩
    obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨a,List.mem_zipIdx_iff_getElem?.mp atJ,hv⟩
  · rintro ⟨a,atI,eq⟩
    exact ⟨(a,i),List.mem_zipIdx_iff_getElem?.mpr atI,by simp [eq]⟩

/-- Local replay: the ID denotes its literal declaration and the binding
list is produced by matching its argument *list*, without evaluating its body. -/
theorem hit_iff (atoms : List Atom) (head : String) (args : List Atom) (h : Hit) :
    h ∈ hits atoms head args ↔ (∃ atom, atoms[h.id]?=some atom ∧ readEquation atom=some h.equation) ∧
      h.equation.head=head ∧ matchValue.matchValues [] h.equation.arguments args=some h.bindings := by
  simp only [hits,List.mem_filterMap,named,List.mem_filter,beq_iff_eq,select]
  constructor
  · rintro ⟨⟨i,e⟩,⟨mem,same⟩,hit⟩
    obtain ⟨b,match_,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨(slot_iff ..).mp mem,same,match_⟩
  · rintro ⟨atI,same,match_⟩
    exact ⟨(h.id,h.equation),⟨(slot_iff ..).mpr atI,same⟩,by simp [match_]⟩

theorem arities_exact (atoms : List Atom) (head : String) :
    arities atoms head = Eval.arities (index atoms) head := by
  rw [Eval.arities,← named_exact]; simp [arities,List.map_map,Function.comp_def]

theorem hits_exact (atoms : List Atom) (head : String) (values : List Atom) :
    (hits atoms head values).map activate = Eval.clauses (index atoms) head values := by
  rw [Eval.clauses,← indexed (index_exact atoms) 0]
  simp only [hits,named,List.map_filterMap,List.filterMap_map]
  induction declarations atoms with
  | nil => rfl
  | cons s rest ih =>
    by_cases h : s.2.head=head <;> cases m : matchValue.matchValues [] s.2.arguments values <;>
      simp [select,activate,h,m,Function.comp_def] at ih ⊢ <;> rw [ih]

/-- No stored clause instance succeeded. An empty bag of bodies is not
by itself the public answer; the arities still distinguish three cases. -/
theorem absent_iff (atoms : List Atom) (head : String) (args : List Atom) :
    hits atoms head args = [] ↔ ∀ s ∈ named atoms head, matchValue.matchValues [] s.2.arguments args = none := by
  simp [hits,List.filterMap_eq_nil_iff,select]

def dispatch (atoms : List Atom) (head : String) (values : List Atom) : Eval.Control :=
  match hits atoms head values with
  | first::rest => .sequence (activate first :: rest.map activate) []
  | [] =>
    let as := arities atoms head
    if values.length ∈ as then .sequence [] []
    else if as.all (· < values.length) && !as.isEmpty then
      .fault (.overApplication head (as.foldr Eval.insertArity []) values.length)
    else .returned [Eval.partialValue head values]

theorem dispatch_exact (atoms : List Atom) (head : String) (values : List Atom) :
    dispatch atoms head values = Eval.application (index atoms) head values := by
  rw [Eval.application,← hits_exact]
  unfold dispatch
  cases hits atoms head values <;> simp [arities_exact,Eval.knownArities]

/-- The issued citation bag is insensitive to the traversal order of
already identified slots; equal copies are still different choices. -/
theorem permuted_slots (args : List Atom) {a b : List Slot} (p : a.Perm b) :
    (a.filterMap (select args) : Multiset Hit) = (b.filterMap (select args) : Multiset Hit) :=
  Multiset.coe_eq_coe.mpr (p.filterMap _)

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStoredApplication
