module

public import Mettapedia.GSLT.Dynamics.RegionPortfolio
public import Mettapedia.Machines.Cursor.TailSummary
public import Mettapedia.Machines.DemandSummary
public import Mettapedia.Languages.MeTTa.OSLFCore.Atom

/-!
# Structural evidence at an HE call boundary

A call may carry a variable through an ordinary occurrence or through a
saved bindings object. Return markers are symbols in the original syntax.
An evaluated mark, a string with the same spelling and a captured variable
answer different questions.

These results concern immutable syntax under a fixed interpretation of
symbols and grounded leaves. A caller may lack any subset of the header
facts. Establishing them on native objects, recognizing stable leaves,
and keeping those objects alive are implementation obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.StructuralAdmission

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.Cursor.TailSummary
open Mettapedia.GSLT.Dynamics.RegionObservations (Family)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)

/-- A stable grounded leaf cannot be a container of saved bindings.
The converse is unnecessary, for instance on external resources. -/
structure Ground where
  saved : GroundedValue → List String
  stable : GroundedValue → Bool
  noSaved : ∀ g, stable g = true → saved g = []

structure Observation where
  support : List String
  marker : Bool
  deriving DecidableEq, Repr

variable (g : Ground)

/- The reference reads every leaf, retaining support in occurrence order. -/
mutual
  def read : Atom → Observation
    | .symbol s => ⟨[], decide (Atom.symbol s = Atom.empty ∨ Atom.symbol s = Atom.notReducible)⟩
    | .var v => ⟨[v], false⟩
    | .grounded v => ⟨g.saved v, false⟩
    | .expression xs => readAll xs
  def readAll : List Atom → Observation
    | [] => ⟨[], false⟩
    | x :: xs =>
      let a := read x
      let b := readAll xs
      ⟨a.support ++ b.support, a.marker || b.marker⟩
end

structure Header where
  variableSeen : Bool
  stable : Bool
  mayMark : Bool
  deriving DecidableEq, Repr

def Header.skip (h : Header) := !h.variableSeen && h.stable

def Header.prepend (a b : Header) : Header :=
  ⟨Mode.any.step a.variableSeen b.variableSeen, Mode.all.step a.stable b.stable,
    Mode.any.step a.mayMark b.mayMark⟩

/- Until a symbol has been classified, its presence forces a marker scan. -/
variable (classified : String → Bool)

mutual
  def header : Atom → Header
    | .symbol s => ⟨false, true, !classified s || s == "Empty" || s == "NotReducible"⟩
    | .var _ => ⟨true, true, false⟩
    | .grounded v => ⟨false, g.stable v, false⟩
    | .expression xs => headerAll xs
  def headerAll : List Atom → Header
    | [] => ⟨Mode.any.unit, Mode.all.unit, Mode.any.unit⟩
    | x :: xs => (header x).prepend (headerAll xs)
end

theorem constituents (xs : List Atom) :
    headerAll g classified xs =
      ⟨bitFold .any (xs.map fun x => (header g classified x).variableSeen),
       bitFold .all (xs.map fun x => (header g classified x).stable),
       bitFold .any (xs.map fun x => (header g classified x).mayMark)⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [headerAll, ih]
    rfl

def Sound (h : Header) (o : Observation) : Prop :=
  (h.skip = true → o.support = []) ∧ (h.mayMark = false → o.marker = false)

private theorem add_child {a b : Header} {x y : Observation}
    (hx : Sound a x) (hy : Sound b y) :
    Sound (a.prepend b) ⟨x.support ++ y.support, x.marker || y.marker⟩ := by
  constructor
  · intro h
    have both : a.skip = true ∧ b.skip = true := by
      simpa [Header.prepend, Header.skip, Mode.step, and_assoc, and_left_comm, and_comm] using h
    simp [hx.1 both.1, hy.1 both.2]
  · intro h
    have both : a.mayMark = false ∧ b.mayMark = false := by
      simpa [Header.prepend, Mode.step] using h
    simp [hx.2 both.1, hy.2 both.2]

private theorem marker_code (s : String) :
    decide (Atom.symbol s = Atom.empty ∨ Atom.symbol s = Atom.notReducible) =
      (s == "Empty" || s == "NotReducible") := by
  change decide (Atom.symbol s = .symbol "Empty" ∨ Atom.symbol s = .symbol "NotReducible") = _
  apply Bool.eq_iff_iff.mpr
  simp

theorem header_sound (a : Atom) : Sound (header g classified a) (read g a) := by
  induction a using Atom.rec (motive_2 := fun xs =>
      Sound (headerAll g classified xs) (readAll g xs)) with
  | symbol s =>
    simp only [Sound, header, read, marker_code]
    simp
    exact fun _ a b => ⟨a, b⟩
  | var v => simp [Sound, header, read, Header.skip]
  | grounded v => simpa [Sound, header, read, Header.skip] using g.noSaved v
  | expression xs ih => exact ih
  | nil => simp [Sound, headerAll, readAll]
  | cons x xs ih rest => exact add_child ih rest

variable (known : Atom → Bool)

/- An unavailable header forces a visit. Children can still be skipped
independently when the root contains a variable or a saved environment. -/
mutual
  def collect (a : Atom) : List String :=
    if known a && (header g classified a).skip then [] else
    match a with
    | .symbol _ => []
    | .var v => [v]
    | .grounded v => g.saved v
    | .expression xs => collectAll xs
  def collectAll : List Atom → List String
    | [] => []
    | x :: xs => collect x ++ collectAll xs
end

theorem collect_exact (a : Atom) : collect g classified known a = (read g a).support := by
  induction a using Atom.rec (motive_2 := fun xs =>
      collectAll g classified known xs = (readAll g xs).support) with
  | symbol s => simp [collect, read]
  | var v => simp [collect, read, header, Header.skip]
  | grounded v =>
    rw [collect]
    split
    · exact ((header_sound g classified _).1 (Bool.and_eq_true _ _ |>.mp ‹_›).2).symm
    · rfl
  | expression xs ih =>
    rw [collect]
    split
    · exact ((header_sound g classified _).1 (Bool.and_eq_true _ _ |>.mp ‹_›).2).symm
    · exact ih
  | nil => rfl
  | cons x xs ih rest => simp only [collectAll, readAll, ih, rest]

def inspect (a : Atom) : Observation :=
  ⟨collect g classified known a, if known a && !(header g classified a).mayMark
    then false else (read g a).marker⟩

theorem inspect_exact (a : Atom) : inspect g classified known a = read g a := by
  unfold inspect
  rw [collect_exact]
  split
  · rename_i h
    have clear : (header g classified a).mayMark = false := by
      simpa using (Bool.and_eq_true _ _ |>.mp h).2
    rw [← (header_sound g classified a).2 clear]
  · rfl

theorem applicable (obs : Family Observation) (cases : Set Atom) :
    known ∈ available (inspect g classified) (read g) obs cases := by
  intro a _ question
  rw [inspect_exact]

/-- With a classified symbol table the marker bit is exact, even when
the governing term also has free variables. -/
theorem classified_exact (a : Atom) :
    (header g (fun _ => true) a).mayMark = (read g a).marker := by
  induction a using Atom.rec (motive_2 := fun xs =>
      (headerAll g (fun _ => true) xs).mayMark = (readAll g xs).marker) with
  | symbol s =>
    simp only [header, read, marker_code]
    rfl
  | var | grounded | nil => rfl
  | expression xs ih => exact ih
  | cons x xs ih rest => simp only [headerAll, Header.prepend, Mode.step, readAll, ih, rest]

/-- Every occurrence, including a repeated capture, can be consumed
in the original order by an independently chosen continuation. -/
theorem deliver {Result : Type} (consume : List String → Bool → Result) (a : Atom) :
    consume (inspect g classified known a).support (inspect g classified known a).marker =
      consume (read g a).support (read g a).marker := by
  rw [inspect_exact]

namespace Shared

open Mettapedia.Machines

/-- An expression stores its children as addresses, possibly repeated.
Its label contains no copy of their syntax or their summaries. -/
inductive Label
  | symbol (name : String)
  | variableName (name : String)
  | ground (value : GroundedValue)
  | node

def expand : Label → List Atom → Atom
  | .symbol s, _ => .symbol s
  | .variableName x, _ => .var x
  | .ground v, _ => .grounded v
  | .node, xs => .expression xs

def combine : Label → List Header → Header
  | .node, parts => parts.foldr Header.prepend ⟨false, true, false⟩
  | leaf, _ => header g classified (expand leaf [])

theorem header_expand (tag : Label) (xs : List Atom) :
    combine g classified tag (xs.map (header g classified)) =
      header g classified (expand tag xs) := by
  cases tag with
  | node =>
    change (xs.map (header g classified)).foldr Header.prepend ⟨false, true, false⟩ =
      headerAll g classified xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.foldr_cons, headerAll, ih]
  | _ => rfl

variable (graph : DemandSummary.Graph Label)

theorem eager_header (i : Nat) :
    DemandSummary.eager graph (combine g classified) i =
      header g classified (DemandSummary.eager graph expand i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    conv_lhs => rw [DemandSummary.eager]
    conv_rhs => rw [DemandSummary.eager, ← header_expand, List.map_map]
    congr 1
    apply List.map_congr_left
    intro child _
    exact ih child.val child.isLt

/-- The first request visits an address at most once. Repeating the
request computes no new nodes, even if the syntax has many paths. -/
theorem reuse (i : Nat) (cache : DemandSummary.Cache Header)
    (ok : DemandSummary.Sound graph (combine g classified) cache) :
    let result := DemandSummary.demand graph (combine g classified) i cache
    result.value = header g classified (DemandSummary.eager graph expand i) ∧
    result.computed.Nodup ∧
    (DemandSummary.demand graph (combine g classified) i result.cache).computed = [] := by
  dsimp only
  have valid := DemandSummary.demand_valid graph (combine g classified) i cache ok
  exact ⟨valid.value_eq.trans (eager_header g classified graph i), valid.nodup,
    by rw [DemandSummary.demand_again]⟩

/-- A revision names changed local labels and edges. A previously shared
child may become a marker or a carrier of saved bindings. -/
theorem revised (after : DemandSummary.Graph Label) (changed : Nat → Bool)
    (revision : DemandSummary.Revision graph after changed)
    (cache : DemandSummary.Cache Header)
    (ok : DemandSummary.Sound graph (combine g classified) cache) (i : Nat) :
    let repaired := DemandSummary.invalidate graph changed cache
    let result := DemandSummary.demand after (combine g classified) i repaired
    Sound result.value (read g (DemandSummary.eager after expand i)) ∧
    (DemandSummary.affected graph changed i = false → repaired i = cache i) := by
  dsimp only
  have safe := DemandSummary.invalidate_sound graph after _ changed revision cache ok
  rw [(reuse g classified after i _ safe).1]
  exact ⟨header_sound g classified _, DemandSummary.unaffected_cache_retained graph changed cache i⟩

end Shared

namespace Controls

def ground : Ground where
  saved
    | .custom "Bindings" name => [name]
    | _ => []
  stable
    | .custom .. => false
    | _ => true
  noSaved := by intro v; cases v <;> simp

def saved := Atom.grounded (.custom "Bindings" "a")

def data := Atom.expression [.symbol "row", .grounded (.string "Empty")]

def captured := Atom.expression [data, saved, .var "b", data, saved]

theorem closed_child :
    (header ground (fun _ => true) data).skip = true ∧
    inspect ground (fun _ => true) (fun _ => true) captured =
      ⟨["a", "b", "a"], false⟩ := by decide

/-- Neither no syntactic variables alone nor stability alone suffices. -/
theorem two_requirements :
    (header ground (fun _ => true) saved).variableSeen = false ∧
    (read ground saved).support = ["a"] ∧
    (header ground (fun _ => true) (.var "b")).stable = true ∧
    (read ground (.var "b")).support = ["b"] := by decide

theorem return_markers :
    (header ground (fun _ => true) data).mayMark = false ∧
    (header ground (fun _ => false) data).mayMark = true ∧
    (inspect ground (fun _ => false) (fun _ => true) data).marker = false ∧
    (inspect ground (fun _ => true) (fun _ => false)
      (.expression [data, .expression [Atom.empty]])).marker = true ∧
    (inspect ground (fun _ => true) (fun _ => true)
      (.expression [Atom.notReducible, data])).marker = true := by decide

open Mettapedia.Machines

/-- Node one uses node zero twice. Node two is independent. -/
def twin (s : String) : DemandSummary.Graph Shared.Label where
  label
    | 0 => .symbol s
    | 1 => .node
    | _ => .variableName "b"
  children
    | 1 => [0, 0]
    | _ => []

def summarize := Shared.combine ground (fun _ => true)

theorem duplicate_edges :
    DemandSummary.eager (twin "x") Shared.expand 1 = .expression [.symbol "x", .symbol "x"] ∧
    (DemandSummary.demand (twin "x") summarize 1 (fun _ => none)).computed = [0, 1] := by
  decide +kernel

theorem stale_parent :
    (DemandSummary.eager (twin "x") summarize 1).mayMark = false ∧
    (DemandSummary.eager (twin "Empty") summarize 1).mayMark = true ∧
    ∀ cache : DemandSummary.Cache Header,
      DemandSummary.invalidate (twin "x") (· == 0) cache 1 = none ∧
      DemandSummary.invalidate (twin "x") (· == 0) cache 2 = cache 2 := by
  refine ⟨?_, ?_, fun cache => ?_⟩
  · decide +kernel
  · decide +kernel
  · have dirty : DemandSummary.affected (twin "x") (· == 0) 1 = true := by decide +kernel
    have clean : DemandSummary.affected (twin "x") (· == 0) 2 = false := by decide +kernel
    simp [DemandSummary.invalidate, dirty, clean]

end Controls

end Mettapedia.Languages.MeTTa.HE.StructuralAdmission

