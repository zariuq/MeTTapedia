module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInference
public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativeGrowth

/-!
# From a family of checked inferences to ordered provider replies

The result of an inference is read from its selected conclusion. An
answer retains the position of its submitted tree even when another
tree computes the same tuple. The provider publishes all checked rows
for the requested predicate. Native field matching selects the ones
that satisfy the caller's inputs, aliases and output bindings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open AuthoredStages.Derived.Ordered (Native.Reply)
open AuthoredStages.Derived.Ordered
open ModuleGrammar (Files)

/-- Table and proof identity are independent. In particular two submissions
of the very same tree occupy two different positions. -/
structure Origin where
  position : Nat
  receipt : Receipt
  deriving Repr

structure Answer where
  head : String
  tuple : List Pattern
  deriving DecidableEq, Repr

structure Row extends Answer where
  origin : Origin
  deriving Repr

namespace Family

variable (f : Family)

def root (j : f.J) : f.Question := ⟨(0 : Nat),[],j⟩

def row (j : f.J) : Answer := ⟨(f.headers.get j.1).name,j.2⟩

/-- Derive the output independently of the caller's proposed bindings.
A top-level hypothesis cannot grant an answer. -/
def conclude : Receipt → Option f.J
  | .hyp _ => none
  | .rule i args _ => do
    let r ← f.rules[i]?
    readCall f.object f.headers [] (assign args) r.conclusion

def check (p : Receipt) : Option Answer := do
  let j ← f.conclude p
  let _ ← f.replay (f.root j) p
  return f.row j

theorem check_iff (p : Receipt) (a : Answer) :
    f.check p = some a ↔
      ∃ (j : f.J) (d : f.Evidence (f.root j)),
        f.conclude p = some j ∧ f.replay (f.root j) p = some d ∧ f.row j = a := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  exact exists_congr fun _ => exists_and_left.symm

/-- The issued conclusion really belongs to the telescope program. -/
theorem returns {p : Receipt} {a : Answer} (h : f.check p = some a) :
    ∃ (j : f.J) (d : f.Evidence (f.root j)), f.row j = a ∧
      f.replay (f.root j) p = some d ∧
      JudgmentCalls.returns f.layout (f.root j) (JudgmentCalls.emit f.layout d) := by
  obtain ⟨j,d,_,issued,rfl⟩ := (f.check_iff ..).mp h
  obtain ⟨u,⟨read,printed⟩,_⟩ := f.compiled issued
  exact ⟨j,u,rfl,read,printed⟩

def rows (ps : List Receipt) : List Row :=
  ps.zipIdx.filterMap fun (p,i) => (f.check p).map (fun a => ⟨a,⟨i,p⟩⟩)

theorem rows_iff {ps : List Receipt} (x : Row) :
    x ∈ f.rows ps ↔
      ps[x.origin.position]? = some x.origin.receipt ∧
      f.check x.origin.receipt = some x.toAnswer := by
  obtain ⟨a,i,p⟩ := x
  simp [rows,List.mem_filterMap,Option.map_eq_some_iff,List.mem_zipIdx_iff_getElem?]

def table (ps : List Receipt) (name : String) : List Row :=
  (f.rows ps).filter (·.head == name)

def provider (ps : List Receipt) : Engine.RelationEnv where
  tuples name _ := (f.table ps name).map (·.tuple)

theorem supplies {ps : List Receipt} {name : String} {args tuple : List Pattern} :
    tuple ∈ (f.provider ps).tuples name args ↔
      ∃ p ∈ ps, f.check p = some ⟨name,tuple⟩ := by
  constructor
  · intro h
    obtain ⟨⟨⟨head,ts⟩,i,p⟩,hit,rfl⟩ := List.mem_map.mp h
    obtain ⟨member,eq⟩ := List.mem_filter.mp hit
    obtain ⟨seen,checked⟩ := (f.rows_iff _).mp member
    have same : head = name := beq_iff_eq.mp eq
    subst name
    exact ⟨p,List.mem_of_getElem? seen,checked⟩
  · rintro ⟨p,h,yes⟩
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp h
    exact List.mem_map.mpr ⟨⟨⟨name,tuple⟩,i,p⟩,List.mem_filter.mpr
      ⟨(f.rows_iff _).mpr ⟨atIndex,yes⟩,beq_self_eq_true _⟩,rfl⟩

theorem more {ps qs : List Receipt} (extension : ps ⊆ qs) :
    Native.Extends (f.provider ps) (f.provider qs) := by
  intro rel args tuple h
  obtain ⟨p,member,checked⟩ := f.supplies.mp h
  exact f.supplies.mpr ⟨p,extension member,checked⟩

theorem retains {ps qs : List Receipt} {r : Row} (start : ps <+: qs) (seen : r ∈ f.rows ps) :
    r ∈ f.rows qs := by
  obtain ⟨tail,rfl⟩ := start
  obtain ⟨atIndex,valid⟩ := (f.rows_iff _).mp seen
  exact (f.rows_iff _).mpr ⟨by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atIndex).choose,atIndex],valid⟩

end Family

structure Tagged where
  origin : Option Origin
  reply : Native.Reply

namespace Family

variable (f : Family) (ps : List Receipt) (l : LanguageDef.Source)
  (s : Frame) (bs : Bindings) (label : String) (args : List Pattern) (z : Bindings)

/-- Built-in tuples have no authored proof. The distinction survives
even if a built-in tuple coincides with a user-supplied tuple. -/
def candidates : List (Option Origin × List Pattern) :=
  match Guard.offer (some s) bs args with
  | none => []
  | some request =>
    (Engine.builtinRelationTuples l label request).map (none,·) ++
      (f.table ps label).map fun x => (some x.origin,x.tuple)

def replies : List Tagged :=
  (f.candidates ps l s bs label args).flatMap fun (o,t) =>
    ((Guard.accept (some s) bs args t).filter fun δ => decide (mergeBindings bs δ = some z)).map
      fun δ => ⟨o,⟨t,δ⟩⟩

theorem candidates_eq :
    (f.candidates ps l s bs label args).map Prod.snd =
      Guard.provided (some s) (f.provider ps) l bs label args := by
  unfold candidates Guard.provided
  cases h : Guard.offer (some s) bs args <;> simp [List.map_map,Function.comp_def,provider]

/-- Equality of lists keeps both multiplicity and execution order. -/
theorem erase :
    (f.replies ps l s bs label args z).map Tagged.reply =
      Native.replies (f.provider ps) l s bs label args z := by
  rw [Native.replies,← f.candidates_eq]
  simp only [List.flatMap_map,replies,List.map_flatMap,List.map_map]
  rfl

theorem supplied {o : Origin} {r : Native.Reply}
    (seen : ⟨some o,r⟩ ∈ f.replies ps l s bs label args z) :
    ps[o.position]? = some o.receipt ∧
      f.check o.receipt = some ⟨label,r.tuple⟩ ∧
      r.extension ∈ Guard.accept (some s) bs args r.tuple ∧
      mergeBindings bs r.extension = some z := by
  obtain ⟨⟨origin,t⟩,hit,used⟩ := List.mem_flatMap.mp seen
  obtain ⟨δ,good,eq⟩ := List.mem_map.mp used
  cases eq
  obtain ⟨accept,merged⟩ := List.mem_filter.mp good
  unfold candidates at hit
  split at hit
  · contradiction
  rcases List.mem_append.mp hit with builtin | issued
  · simp at builtin
  · obtain ⟨x,table,eq⟩ := List.mem_map.mp issued
    obtain ⟨source,head⟩ := List.mem_filter.mp table
    obtain ⟨index,check⟩ := (f.rows_iff _).mp source
    obtain ⟨origin,tuple⟩ := Prod.mk.inj eq
    obtain rfl := Option.some.inj origin
    subst t
    obtain rfl := beq_iff_eq.mp head
    exact ⟨index,check,accept,of_decide_eq_true merged⟩

theorem query_iff :
    f.replies ps l s bs label args z ≠ [] ↔
      z ∈ Guard.observe (some s) (f.provider ps) l bs (.relationQuery label args) := by
  rw [← Native.replies_iff,← f.erase]
  simp

end Family

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
