module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationRead
public import Mettapedia.GSLT.Compilation.IndexedQueryWitnesses
public import Mettapedia.Data.List.OptionMapMReflection

/-! # Stored conditional equations and ordered fact occurrences

An unconditional equation retains its original spelling. A conditional
equation stores the ordered relation calls along with the same two patterns.
The fact table gives each ordinal a physical occurrence. Equal rows can
have different occurrences, and an occurrence can appear repeatedly in the
read list of one firing.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.QueryOccurrences (Fact Call)
open Mettapedia.Algorithms.Compression.FramedTree (Tree encode encode_injective)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication (Store)
open EvaluationMetagraphValues (tree term? term_tree)
open EvaluationStoredEquation (stored)

def encodedCall (q : Call) := Pattern.apply q.1 q.2
def readCall : Pattern → Option Call
  | .apply op args => some (op,args)
  | _ => none

structure Schema where
  lhs : Pattern
  rhs : Pattern
  calls : List Call
  deriving DecidableEq, Repr

def Schema.syntax (s : Schema) : Pattern :=
  if s.calls.isEmpty then .apply "=" [s.lhs,s.rhs] else
    .apply "when" [.apply "premises" (s.calls.map encodedCall),.apply "=" [s.lhs,s.rhs]]

def Schema.read? (t : Tree) : Option Schema := do
  match ←term? t with
  | .apply "=" [a,b] => return ⟨a,b,[]⟩
  | .apply "when" [.apply "premises" ps,.apply "=" [a,b]] => return ⟨a,b,←ps.mapM readCall⟩
  | _ => none

@[simp] theorem Schema.roundtrip (s : Schema) : Schema.read? (tree s.syntax) = some s := by
  obtain ⟨a,b,qs⟩ := s
  have matching : ∀ w : List Call, (w.map encodedCall).mapM readCall = some w := by
    intro w; induction w with
    | nil => rfl
    | cons h t ih => simp [encodedCall,readCall,ih,List.mapM_cons]
  unfold Schema.read?
  rw [term_tree]
  cases qs with
  | nil => rfl
  | cons h t =>
    change ((List.mapM readCall ((h::t).map encodedCall)).bind (fun vals => some (Schema.mk a b vals))) = _
    rw [matching]
    rfl

@[simp] theorem unconditional (a b : Pattern) : tree (Schema.mk a b []).syntax = stored a b := rfl

def factTree (f : Fact) := tree (.apply "fact" [.apply f.relation f.values])

structure FactTable (O : Type) where
  entries : List (O × Fact)
  unique : (entries.map Prod.fst).Nodup

def FactTable.facts {O : Type} (fs : FactTable O) := fs.entries.map Prod.snd

def FactTable.atIndices {O : Type} (fs : FactTable O) (ids : List Nat) : Option (List (O × Fact)) :=
  ids.mapM (fun i => fs.entries[i]?)

theorem atIndices_iff {O : Type} (fs : FactTable O) (ids : List Nat) (xs : List (O × Fact)) :
    fs.atIndices ids = some xs ↔ List.Forall₂ (fun i x => fs.entries[i]? = some x) ids xs :=
  Mettapedia.Data.List.option_mapM_iff_forall₂ _ ids xs

def liveRead {O : Type} [DecidableEq O] (st : Store O) (reading : O × Tree) : Bool :=
  reading.1 ∈ st.live && encode (st.label reading.1) == encode reading.2

@[simp] theorem liveRead_iff {O : Type} [DecidableEq O] (st : Store O) (r : O × Tree) :
    liveRead st r = true ↔ r.1 ∈ st.live ∧ st.label r.1 = r.2 := by simp [liveRead,encode_injective.eq_iff]

def factRead {O : Type} (x : O × Fact) := (x.1,factTree x.2)
def FactTable.Held {O : Type} [DecidableEq O] (fs : FactTable O) (st : Store O) :=
  ∀ x ∈ fs.entries, liveRead st (factRead x) = true

/-- Validity retains the original table ordinal on a partial live table;
no compaction or deduplication can change the order of survivors. -/
def FactTable.accepts {O : Type} [DecidableEq O] (fs : FactTable O) (st : Store O) (ids : List Nat) : Bool :=
  (fs.atIndices ids).any fun xs => xs.all (fun r => liveRead st (factRead r))

theorem accepts_iff {O : Type} [DecidableEq O] (fs : FactTable O) (st : Store O) (ids : List Nat) :
    fs.accepts st ids = true ↔ ∃ records, List.Forall₂ (fun i r => fs.entries[i]? = some r) ids records ∧
      ∀ x ∈ records, x.1 ∈ st.live ∧ st.label x.1 = factTree x.2 := by
  simp [FactTable.accepts,Option.any_eq_true,List.all_eq_true,←atIndices_iff,factRead]

#print axioms accepts_iff
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
