module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceLookup
public import Mettapedia.OSLF.MeTTaIL.Substitution
import Mathlib.Data.List.Nodup

/-! # Computing the new address of an explicit binding declaration

Pairing the two ordered occurrence traversals distinguishes repeated uses
of the same name. The forward and inverse tables cover all occurrence
addresses on either endpoint. At a moved occurrence de Bruijn arguments
are weakened across the new innermost binders.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec RuleBinding CoreReduction

inductive End where | left | right deriving DecidableEq, Repr

def End.site : End → RulePatternSite | .left => .left | .right => .right
def End.term : End → RewriteRule → Pattern | .left,r => r.left | .right,r => r.right

def table (l : LanguageDef.Source) (r : RewriteRule) (side : End) :=
  (entries side.site (side.term r)).zip (entries side.site (side.term (etaLongRule l r)))

private theorem table_aligned (l : LanguageDef.Source) (r : RewriteRule) (side : End) :
    List.Forall₂ tracks (entries side.site (side.term r)) (entries side.site (side.term (etaLongRule l r))) := by
  cases side <;> exact eta_tracks l (slotDepths l 0 r.left) _ _ 0 [] [] 0 0 (Nat.le_refl 0)

theorem table_source (l : LanguageDef.Source) (r : RewriteRule) (side : End) :
    (table l r side).map Prod.fst = entries side.site (side.term r) :=
  List.map_fst_zip (table_aligned l r side).length_eq.le

theorem table_target (l : LanguageDef.Source) (r : RewriteRule) (side : End) :
    (table l r side).map Prod.snd = entries side.site (side.term (etaLongRule l r)) :=
  List.map_snd_zip (table_aligned l r side).length_eq.ge

def forward? (l : LanguageDef.Source) (r : RewriteRule) (side : End) (path : List Nat) :=
  (table l r side).find? fun pair => pair.1.occurrence.path == path

def backward? (l : LanguageDef.Source) (r : RewriteRule) (side : End) (path : List Nat) :=
  (table l r side).find? fun pair => pair.2.occurrence.path == path

private theorem find_key {α β : Type} [BEq β] [LawfulBEq β] (key : α → β) {xs : List α}
    (unique : (xs.map key).Nodup) {a : α} (member : a ∈ xs) :
    xs.find? (fun v => key v == key a) = some a := by
  cases h : xs.find? (fun v => key v == key a) with
  | none => exact ((List.find?_eq_none.mp h) a member (by simp)).elim
  | some v =>
    have same := List.find?_some h
    obtain rfl := List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some h) member (eq_of_beq same)
    rfl

theorem lookup_pair {l : LanguageDef.Source} {r : RewriteRule} {side : End} {a b : SpineOccurrence}
    (member : (a,b) ∈ table l r side) :
    forward? l r side a.occurrence.path = some (a,b) ∧ backward? l r side b.occurrence.path = some (a,b) := by
  constructor
  · apply find_key (fun p : SpineOccurrence × SpineOccurrence => p.1.occurrence.path) _ member
    change ((table l r side).map ((fun e : SpineOccurrence => e.occurrence.path) ∘ Prod.fst)).Nodup
    rw [←List.map_map,table_source]
    exact spineOccurrences_nodup _ _ [] 0 _
  · apply find_key (fun p : SpineOccurrence × SpineOccurrence => p.2.occurrence.path) _ member
    change ((table l r side).map ((fun e : SpineOccurrence => e.occurrence.path) ∘ Prod.snd)).Nodup
    rw [←List.map_map,table_target]
    exact spineOccurrences_nodup _ _ [] 0 _

theorem pair_reads {l : LanguageDef.Source} {r : RewriteRule} {side : End} {a b : SpineOccurrence}
    (member : (a,b) ∈ table l r side) :
    tracks a b ∧ occurrenceAt? (side.term r) a.occurrence.path = some a.occurrence.name ∧
    occurrenceDepthAt? (side.term r) a.occurrence.path 0 = some a.depth ∧
    occurrenceAt? (side.term (etaLongRule l r)) b.occurrence.path = some a.occurrence.name ∧
    occurrenceDepthAt? (side.term (etaLongRule l r)) b.occurrence.path 0 = some b.depth := by
  have keep := List.forall₂_zip (table_aligned l r side) member
  obtain ⟨old,new_⟩ := List.of_mem_zip member
  have src := address_of_entry old
  have dst := address_of_entry new_
  exact ⟨keep,src.2.1,src.2.2,keep.1 ▸ dst.2.1,dst.2.2⟩

/-- Every recognized source occurrence has exactly one reversible destination,
with the same name and at least as many enclosing binders. -/
theorem forward_total {l : LanguageDef.Source} {r : RewriteRule} {side : End} {path : List Nat} {x : String}
    (located : occurrenceAt? (side.term r) path = some x) :
    ∃ a b, forward? l r side path = some (a,b) ∧ a.occurrence.path = path ∧ a.occurrence.name = x ∧
      backward? l r side b.occurrence.path = some (a,b) ∧
      occurrenceAt? (side.term (etaLongRule l r)) b.occurrence.path = some x ∧ a.depth ≤ b.depth := by
  obtain ⟨a,at_,addr,name,_⟩ := entry_of_address (s := side.site) located
  rw [←table_source l r side] at at_
  obtain ⟨⟨a,b⟩,inside,rfl⟩ := List.mem_map.mp at_
  have both := lookup_pair inside
  have data := pair_reads inside
  exact ⟨a,b,addr ▸ both.1,addr,name,both.2,name ▸ data.2.2.2.1,data.1.2⟩

theorem backward_total {l : LanguageDef.Source} {r : RewriteRule} {side : End} {path : List Nat} {x : String}
    (located : occurrenceAt? (side.term (etaLongRule l r)) path = some x) :
    ∃ a b, backward? l r side path = some (a,b) ∧ b.occurrence.path = path ∧ b.occurrence.name = x ∧
      forward? l r side a.occurrence.path = some (a,b) ∧ occurrenceAt? (side.term r) a.occurrence.path = some x := by
  obtain ⟨b,at_,addr,name,_⟩ := entry_of_address (s := side.site) located
  rw [←table_target l r side] at at_
  obtain ⟨⟨a,b⟩,inside,rfl⟩ := List.mem_map.mp at_
  have both := lookup_pair inside
  have data := pair_reads inside
  exact ⟨a,b,addr ▸ both.2,addr,name,both.1,(data.1.1.trans name) ▸ data.2.1⟩

def moveFrom? (pairs : List (SpineOccurrence × SpineOccurrence)) (row : MetavariableOccurrence) :
    Option MetavariableOccurrence := do
  let (a,b) ← pairs.find? (fun p => p.1.occurrence.path == row.path)
  if row.name == a.occurrence.name then
    some {row with path := b.occurrence.path, arguments := row.arguments.map (Substitution.liftBVars 0 (b.depth - a.depth))}
  else none

def relocateAt? (l : LanguageDef.Source) (r : RewriteRule) (side : End) (row : MetavariableOccurrence) :=
  moveFrom? (table l r side) row

theorem relocateAt?_eq (l : LanguageDef.Source) (r : RewriteRule) (side : End) (row : MetavariableOccurrence) :
    relocateAt? l r side row = (do
      let (a,b) ← forward? l r side row.path
      if row.name == a.occurrence.name then
        some {row with path := b.occurrence.path, arguments := row.arguments.map (Substitution.liftBVars 0 (b.depth - a.depth))}
      else none) := rfl

def moveEndpoint? (left right : List (SpineOccurrence × SpineOccurrence)) (row : MetavariableOccurrence) :=
  match row.site with
  | .left => moveFrom? left row
  | .right => moveFrom? right row
  | .premise .. => none

def relocate? (l : LanguageDef.Source) (r : RewriteRule) (row : MetavariableOccurrence) : Option MetavariableOccurrence :=
  match row.site with
  | .left => relocateAt? l r .left row
  | .right => relocateAt? l r .right row
  | .premise .. => none

/-- One complete endpoint declaration, retaining its original dependency
sorts and the order and multiplicity of the authored occurrence list.
Both address tables are shared across the occurrence lookups. -/
def relocateSpec? (l : LanguageDef.Source) (r : RewriteRule) (d : RuleBindingSpec) : Option RuleBindingSpec :=
  let move := moveEndpoint? (table l r .left) (table l r .right)
  (d.occurrences.mapM move).map (fun os => {d with occurrences := os})

theorem relocateSpec?_eq (l : LanguageDef.Source) (r : RewriteRule) (d : RuleBindingSpec) :
    relocateSpec? l r d = (d.occurrences.mapM (relocate? l r)).map (fun os => {d with occurrences := os}) := rfl

#print axioms forward_total
#print axioms backward_total
end Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
