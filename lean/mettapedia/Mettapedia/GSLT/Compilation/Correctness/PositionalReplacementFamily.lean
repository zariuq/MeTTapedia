module

public import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementBlocks
public import Mettapedia.GSLT.LanguageDef.ModuleSource.OwnedDeclarations

/-!
# Constructor replacements in a family of scoped declarations

The declaration owner and the names visible at the original occurrence
stay fixed. Applying a replacement changes the current contents of the
family, including uses in premises. Every occurrence has to have its
source arity before any substitution. A successful sequence projects
to a typed block of operation interpretations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed

open LanguageDef.ModuleSource LanguageDef.WellSorted
open LanguageDef.ModuleSource.ReplacementTransport (TermLabelsCoherent)
open LanguageDef.ModuleSource.Owned (Action Family)
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule)

structure Frame (A : Type) [Action A] where
  family : Family A
  spellings : List (Origin × List String) := []

namespace Frame

variable {A : Type} [Action A]

def scope (f : Frame A) : Scope := ⟨f.family.objects,f.spellings⟩

def replace (f : Frame A) (w : Written) : Option (Frame A) := do
  let (site,row) ← prepare f.scope w
  let next ← (f.family.substitute row).toOption
  return ⟨next,(f.scope.advance site w next.objects).spellings⟩

def traverse (f : Frame A) (rows : List Written) : Option (Frame A) :=
  rows.foldlM replace f

def origins (f : Frame A) :=
  f.family.items.map fun i => (i.origin,i.body.owner,i.body.original)

/-- The shape of the object substitution is recovered from the action
on the entire family, including the arity check in attached declarations. -/
theorem substituted {before after : Family A} {r : Replacement}
    (ok : before.substitute r = .ok after) :
    elaborateReplacement before.objects r = .ok after.objects ∧
    ∃ (old : GrammarRule) (plan : Image old r.rule),
      (∀ k, (r.old,k) ∈ before.contents.flatMap Action.occurrences → k = old.params.length) ∧
      after = before.move after.objects (.replaceTerm plan) := by
  unfold Owned.Family.substitute at ok
  cases original : before.objects.entries.find? (·.label == (.term,r.old)) with
  | none => rw [original] at ok; contradiction
  | some entry =>
    rw [original] at ok
    cases body : entry.body <;> simp only [body,bind,Except.bind] at ok <;> try contradiction
    rename_i old
    cases selected : SignatureInterpretation.buildReplacementPlan old r.rule with
    | none => rw [selected] at ok; contradiction
    | some plan =>
      rw [selected] at ok
      cases h : ConstructorOccurrences.mismatch r.old old.params.length
          (before.contents.flatMap Action.occurrences) with
      | some actual => rw [h] at ok; contradiction
      | none =>
        rw [h] at ok
        cases em : elaborateReplacement before.objects r with
        | error msg => rw [em] at ok; contradiction
        | ok value =>
          rw [em] at ok
          cases ok
          exact ⟨rfl,old,plan,(ConstructorOccurrences.mismatch_iff ..).mp h,rfl⟩

variable {first last : Frame A} {ws : List Written}

theorem one {w : Written} (ok : first.replace w = some last) :
    ∃ site row, prepare first.scope w = some (site,row) ∧
      accept first.scope.grammar row = some (last.scope.grammar,row) ∧
      first.scope.advance site w last.scope.grammar = last.scope ∧
      first.origins = last.origins ∧
      ∃ (old : GrammarRule) (plan : Image old row.rule),
        (∀ k, (row.old,k) ∈ first.family.contents.flatMap Action.occurrences →
          k = old.params.length) ∧
        last.family.contents = first.family.contents.map (Action.onChange (.replaceTerm plan)) := by
  unfold replace at ok
  obtain ⟨⟨site,row⟩,found,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨next,selected,pair⟩ := Option.bind_eq_some_iff.mp rest
  cases pair
  have success : first.family.substitute row = .ok next := by
    cases h : first.family.substitute row <;> simp [h,Except.toOption] at selected ⊢
    exact selected
  obtain ⟨accepted,old,plan,uses,move⟩ := substituted success
  refine ⟨site,row,found,?_,rfl,?_,old,plan,uses,?_⟩
  · rw [accept,scope,accepted]
    rfl
  · unfold origins
    simp only
    exact (first.family.addresses next.objects (.replaceTerm plan)).symm.trans
      (congrArg (fun t => t.items.map fun i => (i.origin,i.body.owner,i.body.original)) move.symm)
  · exact (congrArg Family.contents move).trans (first.family.effects _ _)

theorem projection (ok : first.traverse ws = some last) :
    (∃ rows, lower first.scope ws = some (last.scope,rows)) ∧ first.origins = last.origins ∧
      ∃ change, last.family.contents = first.family.contents.map (Action.onChange change) := by
  induction ws generalizing first with
  | nil =>
    cases ok
    refine ⟨⟨[],rfl⟩,rfl,Change.identity,?_⟩
    rw [show (Action.onChange Change.identity : A → A) = id from funext Action.unchanged,
      List.map_id]
  | cons w tail ih =>
    rw [traverse,List.foldlM_cons] at ok
    obtain ⟨next,applied,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨site,row,found,checked,advanced,kept,old,plan,_,moved⟩ := one applied
    obtain ⟨⟨rows,done⟩,owners,f,image⟩ := ih rest
    refine ⟨⟨row :: rows,?_⟩,kept.trans owners,(Change.replaceTerm plan).thenDo f,?_⟩
    · unfold lower at *
      simp [walk,found,checked,advanced,done]
    · rw [image,moved,List.map_map]
      exact List.map_congr_left fun _ _ => (Action.successive ..).symm

theorem typed (ok : first.traverse ws = some last)
    (coherent : TermLabelsCoherent first.family.objects)
    (valid : LanguageDef.ModuleAlgebra.Valid first.family.objects.entries.toFinset)
    (name : String) :
    ∃ ops, emit first.scope ws = some (last.scope,ops) ∧ ops.length = ws.length ∧
      ∀ {F Γ x T}, HasType (flattenRaw name first.family.objects) F Γ x T →
        HasType (flattenRaw name last.family.objects) F Γ (transfer ops x) T :=
  (emit_iff first.scope ws last.scope coherent valid name).mp (projection ok).1

/-- Joining two paths to an introduction also joins their *local*
field names. A diamond that disagrees only about this data would
otherwise change the meaning of the next row with the order of paths. -/
abbrev Fields := LanguageDef.ModuleAlgebra.Entry Origin Label (List String)

def fields (f : Frame A) : List Fields :=
  f.family.objects.entries.filterMap fun e =>
    match e.body with
    | .term g => some ⟨e.origin,e.label,f.scope.visible e.origin g⟩
    | _ => none

def join [DecidableEq A] (l r : Frame A) : Option (Frame A) := do
  let family ← (l.family.join r.family).toOption
  let keys ← LanguageDef.ModuleAlgebra.orderedJoin? l.fields r.fields
  return ⟨family,keys.map (fun k => (k.origin,k.body))⟩

theorem join_agreement [DecidableEq A] {l r out : Frame A}
    (shared : l.join r = some out) {x y : Fields}
    (left : x ∈ l.fields) (right : y ∈ r.fields)
    (same : x.origin = y.origin) : x.label = y.label ∧ x.body = y.body := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp shared
  obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp rest
  have valid := (LanguageDef.ModuleAlgebra.orderedJoin_isSome_iff ..).mp
    (Option.isSome_iff_exists.mpr ⟨_,ok⟩)
  have eq := valid x (Finset.mem_union.mpr (.inl (List.mem_toFinset.mpr left)))
    y (Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr right))) (.inl same)
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem join_origins [DecidableEq A] {l r out : Frame A}
    (shared : l.join r = some out) (i : Owned.Item A) :
    i ∈ out.family.items ↔ i ∈ l.family.items ∨ i ∈ r.family.items := by
  obtain ⟨family,seen,rest⟩ := Option.bind_eq_some_iff.mp shared
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have joined : l.family.join r.family = .ok family := by
    cases h : l.family.join r.family <;> simp [h,Except.toOption] at seen ⊢
    exact seen
  exact Owned.Family.joined joined i

end Frame

#print axioms Frame.projection
#print axioms Frame.typed

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed
