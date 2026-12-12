module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointWords
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportWitnesses

/-! # Check a proposed schedule against the original completed receipts
Check the live prefix oracle on the supplied exchanges. Align the new
export scopes in the resulting event order. Scope provenance is checked
in *both* orders against the original request indexed by issued ticket.
No lookup or comparison of arbitrary assignment functions is needed. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
open Mettapedia.OSLF.Binding
open ContextualFamily
open ScopedOpening (Ext)
open ScopedOpening.Activation (decl key)
open ScopedOpening.Export (tag)
open ScopedEncoding (Scope)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "State" => Firings.Cursor (decl locals captures) outer (I × Nat)
local notation "W" => Firings.Witness D O
variable (P : Program locals captures O I)

structure Licence (i : I) where
  fixed : Finset Nat
  law : ∀ π, NameAlignment.Fixes π fixed → Respects P π i

abbrev Registry := (i : I) → Option (Licence P i)

def policies (pol : Registry P) : List (I × Nat) → Option (Finset Nat)
  | [] => some ∅
  | z::zs => do return (← pol z.1).fixed ∪ (← policies pol zs)

theorem covered (pol : Registry P) (w : List (I × Nat)) {F} (ok : policies P pol w=some F)
    (π : Equiv.Perm Nat) (fix_ : NameAlignment.Fixes π F) : ∀ z ∈ w, Respects P π z.1 := by
  induction w generalizing F with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨entry,_,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,got,eq⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl : entry.fixed ∪ tail=F := Option.some.inj eq
    intro x h; rcases List.mem_cons.mp h with rfl|mem
    · exact entry.law π (fun n old => fix_ n (Finset.mem_union_left _ old))
    · exact ih got (fun n old => fix_ n (Finset.mem_union_right _ old)) x mem

variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq I] [DecidableEq O] [∀ s, DecidableEq (S.Op s)]
variable (cost : I × Nat → Cut.Budget)

def traceNames (xs : ScopedTransfers.Live.Trace (Ext S D) O) := namesIn (fun pair =>
  ((pair.2 : ScopedTransfers.Live.Reply (Ext S D)).map (fun v => owners (support v.2))).getD ∅) xs

def keptNames (pair : (I × Nat) × Firings.Witness D O) : Finset Nat :=
  let e := pair.2.entry
  insert pair.1.2 (owners (support (e.answer (key pair.1.2 (P.data_.localOf pair.1.1)))) ∪ reqNames pair.2.request ∪
    traceNames e.demandReads ∪ traceNames e.writerReads ∪ traceNames pair.2.reads)

def reserve (s : State) (sites : List O) (caller : Finset Nat) :=
  ((caller ∪ ScopedOpening.Export.Single.inventory s.roots sites) ∪ factNames (History.facts s.batches)) ∪
    namesIn (keptNames P) s.history

/-- `trace` is the chronological original event word, excluding history
already present on entry. `sites` must enumerate all live entry roots;
the caller may reserve names it still observes outside this store. -/
def check (pol : Registry P) (s : State) (sites : List O) (caller : Finset Nat)
    (trace : List ((I × Nat) × W)) (target : List (I × Nat)) (swaps : List Nat) := do
  let a := trace.map Prod.fst
  let F := reserve P s sites caller
  if !ScopedOpening.Export.Single.permitted P.data_ F a then none else
    let table := birthTable trace
    if !available table F a then none else
      let ordered ← PrefixExchange.certificate (Firings.oracle (op P) cost s) a swaps
      if !available table F ordered || ordered.map Prod.fst != target.map Prod.fst then none else
        let rigid ← policies P pol ordered
        NameAlignment.align (F ∪ rigid) (ordered.map Prod.snd) (target.map Prod.snd)

omit [DecidableEq I] in
private theorem paired (π : Equiv.Perm Nat) (u v : List (I × Nat)) (labels : u.map Prod.fst=v.map Prod.fst)
    (scopes : (u.map Prod.snd).map π=v.map Prod.snd) : u.map (tag π)=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x xs ih =>
    cases v with
    | nil => cases labels
    | cons y ys =>
      obtain ⟨label,tail⟩ := List.cons.inj labels
      obtain ⟨scope,more⟩ := List.cons.inj scopes
      exact congrArg₂ List.cons (Prod.ext label scope) (ih ys tail more)

theorem evidence (pol : Registry P) (s : State) (sites : List O) (caller : Finset Nat)
    (trace : List ((I × Nat) × W)) {target swaps moves}
    (ok : check P cost pol s sites caller trace target swaps=some moves) :
    let F := reserve P s sites caller
    let π := NameAlignment.perm moves
    NameAlignment.Fixes π F ∧ Born F trace ∧
    ∃ ordered, PrefixExchange.certificate (Firings.oracle (op P) cost s) (trace.map Prod.fst) swaps=some ordered ∧
      ordered.map (tag π)=target ∧ ∀ w' : List ((I × Nat) × W), trace.Perm w' → w'.map Prod.fst=ordered →
        Born F w' ∧ (∀ e ∈ w', Sum.inl (P.data_.localOf e.1.1) ∉ supportArgs (P.data_.recipe e.1.1).us) ∧
        ∀ e ∈ w', Respects P π e.1.1 := by
  let F := reserve P s sites caller
  unfold check at ok; dsimp only at ok
  split at ok
  · cases ok
  · rename_i permitted
    have ⟨unique,legal⟩ := (ScopedOpening.Export.Single.permitted_exact P.data_ F (trace.map Prod.fst)).mp (by simpa [F] using permitted)
    have unique' : (trace.map (fun x => x.1.2)).Nodup := by simpa only [List.map_map,Function.comp_def] using unique
    split at ok
    · cases ok
    · rename_i valid
      obtain ⟨ordered,swapped,more⟩ := Option.bind_eq_some_iff.mp ok
      split at more
      · cases more
      · rename_i both
        obtain ⟨rigid,registered,aligned⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨scopes,fixes⟩ := NameAlignment.sound _ _ _ aligned
        have h : available (birthTable trace) F ordered=true ∧ ordered.map Prod.fst=target.map Prod.fst := by simpa [F] using both
        refine ⟨fun n mem => fixes n (Finset.mem_union_left _ mem), (available_exact _ _ _ (lookup trace unique')).mp (by simpa using valid),
          ordered,swapped,paired _ _ _ h.2 scopes,?_⟩
        intro w' perm ids
        refine ⟨(available_exact _ _ _ (fun x member => lookup trace unique' x (perm.mem_iff.mpr member))).mp (ids ▸ h.1),
          fun e member => (legal e.1 (List.mem_map_of_mem (perm.mem_iff.mpr member))).2,?_⟩
        intro e member
        exact covered P pol _ registered _ (fun n mem => fixes n (Finset.mem_union_right _ mem)) e.1
          (ids ▸ List.mem_map_of_mem member)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
