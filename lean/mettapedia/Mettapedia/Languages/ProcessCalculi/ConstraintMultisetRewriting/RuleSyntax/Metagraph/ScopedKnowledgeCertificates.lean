module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgePairCheck

/-! # Check label-only exchange certificates with a live equation solver
The prefix oracle follows actual original applications; no synthetic
assignment is accepted from the schedule. It refuses to certify through
an incomplete prefix. Equality of endpoint roots alone is insufficient. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
open Mettapedia.OSLF.Binding
open ContextualFamily
open ScopedOpening (Ext)
open ScopedEncoding (Scope)
open History (facts)
open Cut (Budget Equivalent)
variable {S : Signature} {V O I : Type} {d : V → MetaArity S} {outer : O → Scope (Ext S d)}
local notation "R" => ScopedOccurrences.Roots (S:=Ext S d) outer
local notation "W" => Witness d O
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O] [∀ s, DecidableEq (S.Op s)]
variable (ops : I → Event d O) (cost : I → Budget) (start : Cursor d outer I)

def atPrefix (ids : List I) := ids.foldlM (fun s i => (step ops cost s i).toOption) start
def oracle : PrefixExchange.Oracle I := fun pre i j =>
  (atPrefix ops cost start pre).any (fun s => pairCheck ops cost s i j)

theorem snoc (p : List I) (i : I) : atPrefix ops cost start (p++[i]) =
    (atPrefix ops cost start p).bind (fun s => (step ops cost s i).toOption) := by
  simp [atPrefix,List.foldlM_append]

private theorem prefix_exists {p a b : List I} (edge : PrefixExchange.Edge (oracle ops cost start) p a b) :
    ∃ s, atPrefix ops cost start p = some s := by
  induction edge with
  | here pre i j rest success =>
    cases h : atPrefix ops cost start pre with
    | none => simp [oracle,h] at success
    | some s => exact ⟨_,rfl⟩
  | next pre i shorter ih =>
    obtain ⟨s,h⟩ := ih
    rw [snoc] at h
    obtain ⟨mid,passed,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨mid,passed⟩

private theorem lift_edge {p a b : List I} (edge : PrefixExchange.Edge (oracle ops cost start) p a b) :
    ∀ {s w out final}, atPrefix ops cost start p = some s → List.map Prod.fst w=a →
    Execution ops s.roots (facts s.batches) w out final →
    ∃ newWord, newWord.map Prod.fst=b ∧ Swap ops s.roots (facts s.batches) w newWord := by
  induction edge with
  | here pre i j rest good =>
    intro s w out final at_ ids ran
    obtain ⟨⟨id,x⟩,tail,rfl,rfl,tailIds⟩ := List.map_eq_cons_iff.mp ids
    obtain ⟨⟨id',y⟩,zs,rfl,rfl,restIds⟩ := List.map_eq_cons_iff.mp tailIds
    cases ran with | cons a later =>
      cases later with | cons afterB _ =>
        have ok := pair_sound ops cost s id id' a afterB (by simpa [oracle,at_] using good) zs
        exact ⟨_,by simp [restIds],ok⟩
  | @next xs ys pre i shorter ih =>
    intro s w out final at_ ids ran
    obtain ⟨⟨id,x⟩,tail,rfl,rfl,tailIds⟩ := List.map_eq_cons_iff.mp ids
    obtain ⟨mid,prefixOK⟩ := prefix_exists ops cost start shorter
    have issue := prefixOK
    rw [snoc,at_,Option.bind_some] at issue
    cases ran with | cons first later =>
      rcases issued_or_unknown ops cost s id first with ⟨next,h,roots,known,_⟩|na
      · rw [h] at issue
        obtain rfl := Option.some.inj issue
        rw [← roots,← known] at later
        obtain ⟨newTail,labels,leg⟩ := ih prefixOK tailIds later
        rw [roots,known] at leg
        exact ⟨_,by simp [labels],Swap.later first leg⟩
      · rw [na] at issue; cases issue

/-- An accepted plan transports every successful original semantic run;
the actual budgeted target either completes it or reports a real undecided
cut (see `play_admitted`). It is not marked unsuccessful merely because
an optimizer cannot obtain the prefix or check the pair. -/
theorem certified {word target : List I} {w : List (I × W)} {out : R} {K : Facts d}
    (source : Execution ops start.roots (facts start.batches) w out K) (ids : w.map Prod.fst=word)
    (swaps : List Nat) (accepted : PrefixExchange.certificate (oracle ops cost start) word swaps=some target) :
    ∃ w' final, w'.map Prod.fst=target ∧ Execution ops start.roots (facts start.batches) w' out final ∧
      Equivalent K final ∧ w.Perm w' := by
  have reached := (PrefixExchange.certificate_exact ..).mp ⟨swaps,accepted⟩
  clear accepted
  induction reached with
  | refl => exact ⟨w,K,ids,source,⟨fun _ _ h => h,fun _ _ h => h⟩,List.Perm.refl _⟩
  | tail _ leg ih =>
    obtain ⟨previous,mid,labels,ran,models,order⟩ := ih
    obtain ⟨w',ls,swap⟩ := lift_edge ops cost start leg (s:=start) rfl labels ran
    obtain ⟨final,next,models',swapped⟩ := exchange ops swap ran
    exact ⟨w',final,ls,next,⟨fun t h ok => models'.1 t h (models.1 t h ok),fun t h ok => models.2 t h (models'.2 t h ok)⟩,
      order.trans swapped⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
