module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionReplay

/-! # The presentation interpretation

At identity equality every conversion in the receipt must be reflexive.
Reading the filled columns is then exactly the ordinary typed firing,
with its original witness and its ordered formation choices. The rule,
premise, iteration and sequence projections are simultaneous.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedOccurrences (Sites Typing)
open TypedFirings (compile Fires Performs Traverse)
open ScopedPremiseCorrespondence.ToTransform (Test)

variable {n : Nat} {P : TypedFirings.Program n} {policy : Columns} {judge : Typing}

def index (P : TypedFirings.Program n) (i : P.Site) := (P.index i).val

theorem Columns.filled {Γ q ts} (ok : policy.checked judge Γ q ts) :
    List.Forall₂ (judge Γ) q.filled ts := by
  cases policy with
  | instantiated => exact ok
  | all => exact ok.1

private theorem identity_tuple {xs ys} (same : List.Forall₂ (⊥ : Setoid Pattern).r xs ys) :
    xs = ys := by
  induction same with
  | nil => rfl
  | cons eq _ ih => exact congrArg₂ List.cons eq ih

private theorem observed {before after Γ ts j q} {args : ScopedPatterns.Columns}
    (read : Query.accepts policy judge ⊥ Γ ts before after j args.offer
      (args.read (P.query j)) (fun bs => ScopedPatterns.tuple bs args.fields) q) :
    after ∈ TypedFirings.readRelation P j args before ∧
    ∃ values, args.offer after = some values ∧ List.Forall₂ (judge Γ) values ts := by
  obtain ⟨_,_,seen,same,matched,merged,assigned,typed⟩ := read
  rw [identity_tuple same] at seen
  exact ⟨List.mem_flatMap.mpr ⟨_,seen,List.mem_filterMap.mpr ⟨_,matched,merged⟩⟩,
    _,assigned,Columns.filled typed⟩

private theorem direct {Γ a b} (p : Passage) (ok : p.accepts judge ⊥ Γ a b) :
    p.input = p.redex ∧ p.contractum = p.output ∧ p.output = p.shown :=
  ⟨ok.2.1,ok.2.2.1,ok.2.2.2.2.1⟩

mutual
theorem eraseStep {Γ a b s t} (w : Tree P.Site)
    (ok : Step (machine P) policy judge ⊥ Γ a b s t w) :
    Fires P judge Γ a b s (Tree.witness (index P) w) t w.visits := by
  cases w with
  | rule i initial gs =>
    obtain ⟨rfl,rfl,source,hit,entered,checked,emitted,target⟩ := ok
    exact .rule i source hit entered (eraseSequence gs checked) emitted target
  | _ => contradiction
termination_by structural w

theorem eraseAction {Γ Ω before code d} (w : Tree P.Site)
    (ok : Action (machine P) policy judge ⊥ Γ Ω before (test P.query code) d w) :
    Performs P judge Γ Ω before code d (Tree.witness (index P) w) (Tree.returned before w) w.visits := by
  cases code with
  | fresh x term =>
    cases d <;> cases w <;> try contradiction
    exact .fresh ok
  | relation j args =>
    cases d <;> cases w <;> try contradiction
    have read := observed (P := P) (args := args) ok
    exact .relation read.1 read.2
  | solve names action =>
    cases action <;> cases d <;> cases w <;> try contradiction
    rename_i input output Δ a b p w matched final
    obtain ⟨fits,sent,change,child,read,done⟩ := ok
    obtain ⟨left,right,shown⟩ := direct p change
    rw [← shown] at read
    rw [left] at sent
    rw [right] at child
    exact .call fits sent (eraseStep w child) read done
  | each depth c x port =>
    cases d <;> cases w <;> try contradiction
    obtain ⟨_,_,lookup,common,children⟩ := ok
    exact .each lookup common (eraseMembers _ children)
  | step => cases d <;> cases w <;> contradiction
termination_by structural w

theorem eraseMembers {Γ Ω Λ before x a code d elements} (ws : List (Tree P.Site))
    (ok : Members (machine P) policy judge ⊥ Γ Ω Λ before x a (test P.query code) d elements ws) :
    Traverse P judge Γ Ω Λ before x a code d elements (Tree.witnesses (index P) ws) (Tree.sites ws) := by
  cases ws with
  | nil => cases List.isEmpty_iff.mp ok; exact .nil
  | cons w tail =>
    cases elements with
    | nil => contradiction
    | cons u us =>
      obtain ⟨typed,head,rest⟩ := ok
      exact .cons typed (eraseAction w head) (eraseMembers tail rest)
termination_by structural ws

theorem eraseSequence {Γ locals before ds} {codes : List Test} (ws : List (Tree P.Site))
    (ok : Sequence (machine P) policy judge ⊥ Γ locals before (codes.map (test P.query)) ds ws) :
    TypedFirings.Sequence P judge Γ locals before codes ds
      (Tree.witnesses (index P) ws) (Tree.finish before ws) (Tree.sites ws) := by
  cases ws with
  | nil =>
    cases codes <;> cases ds <;> simp [Sequence] at ok
    exact .nil ok
  | cons w tail =>
    cases codes <;> cases ds <;> try contradiction
    obtain ⟨head,typed,rest⟩ := ok
    exact .cons (eraseAction w head) typed (eraseSequence tail rest)
termination_by structural ws
end

private theorem query_read {Γ ts j before after} {args : ScopedPatterns.Columns}
    (seen : after ∈ TypedFirings.readRelation P j args before)
    (typed : ∃ values, args.offer after = some values ∧ List.Forall₂ (judge Γ) values ts) :
    ∃ q, Query.accepts .instantiated judge ⊥ Γ ts before after j args.offer
      (args.read (P.query j)) (fun bs => ScopedPatterns.tuple bs args.fields) q := by
  obtain ⟨tuple,got,more⟩ := List.mem_flatMap.mp seen
  obtain ⟨extra,matched,merged⟩ := List.mem_filterMap.mp more
  obtain ⟨values,assigned,types⟩ := typed
  cases h : args.offer before with
  | none => simp [ScopedPatterns.Columns.read,h] at got
  | some asked =>
    refine ⟨⟨⟨j,asked,tuple⟩,tuple,extra,values⟩,rfl,h,got,?_,matched,merged,assigned,types⟩
    change List.Forall₂ Eq tuple tuple
    clear got matched more
    induction tuple with
    | nil => exact .nil
    | cons x xs ih => exact .cons rfl ih

private theorem ends {Γ a b s t w ids} (ok : Fires P judge Γ a b s w t ids) :
    judge Γ s a ∧ judge Γ t b := by
  cases ok with
  | rule _ left _ _ _ _ right => exact ⟨left,right⟩

mutual
theorem expandStep {Γ a b s t w ids} (ok : Fires P judge Γ a b s w t ids) :
    ∃ x, Step (machine P) .instantiated judge ⊥ Γ a b s t x ∧
      Tree.witness (index P) x = w ∧ x.visits = ids :=
  match ok with
  | .rule (initial := i) k left hit start gs out right => by
    obtain ⟨xs,ready,rfl,rfl,rfl⟩ := expandSequence gs
    exact ⟨.rule k i xs,⟨rfl,rfl,left,hit,start,ready,out,right⟩,rfl,rfl⟩
termination_by structural ok

theorem expandAction {Γ Ω before cmd d w last ids}
    (ok : Performs P judge Γ Ω before cmd d w last ids) :
    ∃ x, Action (machine P) .instantiated judge ⊥ Γ Ω before (test P.query cmd) d x ∧
      Tree.witness (index P) x = w ∧ Tree.returned before x = last ∧ x.visits = ids :=
  match ok with
  | .fresh checked => ⟨.fresh _,checked,rfl,rfl,rfl⟩
  | .relation read typed => by
    obtain ⟨q,valid⟩ := query_read read typed
    exact ⟨.query q _,valid,rfl,rfl,rfl⟩
  | .call (request := s) (reply := t) fits sent child read merged => by
    obtain ⟨left,right⟩ := ends child
    obtain ⟨x,typed,rfl,rfl⟩ := expandStep child
    exact ⟨.call ⟨s,s,t,t,t⟩ x _ _,
      ⟨fits,sent,⟨left,rfl,rfl,right,rfl,right⟩,typed,read,merged⟩,rfl,rfl,rfl⟩
  | .each lookup shared members => by
    obtain ⟨xs,typed,rfl,rfl⟩ := expandMembers members
    exact ⟨.each xs,⟨_,_,lookup,shared,typed⟩,rfl,rfl,rfl⟩
termination_by structural ok

theorem expandMembers {Γ Ω Λ before x a cmd d elements ws ids}
    (ok : Traverse P judge Γ Ω Λ before x a cmd d elements ws ids) :
    ∃ xs, Members (machine P) .instantiated judge ⊥ Γ Ω Λ before x a (test P.query cmd) d elements xs ∧
      Tree.witnesses (index P) xs = ws ∧ Tree.sites xs = ids :=
  match ok with
  | .nil => ⟨[],rfl,rfl,rfl⟩
  | .cons typed head tail => by
    obtain ⟨h,first,rfl,_,rfl⟩ := expandAction head
    obtain ⟨hs,rest,rfl,rfl⟩ := expandMembers tail
    exact ⟨h::hs,⟨typed,first,rest⟩,rfl,rfl⟩
termination_by structural ok

theorem expandSequence {Γ locals before cmds ds ws last ids}
    (ok : TypedFirings.Sequence P judge Γ locals before cmds ds ws last ids) :
    ∃ xs, Sequence (machine P) .instantiated judge ⊥ Γ locals before (cmds.map (test P.query)) ds xs ∧
      Tree.witnesses (index P) xs = ws ∧ Tree.finish before xs = last ∧ Tree.sites xs = ids :=
  match ok with
  | .nil complete => ⟨[],⟨rfl,rfl,complete⟩,rfl,rfl,rfl⟩
  | .cons head typed tail => by
    have more := expandSequence tail
    obtain ⟨h,first,rfl,rfl,rfl⟩ := expandAction head
    obtain ⟨hs,rest,rfl,rfl,rfl⟩ := more
    exact ⟨h::hs,⟨first,typed,rest⟩,rfl,rfl,rfl⟩
termination_by structural ok
end

variable {l : LanguageDef.Source} (env : RelationEnv) (S : Sites l) (judge : Typing)

theorem identity_step (Γ a b s w t ids) :
    (∃ x, Step (source env S) .instantiated judge ⊥ Γ a b s t x ∧
      Tree.witness (index (compile env S)) x = w ∧ x.visits = ids) ↔
      ∃ tr : TypedOccurrences.WithTyping.Trace env l S judge Γ a b s w t,
        TypedFirings.visits tr = ids := by
  rw [← operations_exact,← TypedFirings.exact_trace]
  exact ⟨by rintro ⟨x,ok,rfl,rfl⟩; exact eraseStep (P := compile env S) x ok,expandStep⟩

theorem identity_sequence (Γ locals before site ps ds ws last ids) :
    (∃ xs, Sequence (source env S) .instantiated judge ⊥ Γ locals before (premises env l site ps) ds xs ∧
      Tree.witnesses (index (compile env S)) xs = ws ∧
      Tree.finish before xs = last ∧ Tree.sites xs = ids) ↔
    ∃ tr : TypedOccurrences.WithTyping.Ports env l S judge Γ site locals before ps ds ws last,
      TypedFirings.portVisits tr = ids := by
  rw [← operations_exact,← tests_exact env S]
  constructor
  · rintro ⟨xs,checked,rfl,rfl,rfl⟩
    exact TypedFirings.recoverPorts (eraseSequence xs checked) site ps rfl
  · rintro ⟨tr,rfl⟩
    exact expandSequence (TypedFirings.issuePorts tr)

#print axioms eraseStep
#print axioms expandStep
#print axioms identity_step
#print axioms identity_sequence

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
