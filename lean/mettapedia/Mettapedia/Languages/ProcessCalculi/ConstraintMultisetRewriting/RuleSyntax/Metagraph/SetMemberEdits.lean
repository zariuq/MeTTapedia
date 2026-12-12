module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionPublication

/-! # Replacing a set member on a noncanonical presentation
If a set is physically written with two representatives of the same
member, changing only one leaves the old member present. Replace its
entire equivalence class at the containing set, in one publication. This
is a reference algorithm; no normalization of an enclosing host is needed. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SetMemberEdits
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon canon_collection_of_presents)

abbrev has (xs : List Pattern) (p : Pattern) := canon p ∈ xs.map canon

def edit (xs : List Pattern) (old new_ : Pattern) : Option (List Pattern) :=
  if canon old ∈ xs.map canon then some (new_ :: xs.filter (fun x => decide (canon x ≠ canon old))) else none

theorem present_iff (xs : List Pattern) (old new_ : Pattern) :
    (edit xs old new_).isSome ↔ has xs old := by unfold edit has; split <;> simp_all

private theorem filtered (xs : List Pattern) (o q : Pattern) :
    canon q ∈ (xs.filter fun x => decide (canon x ≠ canon o)).map canon ↔
      has xs q ∧ canon q ≠ canon o := by
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq,has]
  constructor
  · rintro ⟨x,⟨hx,ne⟩,eq⟩
    exact ⟨⟨x,hx,eq⟩,eq ▸ ne⟩
  · rintro ⟨⟨x,hx,eq⟩,ne⟩
    exact ⟨x,⟨hx,eq ▸ ne⟩,eq⟩

theorem membership {xs ys : List Pattern} {old new_ : Pattern} (ok : edit xs old new_ = some ys) (q : Pattern) :
    has ys q ↔ canon q = canon new_ ∨ (has xs q ∧ canon q ≠ canon old) := by
  unfold edit at ok; split at ok
  · obtain rfl := Option.some.inj ok
    change canon q ∈ _ :: _ ↔ _
    rw [List.mem_cons,filtered]
  · contradiction

/-- Consume one logical set member, removing every representative
of its class and leaving unrelated physical occurrences alone. -/
def eraseClass (xs : List Pattern) (old : Pattern) : Option (List Pattern) :=
  if has xs old then some (xs.filter fun x => decide (canon x ≠ canon old)) else none

theorem eraseClass_present (xs : List Pattern) (old : Pattern) :
    (eraseClass xs old).isSome ↔ has xs old := by
  unfold eraseClass
  split <;> simp_all

theorem eraseClass_membership {xs ys : List Pattern} {old : Pattern} (ok : eraseClass xs old = some ys)
    (q : Pattern) : has ys q ↔ has xs q ∧ canon q ≠ canon old := by
  unfold eraseClass at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    exact filtered xs old q
  · contradiction

/-- Adding an already present class need not rewrite any representative. -/
def adjoin (xs : List Pattern) (v : Pattern) : List Pattern :=
  if has xs v then xs else v::xs

theorem adjoin_membership (xs : List Pattern) (v q : Pattern) :
    has (adjoin xs v) q ↔ canon q = canon v ∨ has xs q := by
  unfold adjoin
  split
  · rename_i h
    exact ⟨Or.inr, fun ok => ok.elim (fun eq => by
      change canon q ∈ xs.map canon
      rw [eq]
      exact h) id⟩
  · simp [has]

/-- Two presentations of the same set give the same *observable* result,
including refusal. The algorithm keeps untouched physical duplicates. -/
theorem representatives {xs ys : List Pattern}
    (same : ∀ q, has xs q ↔ has ys q) (old new_ : Pattern) :
    (edit xs old new_).map (fun zs => canon (.collection .hashSet zs none)) =
      (edit ys old new_).map (fun zs => canon (.collection .hashSet zs none)) := by
  cases l : edit xs old new_ with
  | none =>
    have fail : ¬has xs old := fun h => by have c := (present_iff xs old new_).mpr h; simp [l] at c
    have r : edit ys old new_ = none := by exact ite_eq_right (mt (same old).mpr fail)
    rw [r]
  | some left =>
    have live := (present_iff xs old new_).mp (by simp [l])
    obtain ⟨right,h⟩ := Option.isSome_iff_exists.mp ((present_iff ys old new_).mpr ((same _).mp live))
    rw [h]; simp only [Option.map_some,Option.some.injEq]
    apply canon_collection_of_presents
    intro v
    constructor
    · intro hv
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
      exact (membership h q).mpr (by simpa only [← same] using (membership l q).mp hv)
    · intro hv
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
      exact (membership l q).mpr (by simpa only [same] using (membership h q).mp hv)

private theorem untouched {xs : List Pattern} {key : Pattern}
    (zero : xs.countP (fun p => decide (canon p = canon key)) = 0) :
    xs.filter (fun p => decide (canon p ≠ canon key)) = xs := by
  simpa using zero

/-- The single-port implementation gives the logical answer precisely on
this admitted path, even if unrelated set members have duplicate physical
representatives. The new value may already be present. -/
theorem physical_shortcut (before after : List Pattern) (v key new_ : Pattern)
    (allowed : CollectionRoutes.permitted (.collection .hashSet (before++v::after) none)
        (.member key) before.length v = true) :
    edit (before++v::after) key new_ = some (new_::(before++after)) ∧
      canon (.collection .hashSet (before++new_::after) none) =
        canon (.collection .hashSet (new_::(before++after)) none) := by
  simp only [CollectionRoutes.permitted,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at allowed
  obtain ⟨hit,one⟩ := allowed
  simp only [List.countP_append,List.countP_cons,hit,decide_true,ite_true] at one
  have left : before.countP (fun p => decide (canon p = canon key)) = 0 := by omega
  have right : after.countP (fun p => decide (canon p = canon key)) = 0 := by omega
  constructor
  · have member : canon key ∈ (before++v::after).map canon := List.mem_map.mpr ⟨v,by simp,hit⟩
    simp only [edit,member,ite_true,List.filter_append,List.filter_cons,
      hit,ne_self_iff_false,decide_false,Bool.false_eq_true,ite_false,untouched left,untouched right]
  · apply canon_collection_of_presents
    intro p; simp [or_left_comm]

def rule (old new_ : Pattern) : Pattern → List Pattern
  | .collection .hashSet xs none => ((edit xs old new_).map (fun ys => Pattern.collection .hashSet ys none)).toList
  | _ => []

def atom (n : String) := Pattern.apply n []
def setPat (xs : List Pattern) := Pattern.collection .hashSet xs none
def a := atom "a"
def b := atom "b"
def c := atom "c"
def host (p : Pattern) := Pattern.apply "box" [p]

theorem duplicate_control :
    CollectionRoutes.scan (setPat [a,a,c]) [.member a] = [] ∧
    rule a b (setPat [a,a,c]) = [setPat [b,c]] ∧
    has [b,a,c] a ∧ ¬has [b,c] a ∧ rule a b (setPat [c]) = [] := by
  refine ⟨by decide_cbv,?_⟩
  simp [rule,edit,has,setPat,a,b,c,atom,canon]

theorem one_publication :
    let source := setPat [a,a,c]; let target := setPat [b,c]
    let wire := Mettapedia.GSLT.Compilation.EvaluationWirePaths.wire
    let s : Publication.Store Unit := ⟨{()},fun _ => wire (host source)⟩
    RuleDomains.Fires (E := CollectionPublication.E) (.parts RulePositions.anywhere (CollectionPublication.program (rule a b)))
      RuleDomains.ClosedValues.ground ⟨(),[],s.live,s.label⟩
      ⟨(),[(wire source,wire source)],s.live,Function.update s.label () (wire (host target))⟩ (fun _ => true) := by
  intro source target wire s
  have pick : CollectionRoutes.Selects (host source) [.field 0] [0] source := .descend rfl rfl .here
  obtain ⟨_,_,commit⟩ := CollectionPublication.issue s [] (by intro _ hin; cases hin) (rule a b) ()
    (Finset.mem_singleton_self ()) (host := host source) (result := host target) rfl pick
    (by change setPat [b,c] ∈ rule a b (setPat [a,a,c]); rw [duplicate_control.2.1]; exact .head _) (by rfl) (fun _ => true)
  exact commit rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SetMemberEdits
