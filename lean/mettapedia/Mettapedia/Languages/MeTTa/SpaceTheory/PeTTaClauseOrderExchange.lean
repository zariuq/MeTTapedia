module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchangeOrbit

/-! # The exact exchange class of an entered clause lookup
Two *candidate attempts* may exchange here when no supplied value
vector can select both. For original labelled occurrences this generates
all and only the permutations preserving every ordered hit word. It
does not exchange effects or retry continuations inside clause bodies. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open PeTTaStoredApplication (Slot Hit named select hits)
open ValuePatternLanguage (overlap Both)
open Relation

def independent (_ : List Slot) (a b : Slot) := (overlap a.2.arguments b.2.arguments).isNone
private theorem separate (pre : List Slot) (a b : Slot) :
    independent pre a b=true ↔ ¬ ∃ vs, Both a.2.arguments b.2.arguments vs := by
  unfold independent; rw [← ValuePatternLanguage.overlap_iff]; cases overlap a.2.arguments b.2.arguments <;> simp

private theorem preserve_edge {pre left right} (step : PrefixExchange.Edge independent pre left right) (vs : List Atom) :
    left.filterMap (select vs)=right.filterMap (select vs) := by
  induction step with
  | here pre a b tail yes =>
    have apart := (separate pre a b).mp yes
    cases l : SpaceSemantics.matchValue.matchValues [] a.2.arguments vs <;>
      cases r : SpaceSemantics.matchValue.matchValues [] b.2.arguments vs <;> simp [select,l,r]
    exact False.elim (apart ⟨vs,⟨_,l⟩,⟨_,r⟩⟩)
  | next pre a inner ih =>
    cases h : select vs a <;> simp [h,ih]

private theorem promote (prefix_ left right : List Slot) (a : Slot)
    (clear : ∀ b ∈ left, independent [] b a=true) :
    ReflTransGen (PrefixExchange.Edge independent prefix_) (left++a::right) (a::(left++right)) := by
  induction left generalizing prefix_ with
  | nil => exact .refl
  | cons b tail ih =>
    have rest := ih (prefix_++[b]) (fun x mem => clear x (List.mem_cons_of_mem _ mem))
    have moved := ReflTransGen.lift (List.cons b) (p:=PrefixExchange.Edge independent prefix_)
      (fun _ _ h => PrefixExchange.Edge.next prefix_ b h) _ _ rest
    exact moved.tail (.here prefix_ b a _ (clear b (List.mem_cons_self ..)))

private theorem merge_to_source (source plan pre : List Slot) (perm : plan.Perm source)
    (ascending : source.Pairwise (fun a b => a.1<b.1)) (good : diagnose plan=none) :
    ReflTransGen (PrefixExchange.Edge independent pre) plan source := by
  induction source generalizing plan pre with
  | nil => obtain rfl := perm.eq_nil; exact .refl
  | cons a rest ih =>
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (perm.mem_iff.mpr (List.mem_cons_self ..))
    subst plan
    have remaining : (l++r).Perm rest := (List.perm_middle.symm.trans perm).cons_inv
    have pairs := (diagnosis _).mp good
    have smaller := List.pairwise_cons.mp ascending
    have movable (b : Slot) (mem : b∈l) : independent [] b a=true := by
      have prior : a.1<b.1 := smaller.1 b (remaining.mem_iff.mp (List.mem_append_left _ mem))
      have leg : [b,a].Sublist (l++a::r) :=
        (List.singleton_sublist.mpr mem).append ((List.singleton_sublist).mpr (List.mem_cons_self ..))
      have clean := pairs.forall_sublist leg
      change compareHeads (descriptor b) (descriptor a)=none at clean
      have bad : ¬b.1<a.1 := Nat.not_lt_of_ge prior.le
      cases h : overlap b.2.arguments a.2.arguments with
      | none => simp [independent,h]
      | some v => simp [compareHeads,descriptor,bad,h] at clean
    have del := (List.sublist_cons_self a r).append_left l
    have suffix_ := ih (l++r) (pre++[a]) remaining smaller.2 ((diagnosis _).mpr (pairs.sublist del))
    exact (promote pre l r a movable).trans (ReflTransGen.lift (List.cons a) (p:=PrefixExchange.Edge independent pre)
      (fun _ _ e => PrefixExchange.Edge.next pre a e) _ _ suffix_)

theorem exchange_iff (atoms : List Atom) (h : String) (p : List Slot) (origins : p.Perm (named atoms h)) :
    PrefixExchange.Reach independent p (named atoms h) ↔ ∀ vs, p.filterMap (select vs)=hits atoms h vs := by
  constructor
  · intro run_ vs
    change p.filterMap (select vs)=(named atoms h).filterMap (select vs)
    generalize named atoms h = target at run_ ⊢
    induction run_ with
    | refl => rfl
    | tail _ step ih => exact ih.trans (preserve_edge step vs)
  · intro safe
    exact merge_to_source _ _ [] origins (named_order ..) ((catalogue_iff atoms h p origins).mpr safe)

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder

