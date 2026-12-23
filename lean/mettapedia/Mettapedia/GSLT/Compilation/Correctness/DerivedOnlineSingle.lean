module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineAlternatives

/-!
# When one controller presents the whole relation

Once every permitted pair has a licensed past, uniqueness at each input
forces future agreement. There is then an implementation that realizes
the entire policy, with neither advance knowledge nor a choice of plan.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

variable {R : RelationAt A B} {u : Controller A B f}

theorem prior_steps {s t : u.Memory} {xs ys out : List Event}
    (steps : Live.substitutes u s ys t out) (pre : xs <+: ys) :
    ∃ r word', Live.substitutes u s xs r word' := by
  obtain ⟨suffix,rfl⟩ := pre
  induction xs generalizing s out with
  | nil => exact ⟨s,[],rfl,rfl⟩
  | cons e xs ih =>
    obtain ⟨ok,m,b,rest,issued,run,rfl⟩ := steps
    obtain ⟨r,zs,keep⟩ := ih run
    exact ⟨r,word b.val ++ zs,ok,m,b,zs,issued,keep,rfl⟩

theorem prior_output {p p' : History A} {q' : History B}
    (hit : u.image p' = some q') (pre : word p.block.val <+: word p'.block.val) :
    ∃ q, u.image p = some q := by
  obtain ⟨_,_,t,run⟩ := (Live.substitution ..).mpr hit
  obtain ⟨m,ys,steps⟩ := prior_steps run pre
  obtain ⟨w,ok,_⟩ := (Live.substitute_iff u p.block.val _ m ys).mp steps
  let b : Block B (f p.start) (f p.finish) :=
    ⟨w,lt_of_lt_of_le p.block.property (u.grows ok)⟩
  have carry := (u.carry_iff _ m p.block b).mpr ok
  exact ⟨⟨_,_,b⟩,by rw [Controller.image,carry];rfl⟩

theorem respond_after {p p' : History A} {q q' : History B} (e : Firing A)
    (past : u.image p = some q) (hit : u.image p' = some q')
    (pre : word p.block.val ++ [e.val] <+: word p'.block.val) :
    ∃ b : Output f e, candidate (fun a z => u.image a = some z)
      (word p.block.val) (word q.block.val) e b := by
  obtain ⟨rs,t,small,left⟩ := (realizes ..).mp past
  obtain ⟨vs,m,large,right⟩ := (realizes ..).mp hit
  rw [← left.2.2.1,← right.2.2.1] at pre
  obtain ⟨b,t',out⟩ := next_unique (e := e) small large pre
  have cont : reached u (extend rs e b) :=
    ⟨t',follows_append small (vs := [⟨e,b⟩]) ⟨t',out,rfl⟩⟩
  have d : Demand (fun x y => x = p' ∧ y = q') (source (extend rs e b)) := by
    refine ⟨p',q',⟨rfl,rfl⟩,?_⟩
    rw [← right.2.2.1]
    simpa [source,extend] using pre
  obtain ⟨w,z,seg⟩ := connected _ (by simp [extend]) d
  obtain ⟨t',trail⟩ := cont
  refine ⟨b,w,z,(realizes ..).mpr ⟨_,t',trail,seg⟩,?_,?_⟩
  · rw [← left.2.2.1,← seg.2.2.1]
    simp [source,extend]
  · rw [← left.2.2.2,← seg.2.2.2]
    simp [target,extend]

def Single (R : RelationAt A B) :=
  ∀ p q q', R p q → R p q' → q = q'

theorem Single.closed (det : Single R) (past : Segmented R f) : Closed R R f where
  allowed _ _ := id
  forward p q yes e need := by
    obtain ⟨p',q',ok,pre⟩ := need
    obtain ⟨u,i,hit⟩ := (certificate R past p' q').mp ok
    have sound a b (step : u.image a = some b) : R a b :=
      (certificate R past a b).mpr ⟨u,i,step⟩
    have less : word p.block.val <+: word p'.block.val :=
      (List.prefix_append _ [e.val]).trans pre
    obtain ⟨z,chosen⟩ := prior_output hit less
    obtain rfl := det p q z yes (sound p z chosen)
    obtain ⟨b,x,y,act,h,k⟩ := respond_after e chosen hit pre
    exact ⟨b,x,y,sound _ _ act,h,k⟩

theorem single_iff (R : RelationAt A B) (f : State A → State B) :
    (∃ u : Controller A B f, ∀ p q, R p q ↔ u.image p = some q) ↔
      Segmented R f ∧ Single R := by
  constructor
  · rintro ⟨u,h⟩
    constructor
    · exact (realizable_iff ..).mp ⟨{u},fun p q => by simp [h]⟩
    intro p q q' a b
    exact Option.some.inj (((h p q).mp a).symm.trans ((h p q').mp b))
  · rintro ⟨past,det⟩
    by_cases nonempty : ∃ p q, R p q
    · have eq := (exact_past_future ..).mpr ⟨past,det.closed past⟩
      obtain ⟨p,q,m⟩ := nonempty
      rw [← eq] at m
      obtain ⟨u,ok,_⟩ := m
      refine ⟨u,fun x y => ⟨?_,ok.sound x y⟩⟩
      intro yes
      obtain ⟨z,hit⟩ := ok.covers x y yes
      rwa [det x y z yes (ok.sound _ _ hit)]
    · refine ⟨player [],fun p q => ?_⟩
      refine ⟨fun h => False.elim (nonempty ⟨_,_,h⟩),?_⟩
      intro hit
      obtain ⟨xs,pre,seg⟩ := (plays ..).mp hit
      have empty := List.prefix_nil.mp pre
      have pos := nonempty_word p.block
      rw [← seg.2.2.1,empty] at pos
      exact False.elim (Nat.lt_irrefl _ pos)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
