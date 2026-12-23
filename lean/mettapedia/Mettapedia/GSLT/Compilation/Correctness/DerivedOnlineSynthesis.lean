module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineInvariant

/-!
# Selecting a single causal translation

The controller's memory is the actual prefix, including all receiving
blocks and their cuts. A choice must leave a position supporting every
possible future source challenge. The abstract existence theorem uses
choice. The implementation lemma also admits executable selectors.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

abbrev Next (f : State A → State B) :=
  List (Row f) → (e : Firing A) → Option (Output f e)

def machine (ask : Next f) : Controller A B f where
  Memory := List (Row f)
  initial := []
  read rs e ends := (ask rs e).map fun b =>
    (extend rs e b,aligned ⟨e,b⟩ e ends rfl)

theorem read_iff (ask : Next f) (s t : List (Row f)) (r : Row f) :
    (machine ask).read s r.input ⟨rfl⟩ = some (t,r.output) ↔
      ask s r.input = some r.output ∧ t = s ++ [r] := by
  rcases r with ⟨e,b⟩
  change (ask s e).map (fun c => (extend s e c,c)) = some (t,b) ↔
    ask s e = some b ∧ t = s ++ [⟨e,b⟩]
  constructor
  · intro read
    obtain ⟨c,chosen,eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨h,rfl⟩ := Prod.mk.inj eq
    exact ⟨chosen,h.symm⟩
  · rintro ⟨yes,rfl⟩
    rw [yes];rfl

variable {R : History A → History B → Prop} {S : List (Row f) → Prop} {ask : Next f}

/-- An implementation can use any way of resolving a choice that
preserves the winning invariant. -/
structure Resolves (R : History A → History B → Prop)
    (S : List (Row f) → Prop) (ask : Next f) : Prop where
  sound : ∀ rs, S rs → ∀ e b, ask rs e = some b → S (extend rs e b)
  serves : ∀ rs, S rs → ∀ e, Demand R (source rs ++ [e.val]) → ∃ b, ask rs e = some b

theorem Resolves.follows (good : Resolves R S ask) (s rs t : List (Row f))
    (ok : S s) (h : Follows (machine ask) s rs t) : t = s ++ rs ∧ S t := by
  induction rs generalizing s with
  | nil =>
    change s = t at h
    subst t
    exact ⟨(List.append_nil _).symm,ok⟩
  | cons r rs ih =>
    obtain ⟨v,read,tail⟩ := h
    obtain ⟨called,eq⟩ := (read_iff ask _ _ _).mp read
    subst v
    obtain ⟨done,final⟩ := ih _ (good.sound s ok _ _ called) tail
    exact ⟨by simpa [extend] using done,final⟩

theorem Resolves.responds (good : Resolves R S ask) (s : List (Row f)) (ok : S s)
    (es : List Event) (need : Demand R (source s ++ es))
    (valid : ∀ e ∈ es, Event.program A e) :
    ∃ t ys, Live.substitutes (machine ask) s es t ys := by
  induction es generalizing s with
  | nil => exact ⟨s,[],rfl,rfl⟩
  | cons e es ih =>
    let item : Firing A := ⟨e,valid e List.mem_cons_self⟩
    have d : Demand R (source s ++ [e]) := by
      obtain ⟨p,q,m,tail,eq⟩ := need
      exact ⟨p,q,m,es ++ tail,by simpa using eq⟩
    obtain ⟨b,h⟩ := good.serves s ok item d
    have next := good.sound s ok item b h
    have needed : Demand R (source (extend s item b) ++ es) := by
      simpa [source,extend,item] using need
    obtain ⟨t,ys,rest⟩ := ih _ next needed (fun x mem => valid x (List.mem_cons_of_mem _ mem))
    exact ⟨t,word b.val ++ ys,item.property,extend s item b,b,ys,
      (read_iff ask _ _ ⟨item,b⟩).mpr ⟨h,rfl⟩,rest,rfl⟩

theorem Resolves.selects (good : Resolves R S ask) (start : S [])
    (safe : ∀ rs, S rs → Permitted R rs) : Selects R (machine ask) where
  sound p q h := by
    obtain ⟨rs,t,follow,seg⟩ := (realizes ..).mp h
    have all : S rs := by
      obtain ⟨eq,h⟩ := good.follows [] rs t start follow
      rw [eq,List.nil_append] at h
      exact h
    exact safe _ all p q seg
  covers p q h := by
    have need : Demand R (source (f := f) [] ++ word p.block.val) :=
      ⟨p,q,h,[],List.append_nil _⟩
    obtain ⟨t,ys,steps⟩ := good.responds _ start _ need (Live.reads p.block.val).2
    obtain ⟨w,ok,_⟩ := (Live.substitute_iff (machine ask) p.block.val _ t ys).mp steps
    have pos := lt_of_lt_of_le p.block.property ((machine ask).grows ok)
    let target : Block B (f p.start) (f p.finish) := ⟨w,pos⟩
    have carry := ((machine ask).carry_iff (machine ask).initial t p.block target).mpr ok
    exact ⟨⟨_,_,target⟩,by rw [Controller.image,carry];rfl⟩

noncomputable def choose (S : List (Row f) → Prop) : Next f := by
  classical
  exact fun rs e =>
    if h : ∃ b, S (extend rs e b) then some h.choose else none

theorem Invariant.resolves (h : Invariant R S) : Resolves R S (choose S) where
  sound rs _ e b hit := by
    unfold choose at hit
    split at hit
    · rename_i some
      cases hit
      exact some.choose_spec
    · contradiction
  serves rs ok e d := by
    have found := h.progress rs ok e d
    exact ⟨found.choose,by simp [choose,found]⟩

theorem selects_iff (R : History A → History B → Prop) (f : State A → State B) :
    (∃ u : Controller A B f, Selects R u) ↔ ∃ S : List (Row f) → Prop, S [] ∧ Invariant R S := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨_,reached_nil u,h.invariant⟩
  · rintro ⟨S,ok,h⟩
    exact ⟨_,h.resolves.selects ok h.safe⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
