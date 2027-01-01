module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagQueries
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedDepth

/-!
# An explicit sufficient fuel for finite forward observations

The bound depends on the formula and subject. At a modality it takes
the maximum between the premise cost of the current presentation and
the recursive cost at each distinct matching endpoint. A Boolean node
takes the maximum of the costs of its children. The recursion is on the
formula alone, so it also applies to infinite transition systems.

The proof compares successor lists at different fuels up to canonical
forms. Neither their order nor the number of proofs of a step matters.
The result holds for every fixed-point budget, including zero.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open LocalModalSearch (compact bounded unfoldOne representative)

variable {language : LanguageDef.Source} {b : Block} {carrier : GrammarRule}
    {env : RelationEnv} {s t : Pattern} {l : StepLabel}
    {f : Formula 0} {fuel : ℕ} {next : List Pattern}

/-- The finite forward Boolean fragment, in negation normal form.
Nominals denote admitted processes. Rule labels can have any finite
depth and need not be possible in the language. -/
inductive Forward (language : LanguageDef.Source) (b : Block) : Formula 0 → Prop
  | top : Forward language b .top
  | bot : Forward language b .bot
  | isTerm {x} : domain language b x = true → Forward language b (.is x)
  | other {x} : domain language b x = true → Forward language b (.isNot x)
  | both {f g : Formula 0} : Forward language b f → Forward language b g → Forward language b (.and f g)
  | either {f g : Formula 0} : Forward language b f → Forward language b g → Forward language b (.or f g)
  | diamond {l : StepLabel} {f : Formula 0} :
      l.isContext = false → Forward language b f → Forward language b (.possibly l f)
  | box {l : StepLabel} {f : Formula 0} :
      l.isContext = false → Forward language b f → Forward language b (.necessarily l f)

theorem Forward.dual (valid : Forward language b f) : Forward language b f.dual := by
  induction valid with
  | top => exact .bot
  | bot => exact .top
  | isTerm h => exact .other h
  | other h => exact .isTerm h
  | both _ _ a c => exact .either a c
  | either _ _ a c => exact .both a c
  | diamond h _ a => exact .box h a
  | box h _ a => exact .diamond h a

theorem no_context {hole : String} {c : Pattern} :
    ¬ Forward language b (.possibly (.context hole c l) f) := by
  intro valid
  cases valid with
  | diamond h => contradiction

def layer (b : Block) (s : Pattern) := ScopedBags.Fuel.layers (prepared b s) + 1

private theorem member_bound {cost : Pattern → ℕ} (m : t ∈ next) :
    cost t ≤ (next.map cost).foldr max 0 := by
  induction next with
  | nil => contradiction
  | cons p ps ih =>
    rw [List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp m with rfl | h
    · exact le_max_left ..
    · exact le_trans (ih h) (le_max_right ..)

namespace Profile

variable (profile : Profile language b carrier)

/-- The lists used by the executable after label selection. -/
def endpoints (env : RelationEnv) (fuel : ℕ) : Successors env language (reading b) := by
  letI := profile.toBlockLanguage
  exact compact canonical (profile.labelled env fuel)

def children (env : RelationEnv) (l : StepLabel) (s : Pattern) : List Pattern :=
  ((profile.endpoints env (layer b s)).list l s).getD []

/-- A computable premise bound. An empty set of successors contributes
zero to the recursive maximum, but its source still needs one search. -/
def fuelFor (env : RelationEnv) : Formula 0 → Pattern → ℕ
  | .and f g,s | .or f g,s => max (fuelFor env f s) (fuelFor env g s)
  | .possibly l f,s | .necessarily l f,s =>
    max (layer b s) (((profile.children env l s).map (fuelFor env f)).foldr max 0)
  | _,_ => 0
termination_by f _ => sizeOf f

theorem listed (env : RelationEnv) (ok : domain language b s = true) (direct : l.isContext = false)
    (enough : layer b s ≤ fuel) : ∃ next, (profile.endpoints env fuel).list l s = some next := by
  obtain ⟨xs,seen,_⟩ := profile.exhaustive (env := env) ok direct (fuel := fuel) enough
  simp only [endpoints,compact,labelled,seen,Option.map_some]
  exact ⟨_,rfl⟩

include profile in
theorem target (ok : domain language b s = true) (direct : l.isContext = false)
    (step : (referenceStructure env language (reading b)).step s l t) : domain language b t = true := by
  let _ := profile.toBlockLanguage
  obtain ⟨_,_,p,q,w,before,_,valid,_,after,_⟩ := step
  have entered := (typedDomain.equivalent_iff ((placed_iff direct).mp before)).mp ok
  obtain ⟨typed,obj,_⟩ := profile.realize (admitted.mp entered).1 (admitted.mp entered).2 valid
  exact (typedDomain.equivalent_iff after).mp (admitted.mpr ⟨typed,obj⟩)

theorem fixed (ok : domain language b s = true) (direct : l.isContext = false)
    (seen : (profile.endpoints env fuel).list l s = some next) (m : t ∈ next) :
    domain language b t = true ∧ normal language b t = t := by
  let _ := profile.toBlockLanguage
  obtain ⟨xs,listed,rfl⟩ := Option.map_eq_some_iff.mp seen
  obtain ⟨p,member,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp m)
  have inside := profile.target ok direct ((profile.labelled env fuel).sound listed _ member)
  rw [representative,ite_eq_left inside]
  exact ⟨(canonical (env := env)).admitted_canon inside,(canonical (env := env)).idempotent inside⟩

/-- Larger premise budgets cannot introduce a new target class. -/
theorem inside (ok : domain language b s = true) (direct : l.isContext = false)
    (seen : (profile.endpoints env fuel).list l s = some next) (m : t ∈ next) :
    t ∈ profile.children env l s := by
  let _ := profile.toBlockLanguage
  obtain ⟨xs,listed⟩ := profile.listed env ok direct (le_refl _)
  have step := (profile.endpoints env fuel).sound seen t m
  obtain ⟨u,mem,eq⟩ := (profile.endpoints env (layer b s)).complete listed _ step
  obtain ⟨good,fixedU⟩ := profile.fixed ok direct listed mem
  have same := canonical.same good eq
  rw [fixedU,(profile.fixed ok direct seen m).2] at same
  rw [children,listed,Option.getD_some,← same]
  exact mem

theorem covered (ok : domain language b s = true) (direct : l.isContext = false)
    (enough : max (layer b s) (((profile.children env l s).map (profile.fuelFor env f)).foldr max 0) ≤ fuel) :
    ∃ next, (profile.endpoints env fuel).list l s = some next ∧
      ∀ t ∈ next, domain language b t = true ∧ profile.fuelFor env f t ≤ fuel := by
  obtain ⟨localCost,childrenCost⟩ := max_le_iff.mp enough
  obtain ⟨xs,seen⟩ := profile.listed env ok direct localCost
  exact ⟨xs,seen,fun _ m => ⟨(profile.fixed ok direct seen m).1,
    le_trans (member_bound (profile.inside ok direct seen m)) childrenCost⟩⟩

def handles (language : LanguageDef.Source) (b : Block) (base : Formula 0 → Pattern → Option Bool) : Prop :=
  ∀ x s, domain language b x = true → domain language b s = true →
    (∃ u, base (.is x) s = some u) ∧ (∃ u, base (.isNot x) s = some u)

theorem evaluate {base : Formula 0 → Pattern → Option Bool} (atoms : handles language b base)
    (forward : Forward language b f) (ok : domain language b s = true) (enough : profile.fuelFor env f s ≤ fuel)
    {d : ℕ} (depth : f.modalHeight < d) :
    ∃ v, modalEvalAt (profile.endpoints env fuel) base d f s = some v := by
  induction forward generalizing s d with
  | top =>
    cases d with
    | zero => omega
    | succ => exact ⟨true,rfl⟩
  | bot =>
    cases d with
    | zero => omega
    | succ => exact ⟨false,rfl⟩
  | isTerm h =>
    cases d with
    | zero => omega
    | succ => exact (atoms _ _ h ok).1
  | other h =>
    cases d with
    | zero => omega
    | succ => exact (atoms _ _ h ok).2
  | both _ _ a c | either _ _ a c =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [Formula.modalHeight,Nat.succ_lt_succ_iff,max_lt_iff] at depth
      rw [fuelFor] at enough
      obtain ⟨first,left⟩ := a ok (max_le_iff.mp enough).1 depth.1
      obtain ⟨second,right⟩ := c ok (max_le_iff.mp enough).2 depth.2
      simp [modalEvalAt,left,right]
  | diamond direct _ ih | box direct _ ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [Formula.modalHeight,Nat.succ_lt_succ_iff] at depth
      rw [fuelFor] at enough
      obtain ⟨xs,listed,good⟩ := profile.covered ok direct enough
      rw [modalEvalAt,listed]
      first | apply PresentedDescent.anyOf_settled | apply PresentedDescent.allOf_settled
      intro entry present
      obtain ⟨u,mem,rfl⟩ := List.mem_map.mp present
      exact ih (good u mem).1 (good u mem).2 depth

/-- Every sufficient premise fuel settles the requested formula, with
no further condition on the unfolding budget. -/
theorem conclusive (forward : Forward language b f) (ok : domain language b s = true)
    (enough : profile.fuelFor env f s ≤ fuel) (rounds : ℕ) :
    ∃ v, (profile.decider env fuel rounds).decide f s = some v := by
  let _ := profile.toBlockLanguage
  cases rounds with
  | zero =>
    exact profile.evaluate (base := (namedDecider _ _ canonical).decide)
      (by
        intro x t hx ht
        simp only [namedDecider,hx,ht,Bool.and_self,↓reduceIte]
        exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩) forward ok enough (Nat.lt_succ_self _)
  | succ n =>
    let base := namedDecider _ _ (canonical (language := language) (b := b) (env := env))
    let previous := bounded (profile.endpoints env fuel) base n
    exact profile.evaluate (base := (unfoldOne base previous).decide)
      (by
        intro x t hx ht
        simp only [unfoldOne,base,namedDecider,hx,ht,Bool.and_self,↓reduceIte]
        exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)
      forward ok enough (Nat.lt_succ_self _)

end Profile

theorem answer_exact {conf : Configuration language}
    (forward : Forward (presentation language conf.block) conf.block f)
    (ok : domain (presentation language conf.block) conf.block s = true)
    (enough : conf.profile.fuelFor env f s ≤ fuel) (rounds : ℕ) :
    let truth := (referenceStructure env (presentation language conf.block) (reading conf.block)).sat Env.closed f s
    (answer conf env fuel f s rounds = .proved .decided ∧ truth) ∨
    (answer conf env fuel f s rounds = .refuted .decided ∧ ¬ truth) := by
  obtain ⟨v,decision⟩ := conf.profile.conclusive forward ok enough rounds
  cases v with
  | false =>
    have result : answer conf env fuel f s rounds = .refuted .decided := by
      simp [answer,askWith,decision]
    exact .inr ⟨result,answer_refuted result⟩
  | true =>
    have result : answer conf env fuel f s rounds = .proved .decided := by
      simp [answer,askWith,decision]
    exact .inl ⟨result,answer_proved result⟩

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
