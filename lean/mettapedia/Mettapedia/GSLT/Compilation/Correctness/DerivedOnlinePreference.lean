module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineExecution

/-!
# Realizing all permitted choices without backtracking on a publication

One controller selects a single result. To recover nondeterminism, give
it a preferred proof prefix. Only an offer still able to meet every
challenge can override the ordinary order among alternatives.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

/-- A request for a particular output is advisory. It must not
override the continuation condition. -/
abbrev Pick (f : State A → State B) := List Event → List Event →
  (e : Firing A) → Option (List Event) → Option (Output f e)

def candidate (W : RelationAt A B) (xs ys : List Event)
    (e : Firing A) (b : Output f e) :=
  At W (xs ++ [e.val]) (ys ++ word b.val)

/-- A resolver must honor an available exact word. A stale preference
places no obligation on it beyond choosing a valid alternative. -/
structure Resolver (W : RelationAt A B) (pick : Pick f) : Prop where
  valid : ∀ xs ys e hint b, pick xs ys e hint = some b → candidate W xs ys e b
  available : ∀ xs ys e hint, (∃ b : Output f e, candidate W xs ys e b) →
    ∃ b, pick xs ys e hint = some b
  requested : ∀ xs ys e (b : Output f e), candidate W xs ys e b →
    pick xs ys e (some (word b.val)) = some b

def prefer (pick : Pick f) (plan : List (Row f)) : Next f :=
  fun rs e =>
    let hint := (plan[rs.length]?).map (fun r => word r.output.val)
    pick (source rs) (target rs) e hint

variable {R W : RelationAt A B} {pick : Pick f}

theorem Resolver.implements (h : Resolver W pick) (plan : List (Row f))
    (ok : Closed R W f) (start : Ready R W f [] []) :
    Selects R (machine (prefer pick plan)) := by
  apply Resolves.selects (S := atRows (f := f) W) _ (Or.inl rfl) (fun _ => ok.safe)
  constructor
  · intro rs _ e b hit
    have allowed := h.valid _ _ _ _ _ hit
    exact Or.inr (by simpa [candidate,source,target,extend] using allowed)
  · intro rs state e need
    exact h.available _ _ _ _ (ok.ready start state e need)

/-- When a whole prescribed plan passes the continuation test,
the synthesized controller can reproduce every one of its cuts. -/
theorem Resolver.follows (h : Resolver W pick)
    {p : History A} {q : History B} {plan : List (Row f)}
    (fit : Segments p q plan) (licensed : Licensed W plan) :
    Follows (machine (prefer pick plan)) [] plan plan := by
  have runs (us vs : List (Row f)) (whole : us ++ vs = plan) :
      Follows (machine (prefer pick plan)) us vs plan := by
    induction vs generalizing us with
    | nil =>
      rw [List.append_nil] at whole
      exact whole
    | cons r vs ih =>
      have pre : us ++ [r] <+: plan := ⟨vs,by simpa using whole⟩
      have use : source (us ++ [r]) <+: word p.block.val := by
        rw [← fit.2.2.1]
        exact pre.map _
      have demand : Demand (fun s t => s = p ∧ t = q) (source (us ++ [r])) :=
        ⟨p,q,⟨rfl,rfl⟩,use⟩
      obtain ⟨x,y,cuts⟩ := connected _ (by simp) demand
      have allowed : candidate W (source us) (target us) r.input r.output := by
        refine ⟨x,y,licensed _ pre x y cuts,?_,?_⟩
        · simpa [source] using cuts.2.2.1.symm
        · simpa [target] using cuts.2.2.2.symm
      refine ⟨us ++ [r],(read_iff _ _ _ _).mpr ⟨?_,rfl⟩,ih _ (by simpa using whole)⟩
      have next : plan[us.length]? = some r := by
        rw [← whole]
        simp
      simp only [prefer,next,Option.map_some]
      exact h.requested _ _ _ _ allowed
  exact runs [] plan rfl

theorem Resolver.exact (h : Resolver W pick)
    {p : History A} {q : History B} {plan : List (Row f)}
    (fit : Segments p q plan) (licensed : Licensed W plan) :
    (machine (prefer pick plan)).image p = some q :=
  (realizes ..).mpr ⟨plan,plan,h.follows fit licensed,fit⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
