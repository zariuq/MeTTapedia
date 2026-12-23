module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineAlternatives

/-!
# All choices compatible with one-pass service

The output consists of executable controllers. Each controller can
serve every required source history. Together they realize exactly the
alternatives compatible with that requirement, including all permitted
cuts for any particular pair.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

variable (f : State A → State B) (t : Table A B)

def plansFor (p : History A) (q : History B) :=
  if decideTable f t then accepted (lookup (survivors f t)) f p q else []

theorem available (p : History A) (q : History B) :
    (∃ rs, rs ∈ plansFor f t p q) ↔ admitted (allows t) f p q := by
  have stable : viable (allows t) f = (fun a b => lookup (survivors f t) a b = true) := by
    funext a b
    exact propext ((survivors_iff f t a b).symm.trans (lookup_iff ..).symm)
  rw [admissible_iff,at_start,← decision,stable,effective]
  unfold plansFor
  split <;> simp_all

theorem plan_iff (p : History A) (q : History B) (rs : List (Row f)) :
    rs ∈ plansFor f t p q ↔ decideTable f t = true ∧
      Segments p q rs ∧ Licensed (allows (survivors f t)) rs := by
  unfold plansFor
  split
  · rename_i pass
    simp only [pass,true_and,accepted_iff,lookup_iff]
  · rename_i failed
    simp [failed]

/-- Every preferred sequence gives a safe, domain-covering program.
If it is no longer available, the resolver selects another viable
answer. A hard requirement to follow a plan uses plansFor first. -/
def guided (w : Table A B) (plan : List (Row f)) := machine (prefer (resolve f w) plan)

theorem guide (pass : decideTable f t = true) (rs : List (Row f)) :
    Selects (allows t) (guided f (survivors f t) rs) :=
  (concrete f _).implements rs (closed f t) ((ready_iff ..).mp pass)

theorem honors (p : History A) (q : History B) (rs : List (Row f))
    (ok : rs ∈ plansFor f t p q) :
    let u := guided f (survivors f t) rs
    Selects (allows t) u ∧ u.image p = some q ∧ Follows u u.initial rs rs := by
  obtain ⟨pass,fit,yes⟩ := (plan_iff ..).mp ok
  have h := concrete f (survivors f t)
  exact ⟨guide f t pass rs,h.exact fit yes,h.follows fit yes⟩

def implementations : List (Controller A B f) :=
  let w := survivors f t
  if ready t w f [] [] then
    machine (first f w) :: t.flatMap fun z =>
      (accepted (lookup w) f z.1 z.2).map (guided f w)
  else []

theorem meets_obligations (u : Controller A B f) (built : u ∈ implementations f t) :
    Selects (allows t) u := by
  unfold implementations at built
  dsimp only at built
  split at built
  · rename_i pass
    rcases List.mem_cons.mp built with rfl | other
    · exact selects f t pass
    obtain ⟨z,_,mem⟩ := List.mem_flatMap.mp other
    obtain ⟨plan,_,rfl⟩ := List.mem_map.mp mem
    exact guide f t pass plan
  · cases built

theorem all_choices (p : History A) (q : History B) :
    (∃ u ∈ implementations f t, u.image p = some q) ↔ admitted (allows t) f p q := by
  constructor
  · rintro ⟨u,i,hit⟩
    exact ⟨u,meets_obligations f t u i,hit⟩
  · intro yes
    have mem : (p,q) ∈ t := (future (allows t) f).allowed _ _ yes
    obtain ⟨rs,offer⟩ := (available ..).mpr yes
    have pass := ((plan_iff ..).mp offer).1
    refine ⟨_,?_,(honors f t p q rs offer).2.1⟩
    unfold implementations
    dsimp only
    rw [ite_eq_left (show ready t (survivors f t) f [] [] = true from pass)]
    rw [plansFor,ite_eq_left pass] at offer
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(p,q),mem,List.mem_map_of_mem offer⟩)

def preservesAll : Bool :=
  verify f t && t.all fun z => ready t t f (word z.1.block.val) (word z.2.block.val)

theorem preservesAll_iff :
    preservesAll f t = true ↔ admitted (allows t) f = allows t := by
  rw [preservesAll,Bool.and_eq_true,verify_iff,local_iff,exact_past_future]
  apply and_congr_right
  intro _
  simp only [List.all_eq_true,Prod.forall,ready_iff]
  exact ⟨fun h => ⟨fun _ _ => id,h⟩,fun h => h.forward⟩

theorem executable (good : preservesAll f t = true) (p : History A) (q : History B) :
    (∃ u ∈ implementations f t, u.image p = some q) ↔ (p,q) ∈ t := by
  rw [all_choices,(preservesAll_iff ..).mp good]

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
