module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.FamilySearch
public import Mettapedia.GSLT.Compilation.Correctness.ProgramAlternatives

/-!
# Observing a step through additional contexts

An observer may open positions beyond the ones declared as evaluation
contexts. A premise of a source rule still invokes the declared program.
Only the observation can use the extra positions. Closing under them
does not add equations or admit a path as a single contraction.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Frames

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open IndCompiler.Contextual
open OperationalColimits (Test)
open Positive.Search (endpoints probe probe_iff)

/-- A choice of position relates the two outer states to the two
states at the hole. The latter can have a longer telescope. -/
abbrev Positions (P : Program) := P.State → P.State → P.State → P.State → Nat → Bool

variable {P : Program} (F : Positions P)

inductive Move : P.State → P.State → Prop
  | declared {x y} (step : P.sourceGraph.Step x y) : Move x y
  | inside {x y a b u v n} (before : P.sourceGraph.Equiv x a) (hole : F a b u v n)
      (child : Move u v) (after : P.sourceGraph.Equiv b y) : Move x y

theorem Move.around {x y a b : P.State} (left : P.sourceGraph.Equiv x a)
    (step : Move F a b) (right : P.sourceGraph.Equiv b y) : Move F x y := by
  cases step with
  | declared h => exact .declared ((Program.Reading.one P).around left h right)
  | inside l pos inner r =>
    exact .inside (P.sourceGraph.equations.iseqv.trans left l) pos inner
      (P.sourceGraph.equations.iseqv.trans r right)

def graph : GSLT where
  Term := P.State
  equations := P.sourceGraph.equations
  rewrites := Move F
  rewrites_resp_left h p :=
    ⟨_,Move.around F (P.sourceGraph.equations.iseqv.symm h) p (.refl _),.refl _⟩
  rewrites_resp_right p h := Move.around F (.refl _) p h

def declared (P : Program) : Positions P := fun _ _ _ _ _ => false

/-- With no extra positions the original operational graph is recovered. -/
theorem declared_step (x y : P.State) :
    (graph (declared P)).Step x y ↔ P.sourceGraph.Step x y := by
  constructor
  · intro step
    cases step with
    | declared h => exact h
    | inside _ h _ _ => cases h
  · exact Move.declared

theorem monotone {F' : Positions P} (incl : ∀ a b u v n, F a b u v n → F' a b u v n)
    {x y : P.State} (go : Move F x y) : Move F' x y := by
  induction go with
  | declared h => exact .declared h
  | inside l atHole _ r child => exact .inside l (incl _ _ _ _ _ atHole) child r

abbrev Question (P : Program) := Test × P.State × P.State
abbrev Pick (P : Program) := Bool × Nat × P.State × P.State × P.State × P.State

def inputs (x : P.State) : Enumeration (Pick P) :=
  let s := endpoints P x
  (Enumeration.encodable Bool).product
    ((Enumeration.encodable Nat).product (s.product (s.product (s.product s))))

/-- The caller can ask for equality, a contraction, a run or a run
modulo equations. The only recursive premise of an extra frame that
can move is its child. A run can instead have many moving premises. -/
def next : Question P → Pick P → Option (List (Question P))
  | (.same,x,y),(_,n,_) => if probe P x y .same n then some [] else none
  | (.equivalent,x,y),(_,n,_) => if probe P x y .equivalent n then some [] else none
  | (.contraction,x,y),(false,n,_) => if probe P x y .contraction n then some [] else none
  | (.contraction,x,y),(true,n,a,b,u,v) =>
      if F a b u v n then
        some [(.equivalent,x,a),(.contraction,u,v),(.equivalent,b,y)]
      else none
  | (.reach,x,y),(false,_) => some [(.same,x,y)]
  | (.reach,x,y),(true,_,a,_) => some [(.contraction,x,a),(.reach,a,y)]
  | (.modulo,x,y),(_,_,a,_) => some [(.reach,x,a),(.equivalent,a,y)]

def rule : RuleSearch.Rule (Question P) :=
  RuleSearch.Rule.dependent (V := fun _ => Pick P) (fun q => (inputs q.2.1).atRank) (next F)

def program := RuleSearch.Program.ofList [rule F]

instance : Finite (program F).Site := inferInstanceAs (Finite (RuleSearch.Program.ofList _).Site)

theorem fires (q : Question P) (ps : List (Question P)) :
    (program F).system.rule q ps ↔ ∃ z, next F q z = some ps := by
  rw [program,RuleSearch.Program.ofList_rule]
  simp only [List.mem_singleton,exists_eq_left]
  exact RuleSearch.Rule.dependent_iff (values := fun a : Question P => (inputs a.2.1).atRank)
    (read := next F) (x := q) (inputs q.2.1).reaches

def holds (q : Question P) := q.1.holds (graph F) q.2.1 q.2.2

private theorem from_probe {x y : P.State} {t : Test} {n : Nat}
    (seen : probe P x y t n) : holds F (t,x,y) := by
  let embed : OperationalTranslation P.sourceGraph (graph F) :=
    ⟨id,id,Move.declared⟩
  exact t.carry embed ((probe_iff P x y t).mp ⟨n,seen⟩)

theorem sound {q : Question P} (done : (program F).system.Holds q) : holds F q := by
  change (program F).system.Judgment at q
  induction done with
  | hyp h => exact h.elim
  | @infer q ps use _ ih =>
    obtain ⟨⟨localStep,n,a,b,u,v⟩,ok⟩ := (fires F _ _).mp use
    obtain ⟨t,x,y⟩ := (q : Question P)
    cases t with
    | same | equivalent =>
      simp only [next] at ok
      split at ok
      · exact from_probe F (by assumption)
      · contradiction
    | contraction =>
      cases localStep
      · simp only [next] at ok
        split at ok
        · exact from_probe F (by assumption)
        · contradiction
      · simp only [next] at ok
        split at ok
        · cases ok
          exact Move.inside (ih _ List.mem_cons_self) (by assumption : F a b u v n)
            (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        · contradiction
    | reach =>
      cases localStep <;> cases ok
      · have : x = y := ih _ List.mem_cons_self
        exact this ▸ GSLT.MultiStep.refl (S := graph F) x
      · exact GSLT.MultiStep.step (S := graph F) (u := a) (ih _ List.mem_cons_self)
          (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | modulo =>
      cases ok
      exact ⟨a,ih _ List.mem_cons_self,ih _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private theorem base {x y : P.State} {t : Test} (h : t.holds P.sourceGraph x y)
    (baseTest : t = .same ∨ t = .equivalent ∨ t = .contraction) :
    (program F).system.Holds (t,x,y) := by
  obtain ⟨n,found⟩ := (probe_iff P x y t).mpr h
  refine .infer ((fires F (t,x,y) []).mpr ⟨(false,n,x,x,x,x),?_⟩) nofun
  rcases baseTest with rfl | rfl | rfl <;> simp only [next,found,↓reduceIte]

theorem move {x y : P.State} (h : Move F x y) :
    (program F).system.Holds (.contraction,x,y) := by
  induction h with
  | declared step => exact base F step (Or.inr (Or.inr rfl))
  | @inside x y a b u v n left hole _ right child =>
    refine .infer ((fires F (.contraction,x,y)
      [(.equivalent,x,a),(.contraction,u,v),(.equivalent,b,y)]).mpr
        ⟨(true,n,a,b,u,v),by simp [next,hole]⟩) ?_
    intro z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact base F left (Or.inr (Or.inl rfl))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact child
    cases List.mem_singleton.mp mem
    exact base F right (Or.inr (Or.inl rfl))

theorem run {x y : P.State} (h : (graph F).MultiStep x y) :
    (program F).system.Holds (.reach,x,y) := by
  change (graph F).Term at x y
  induction h with
  | refl x =>
    refine .infer ((fires F (.reach,x,x) [(.same,x,x)]).mpr ⟨(false,0,x,x,x,x),rfl⟩) ?_
    intro z mem
    cases List.mem_singleton.mp mem
    exact base F rfl (.inl rfl)
  | @step x z y one _ rest =>
    refine .infer ((fires F (.reach,x,y) [(.contraction,x,z),(.reach,z,y)]).mpr
      ⟨(true,0,z,z,z,z),rfl⟩) ?_
    intro w mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact move F one
    cases List.mem_singleton.mp mem
    exact rest

theorem complete {q : Question P} (yes : holds F q) : (program F).system.Holds q := by
  obtain ⟨t,x,y⟩ := q
  cases t with
  | same => exact base F yes (.inl rfl)
  | equivalent => exact base F yes (.inr (.inl rfl))
  | contraction => exact move F yes
  | reach => exact run F yes
  | modulo =>
    obtain ⟨z,go,conv⟩ := yes
    refine .infer ((fires F (.modulo,x,y) [(.reach,x,z),(.equivalent,z,y)]).mpr
      ⟨(false,0,z,z,z,z),rfl⟩) ?_
    intro w mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact run F go
    cases List.mem_singleton.mp mem
    exact base F conv (.inr (.inl rfl))

theorem search (q : Question P) :
    (∃ n, (program F).search q n) ↔ holds F q :=
  ((program F).search_iff q).trans ⟨sound F, complete F⟩

theorem execution {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) (q : Question P) :
    CallFirings.Live.Answers (program F).entry X a prior q () ↔ holds F q :=
  ((program F).executes X a prior q).symm.trans (search F q)

#print axioms search
#print axioms execution

end Mettapedia.GSLT.FamilyInterpretation.Frames
