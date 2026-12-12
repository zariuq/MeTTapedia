module

public import Mettapedia.Logic.TierZero.ScopedFrames
public import Mettapedia.Logic.LP.BackwardViaForward

/-! # One stored-clause application, read in either direction

One witness selects a stored schema and a single substitution. It reads that schema
and all of its instantiated premises and concludes its instantiated head. Forward
replay checks this application as one graph node. A backward frame requests exactly
the same ordered premises. In the finite propositional fragment, both compute the
same judgments as the existing saturation and backward-via-forward demand engines.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Chaining
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.LP (PropRule PropProgram)

abbrev Clause (α : Type) := List α × α
abbrev Claim (P A : Type) := Clause P ⊕ A

abbrev theory {P A V : Type} (applySubst : V → P → A) : Theory where
  Decl := Unit
  J := Claim P A
  Rule := Clause P × V
  lookupLocal _ _ := none
  instanceAt _ rule :=
    let (clause,σ) := rule
    some (([],Sum.inl clause) :: clause.1.map (fun p => ([],Sum.inr (applySubst σ p))),
      Sum.inr (applySubst σ clause.2))

abbrev library {P A V : Type} (applySubst : V → P → A) (clauses : List (Clause P)) (facts : List A) :
    List (Sequent (theory applySubst)) :=
  clauses.map (fun r => ([],Sum.inl r)) ++ facts.map (fun a => ([],Sum.inr a))

/-- The order-independent logical reading of the persistent source library. -/
inductive Consequence {P A V : Type} (applySubst : V → P → A) (clauses : List (Clause P))
    (facts : List A) : A → Prop
  | fact {a} : a ∈ facts → Consequence applySubst clauses facts a
  | fire {r : Clause P} (stored : r ∈ clauses) (σ : V) :
    (∀ p ∈ r.1, Consequence applySubst clauses facts (applySubst σ p)) →
    Consequence applySubst clauses facts (applySubst σ r.2)

variable {P A V : Type} (σapp : V → P → A) (clauses : List (Clause P)) (facts : List A)

private def meaning (s : Sequent (theory σapp)) : Prop :=
  match s.2 with
  | .inl r => r ∈ clauses
  | .inr a => Consequence σapp clauses facts a

private theorem sound {s : Sequent (theory σapp)}
    (d : Derives (theory σapp) (library σapp clauses facts) s) : meaning σapp clauses facts s := by
  induction d with
  | imported mem =>
    rcases List.mem_append.mp mem with hr | hf
    · obtain ⟨r,m,rfl⟩ := List.mem_map.mp hr
      exact m
    · obtain ⟨a,m,rfl⟩ := List.mem_map.mp hf
      exact Consequence.fact m
  | localAt h => contradiction
  | @applyRule Γ rule ps c h _ ih =>
    obtain ⟨r,σ⟩ := rule
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Consequence.fire (ih ([],Sum.inl r) List.mem_cons_self) σ (fun p hp =>
      ih ([],Sum.inr (σapp σ p)) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))

theorem derives_iff_consequence (a : A) :
    Derives (theory σapp) (library σapp clauses facts) ([],Sum.inr a) ↔ Consequence σapp clauses facts a := by
  refine ⟨sound σapp clauses facts,?_⟩
  intro h
  induction h with
  | fact m => exact .imported (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  | @fire r m σ _ ih =>
    apply Derives.applyRule (T := theory σapp) (r := (r,σ)) rfl
    intro p hp
    rcases List.mem_cons.mp hp with rfl | inTail
    · exact .imported (List.mem_append_left _ (List.mem_map.mpr ⟨r,m,rfl⟩))
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inTail
      exact ih x hx

def ground {A : Type} (_ : Unit) (a : A) := a

def asRule [DecidableEq A] (r : Clause A) : PropRule A := ⟨r.1.toFinset,r.2⟩
def program [DecidableEq A] (rs : List (Clause A)) : PropProgram A := (rs.map asRule).toFinset

theorem finite_horn [DecidableEq A] (rs : List (Clause A)) (fs : List A) (a : A) :
    Consequence ground rs fs a ↔ Mettapedia.Logic.LP.Derivable (program rs) fs.toFinset a := by
  constructor
  · intro h
    induction h with
    | fact m => exact .fact (by simpa using m)
    | @fire r m _ _ ih =>
      apply Mettapedia.Logic.LP.Derivable.rule (r := asRule r) (by simp [program,List.mem_map.mpr ⟨r,m,rfl⟩])
      exact fun p hp => ih p (by simpa [asRule] using hp)
  · intro h
    induction h with
    | fact m => exact .fact (by simpa using m)
    | @rule r m _ ih =>
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
      exact Consequence.fire hc () (fun p hp => ih p (by simpa [asRule] using hp))

open Mettapedia.Logic.LP (chainerProves demandChainerProves chainerProves_true_iff demandChainerProves_true_iff)

theorem forward_iff_graph [Fintype A] [DecidableEq A] (rs : List (Clause A)) (fs : List A) (a : A) :
    chainerProves (program rs) fs.toFinset a = true ↔
    ∃ dag root, checkGraph (T := theory ground) (library ground rs fs) dag root ([],Sum.inr a) = true :=
  (chainerProves_true_iff _ _ _).trans ((finite_horn rs fs a).symm.trans
    ((derives_iff_consequence ground rs fs a).symm.trans (graph_iff _ _).symm))

theorem backward_iff_frames [Fintype A] [DecidableEq A] (rs : List (Clause A)) (fs : List A) (a : A) :
    demandChainerProves (program rs) fs.toFinset a = true ↔
      ∃ cs, Frames.exec (T := theory ground) (library ground rs fs) [[([],Sum.inr a)]] cs = some [] :=
  (demandChainerProves_true_iff _ _ _).trans ((finite_horn rs fs a).symm.trans
    ((derives_iff_consequence ground rs fs a).symm.trans (Frames.frames_iff _ _).symm))

/-- A unary relation symbol applied to the single clause variable. -/
private def atom (x p : Nat) := (p,x)
private def joinRule : Clause Nat := ([0,1],2)
private def joinNode (x : Nat) : Graph (theory atom) :=
  [(.applyRule (joinRule,x),[],[.hyp 0,.hyp 1,.hyp 2])]

/-- One firing cites the reusable schema and both facts. -/
example : checkGraph (T := theory atom) (library atom [joinRule] [(0,3),(1,3)]) (joinNode 3)
    (.node 0) ([],Sum.inr (2,3)) = true := by decide
/-- The two premises cannot receive different values for their shared variable. -/
example : checkGraph (T := theory atom) (library atom [joinRule] [(0,3),(1,4)]) (joinNode 3)
    (.node 0) ([],Sum.inr (2,3)) = false := by decide

end Mettapedia.Logic.TierZero.Scoped.Chaining
