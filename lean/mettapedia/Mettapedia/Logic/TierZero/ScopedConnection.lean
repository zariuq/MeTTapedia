module

public import Mettapedia.Logic.TierZero.ScopedFrames
public import Mettapedia.Logic.LP.PropositionalConnectionCore

/-! # Branch-local connection proofs and the independent agenda calculus

Each scoped judgment closes a literal against its own ancestor path. Reduction
cites a complementary ancestor, and extension chooses a matrix clause and adds
the current literal to the path of each new child. The equivalence holds for
arbitrary agendas, so an extension may run in the presence of unrelated siblings.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Connection
open Mettapedia.Logic.LP
open Mettapedia.Logic.TierZero

variable {α : Type} [DecidableEq α]

abbrev theory (matrix : ConnCNF α) : Theory where
  Decl := Lit α
  J := Lit α
  Rule := Lit α × ConnClause α
  lookupLocal path i := path[i]?.map Lit.complement
  instanceAt _ rule :=
    let (lit,clause) := rule
    if clause ∈ matrix ∧ lit.complement ∈ clause then
      some ((clause.erase lit.complement).map (fun q => ([lit],q)),lit)
    else none

private theorem closeList (matrix : ConnCNF α) (qs path : ConnClause α) (rest : ConnAgenda α)
    (close : ∀ q ∈ qs, ∀ k, AgendaConnDerivable matrix k → AgendaConnDerivable matrix (⟨q,path⟩ :: k))
    (tail : AgendaConnDerivable matrix rest) :
    AgendaConnDerivable matrix (connectionGoals qs path ++ rest) := by
  induction qs with
  | nil => exact tail
  | cons q qs ih =>
    exact close q (by simp) _ (ih (fun x mem => close x (List.mem_cons_of_mem _ mem)))

theorem discharge {matrix : ConnCNF α} {s : Sequent (theory matrix)} (d : Derives (theory matrix) [] s) :
    ∀ k, AgendaConnDerivable matrix k → AgendaConnDerivable matrix (⟨s.2,s.1⟩ :: k) := by
  induction d with
  | imported mem => cases mem
  | @localAt path i lit found =>
    cases get : path[i]? with
    | none => simp [theory,get] at found
    | some ancestor =>
      simp [theory,get] at found
      subst lit
      exact fun k tail => .reduce _ _ _ (by simpa using List.mem_of_getElem? get) tail
  | @applyRule path rule ps lit hit _ ih =>
    obtain ⟨selected,clause⟩ := rule
    by_cases valid : clause ∈ matrix ∧ selected.complement ∈ clause
    · simp [theory,valid] at hit
      obtain ⟨rfl,rfl⟩ := hit
      intro k tail
      exact .extend _ _ _ _ valid.1 valid.2
        (closeList matrix _ _ k (fun q mem => ih ([selected],q) (List.mem_map.mpr ⟨q,mem,rfl⟩)) tail)
    · simp [theory,valid] at hit

theorem of_agenda {matrix : ConnCNF α} {agenda : ConnAgenda α} (d : AgendaConnDerivable matrix agenda) :
    ∀ g ∈ agenda, Derives (theory matrix) [] (g.path,g.literal) := by
  induction d with
  | done => simp
  | reduce lit rest path complementary _ ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | m
    · obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp complementary
      exact .localAt (i := i) (by simp [theory,get])
    · exact ih g m
  | extend lit rest path clause member complementary _ ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | m
    · refine .applyRule (r := (lit,clause))
        (ps := (clause.erase lit.complement).map (fun q => ([lit],q)))
        (by simp [theory,member,complementary]) ?_
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ih ⟨q,lit :: path⟩ (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
    · exact ih g (List.mem_append_right _ m)

theorem agenda_iff (matrix : ConnCNF α) (agenda : ConnAgenda α) :
    AgendaConnDerivable matrix agenda ↔ ∀ g ∈ agenda, Derives (theory matrix) [] (g.path,g.literal) := by
  refine ⟨of_agenda,?_⟩
  intro valid
  induction agenda with
  | nil => exact .done
  | cons g rest ih =>
    exact discharge (valid g (by simp)) rest (ih (fun x mem => valid x (List.mem_cons_of_mem _ mem)))

theorem replay_iff_dags (matrix : ConnCNF α) (agenda : ConnAgenda α) :
    (∃ trace, replayAgenda matrix agenda trace = true) ↔
      ∀ g ∈ agenda, ∃ dag root, checkGraph (T := theory matrix) [] dag root (g.path,g.literal) = true := by
  constructor
  · rintro ⟨trace,h⟩ g m
    exact (graph_iff _ _).mpr (of_agenda (agendaDerivable_of_replay_true _ _ _ h).toConnDerivable g m)
  · intro h
    obtain ⟨trace,proof⟩ := ((agenda_iff matrix agenda).mpr
      (fun g m => (graph_iff (T := theory matrix) [] _).mp (h g m))).exists_trace
    exact ⟨trace,replayAgenda_true_of_derivable proof⟩

/-- Two sibling roots may have distinct paths even when they request the same literal. -/
example : checkGraph (T := theory ([] : ConnCNF Nat)) []
    [(.localAt 0,[.neg 0],[])] (.node 0) ([.neg 0],.pos 0) = true := by decide
example : checkGraph (T := theory ([] : ConnCNF Nat)) []
    [(.localAt 0,[.neg 0],[])] (.node 0) ([],.pos 0) = false := by decide

end Mettapedia.Logic.TierZero.Scoped.Connection
