module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceExecution

/-!
# Finite replay for selected indexed applications

Tickets carry the exact substitution, its field proofs and the caller scope.
The reader reconstructs the guards and ordered children from the cited
source position. The caller also checks the endpoints of a path. This
matters for an empty path, which cites no rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Execution

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation.Standard (Evidence)
open Hosting.Premises CallReturn
open ReturnReplay (Complete)

variable {n : Nat} (p : IndexedSource.Program) (Γ : Tower.Ctx n)

abbrev Offer := Ticket p (n := n)

def reader : ReturnReplay.Reader (direct p Γ) (Offer p (n := n)) where
  clause q t :=
    if q = t.citation.result then some (t.citation,execute p t.citation t.evidence)
    else none
  entered := by
    intro q t i b seen
    split at seen
    · rename_i same
      cases seen
      exact ⟨same,t.evidence,rfl⟩
    · contradiction
  test t := t.citation.verify Γ t.evidence
  checked := fun h => h
  sameRequest q r := decide (q = r)
  transport := by
    intro q r v same seen
    exact (of_decide_eq_true same).symm ▸ seen

theorem complete : Complete (reader p Γ) where
  localScopes := rfl
  names := by
    rintro q i b ⟨rfl,h,rfl⟩
    exact ⟨⟨i,h⟩,by simp [reader]⟩
  tests _ := fun h => h
  reflexive q := by simp [reader]

def source := PathConversion.reader observe (reader p Γ)

abbrev Record := PathPremises.Record (Query n) (PathConversion.Ticket (Query n) (Offer p (n := n)))

def check (q : Query n) (log : Record p (n := n)) := PathPremises.replay observe (source p Γ) q log

theorem check_iff (q : Query n) : (∃ log, check p Γ q log) ↔ Derives p Γ q :=
  (PathPremises.replay_iff observe _ (PathConversion.complete observe (reader p Γ)
    (complete p Γ)) q).trans (answer_iff p Γ q)

def accept (q : Query n) (h : Evidence n × Evidence n) (log : Record p (n := n)) :=
  q.verify p.entry Γ h && check p Γ q log

theorem accept_iff (q : Query n) :
    (∃ h log, accept p Γ q h log) ↔ q.Typed p.entry Γ ∧ Derives p Γ q := by
  simp only [accept,Bool.and_eq_true,exists_and_left,exists_and_right,
    Query.verify_iff,check_iff]

theorem step_iff (a b : Point n) :
    (∃ h log, accept p Γ (.step a b) h log) ↔ Changes p Γ (Derives p Γ) a b := by
  have typed : Derives p Γ (.step a b) → Query.Typed p.entry Γ (.step a b) := step_typed p Γ
  exact (accept_iff p Γ _).trans ((and_iff_right_of_imp typed).trans (unfold_at p Γ _))

def request (fuel : Nat) (c : Citation p n) : Option (Ticket p (n := n)) := do
  return ⟨c,← c.suggest Γ fuel⟩

/-- Values are supplied in the order of the declaration, oldest
first. The assignment reverses them once for the de Bruijn slots. -/
def atIndex (fuel : Nat) (k : Kind) (i : Fin (p.sites k).length) (xs : List (Expr n)) :
    Option (Ticket p (n := n)) :=
  if eq : xs.length = ((p.sites k).get i).clause.frame.slots.length then
    request p Γ fuel ⟨k,i,DependentFormation.assignment xs eq⟩
  else none

def named (fuel : Nat) (k : Kind) (name : String) (xs : List (Expr n)) :=
  (List.finRange (p.sites k).length).filterMap fun i =>
    if ((p.sites k).get i).written.name == name then atIndex p Γ fuel k i xs else none

theorem named_iff (fuel : Nat) (k : Kind) (name : String) (xs : List (Expr n))
    (t : Ticket p (n := n)) :
    t ∈ named p Γ fuel k name xs ↔
      ∃ i : Fin (p.sites k).length, ((p.sites k).get i).written.name = name ∧
        atIndex p Γ fuel k i xs = some t := by
  simp only [named,List.mem_filterMap,List.mem_finRange,true_and,beq_iff_eq]
  apply exists_congr
  intro i
  split <;> simp_all

theorem issued {fuel : Nat} {k : Kind} {i : Fin (p.sites k).length} {xs : List (Expr n)}
    {t : Ticket p (n := n)} (h : atIndex p Γ fuel k i xs = some t) :
    t.citation.kind = k ∧ t.citation.index.val = i.val ∧
    t.citation.Legal Γ ∧ t.citation.result.Typed p.entry Γ ∧
    ∀ q ∈ t.citation.children, q.Typed p.entry Γ := by
  unfold atIndex at h
  split at h
  · rename_i size
    let c : Citation p n := ⟨k,i,DependentFormation.assignment xs size⟩
    obtain ⟨e,good,same⟩ := Option.bind_eq_some_iff.mp
      (show (c.suggest Γ fuel).bind (fun a => some (Ticket.mk c a)) = some t from h)
    cases same
    have legal := c.suggested Γ good
    exact ⟨rfl,rfl,legal,c.result_typed Γ legal,c.children_typed Γ legal⟩
  · contradiction

variable {p Γ} {q : Query n} {rest : Record p (n := n)} {t : Ticket p (n := n)}

theorem cited (yes : check p Γ q (.enter (.inl (.inl t)) :: rest)) :
    q = t.citation.result ∧
      (p.written t.citation.kind)[t.citation.index.val]? = some t.citation.row.written := by
  obtain ⟨_,_,accepted⟩ := PathPremises.source_clause observe (source p Γ) yes
  simp only [source,PathConversion.reader,reader] at accepted
  split at accepted
  · exact ⟨by assumption,t.citation.source⟩
  · contradiction

theorem converted {u : PathConversion.Use (Query n)}
    (yes : check p Γ q (.enter (.inl (.inr (u,t))) :: rest)) :
    PathConversion.aligned observe q u ∧ u.center = t.citation.result ∧
      (p.written t.citation.kind)[t.citation.index.val]? = some t.citation.row.written := by
  obtain ⟨_,_,accepted⟩ := PathPremises.source_clause observe (source p Γ) yes
  simp only [source,PathConversion.reader,reader] at accepted
  split at accepted
  · split at accepted
    · exact ⟨by assumption,by assumption,t.citation.source⟩
    · contradiction
  · contradiction

/-- Each child proof uses its own call and return frame. The checker
rejects an incorrect arity, request, or ordering of the supplied logs. -/
def record (ticket : Ticket p (n := n)) (children : List (Query n × Record p (n := n))) :
    Record p (n := n) :=
  .enter (.inl (.inl ticket)) :: .test ::
    (children.flatMap fun (child,history) => .push child :: history ++ [.pop ()]) ++ [.yield ()]

#print axioms check_iff
#print axioms accept_iff
#print axioms step_iff
#print axioms issued
#print axioms cited
#print axioms converted

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Execution
