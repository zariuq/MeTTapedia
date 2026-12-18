module

public import Mettapedia.Validation.GSLT.MovementReceipt

/-!
# Reconstructing a native movement record

A path gives its ordered step sequents, including both endpoint types
of every step. The native path reader checks the full intermediate
points before the calls are emitted. A direct citation must have
exactly its own opened children in order. The final replay checks all
declarations, the requested sequent and the executable record.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MovementReceipt

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments
open LbnfDecode (Decode)
open Motion (Theory Query Record Ticket)

variable (T : Motion.Theory)

open Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
open DependentMovement (sourceProof call)

abbrev Block := Query T × Record T

def calls (children : List (Block T)) : Record T :=
  children.flatMap fun p => call T p.1 p.2

def connects (q : Query T) (ticket : Native.Ticket T) (ps : List (Block T)) : Bool :=
  (Native.issue T (q,ticket)).any fun s => decide (s.inputs = ps.map Prod.fst)

theorem connects_iff (q : Query T) (ticket : Native.Ticket T) (ps : List (Block T)) :
    connects T q ticket ps ↔
      ∃ site, Native.children T q ticket = some (site,ps.map Prod.fst) := by
  rw [connects,Option.any_eq_true]
  constructor
  · rintro ⟨s,read,order⟩
    unfold Native.issue at read
    split at read
    · contradiction
    · rename_i site qs exactAt
      cases read
      have same : qs = ps.map Prod.fst := of_decide_eq_true order
      exact ⟨site,same ▸ exactAt⟩
  · rintro ⟨site,read⟩
    let s : Native.Application T := ⟨q,ticket,site,ps.map Prod.fst,read⟩
    exact ⟨s,Native.issued T s,decide_eq_true rfl⟩

private theorem sequence (qs : List (Query T)) :
    Motion.Consequences.calls T (PathPremises.sequence qs) = some qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [PathPremises.sequence,Motion.Consequences.calls,ih]

def cite (q : Query T) (ticket : Ticket T) (children : List (Block T)) : Decode (Block T) :=
  if connects T q (.inl (.inl ticket)) children then
    .ok (q,sourceProof T ticket (calls T children))
  else .error "invalid citation or changed premise order"

/-- Matching the endpoints alone cannot license a citation. This check
recovers its permission, substitution checks, and exact ordered ports. -/
theorem cite_iff (q : Query T) (ticket : Ticket T) (children : List (Block T)) :
    (cite T q ticket children).isOk ↔
      let f := Motion.activate T ticket.citation
      PathPremises.path Motion.observe q = none ∧ Motion.permitted T ticket.citation ∧
        q = f.result ∧ replay T.entry f.obligations.checks ticket.evidence ∧
        f.obligations.children = children.map Prod.fst := by
  have yes : (cite T q ticket children).isOk ↔ connects T q (.inl (.inl ticket)) children := by
    unfold cite; split <;> simp_all [Except.isOk,Except.toBool]
  rw [yes,connects_iff]
  cases h : PathPremises.path Motion.observe q with
  | some _ => simp [Native.children,Native.reader,PathPremises.reader,h]
  | none =>
    by_cases valid : Motion.permitted T ticket.citation ∧
        q = (Motion.activate T ticket.citation).result
    · obtain ⟨allowed,rfl⟩ := valid
      cases checked : replay T.entry (Motion.activate T ticket.citation).obligations.checks
          ticket.evidence <;>
        simp [Native.children,Native.reader,PathPremises.reader,h,Motion.source,PathConversion.reader,
          Motion.reader,allowed,Motion.body,Motion.Consequences.calls,sequence,Packet.verify,checked]
    · simp only [Native.children,Native.reader,PathPremises.reader,h,Motion.source,
        PathConversion.reader,Motion.reader,ite_eq_right valid]
      simp only [Option.map_none,bind,Option.bind_none,reduceCtorEq,exists_false,
        true_and,false_iff]
      exact fun ⟨a,b,_⟩ => valid ⟨a,b⟩

def path (q : Query T) (steps : List (Block T)) : Decode (Block T) :=
  let link := steps.map Prod.fst
  if connects T q (.inr link) steps then
    let record : Record T := .enter (.inr link) :: calls T steps ++ [.yield ()]
    .ok (q,record)
  else .error "path endpoints or adjacent types disagree"

theorem path_iff (q : Query T) (steps : List (Block T)) :
    (path T q steps).isOk ↔ PathPremises.checks Motion.observe q (steps.map Prod.fst) := by
  have yes : (path T q steps).isOk ↔ connects T q (.inr (steps.map Prod.fst)) steps := by
    unfold path; dsimp only; split <;> simp_all [Except.isOk,Except.toBool]
  rw [yes,connects_iff]
  by_cases ok : PathPremises.checks Motion.observe q (steps.map Prod.fst) <;>
    simp [Native.children,Native.reader,PathPremises.reader,ok,sequence]

/-- One allowance is spent on each nested proof node. An empty path
still requires the native identity test at the displayed endpoints. -/
def descend : Nat → Atom → Decode (Block T)
  | 0,_ => throw "incomplete movement receipt"
  | n+1,.expression [.symbol "prove",sorts,x,.symbol op,y,witness] => do
    let (a,b) ← ends T sorts
    let (s,left) ← endpoint T a x
    let (t,right) ← endpoint T b y
    match op,witness with
    | "~>*",.expression (.symbol "witness" :: steps) =>
      path T ⟨0,.nil,[],.path left right⟩ (← steps.mapM (descend n))
    | "~>",_ =>
      let q : Query T := ⟨0,.nil,[],.step left right⟩
      let (ticket,children) ← rewrite T q s t y witness
      cite T q ticket (← children.mapM (descend n))
    | _,_ => throw "expected a step or finite path witness"
  | _,_ => throw "malformed computation"

mutual
def height : Atom → Nat
  | .expression xs => maxHeight xs + 1
  | _ => 1

def maxHeight : List Atom → Nat
  | [] => 0
  | x :: xs => max (height x) (maxHeight xs)
end

def movement (proof : Atom) := descend T (height proof) proof

structure Checked (q : Query T) where
  record : Record T
  evidence : Receipts (T.declarations ++ q.requirements)
  accepted : Motion.accept T q evidence record

def verify (q : Query T) (p : Block T) : Decode (Checked T q) := do
  unless p.1 = q do throw "the returned sequent differs from the request"
  let some h := propose T.entry (Motion.allowance T.entry) (T.declarations ++ q.requirements)
    | throw "no formation receipt for the declarations and request"
  if checked : Motion.accept T q h p.2 then return ⟨p.2,h,checked⟩
  else throw "the native movement machine rejected the receipt"

namespace Checked

variable {T} {q : Query T} (r : Checked T q)

include r in
theorem sound : T.Formed ∧ Motion.TypedDerives T q := by
  obtain ⟨formed,typed,proof⟩ := (Motion.accept_iff T q).mp ⟨_,_,r.accepted⟩
  exact ⟨formed,(Motion.typed_iff T q).mpr ⟨typed,proof⟩⟩

/-- The selected original occurrence and its substitution are retained
in a checked direct entry. -/
theorem occurrence {i : T.Index} {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)}
    {σ : Assignment (T.atIndex i).size n}
    {h : Receipts (Motion.activate T (.site i Γ hs σ)).obligations.checks}
    {tail : Record T} (atRoot : r.record = .enter (.inl (.inl ⟨.site i Γ hs σ,h⟩)) :: tail) :
    Motion.Used T q i Γ hs σ := by
  have seen := (Bool.and_eq_true_iff.mp r.accepted).2
  rw [atRoot] at seen
  exact Motion.source_position T seen

include r in
theorem returned (host : LanguageDef) (env : Engine.RelationEnv) :
    let G := Native.joint T host env
    ∃ tree, JudgmentCalls.returns G.layout (.claim q) tree :=
  ((Native.checked_iff T host env q).mp ⟨_,_,r.accepted⟩).2.2

end Checked

#print axioms connects_iff
#print axioms cite_iff
#print axioms path_iff
#print axioms Checked.sound
#print axioms Checked.occurrence
#print axioms Checked.returned

end Mettapedia.Validation.GSLT.MovementReceipt
