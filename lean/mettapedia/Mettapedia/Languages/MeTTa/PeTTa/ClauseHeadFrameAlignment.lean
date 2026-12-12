module

public import Mettapedia.Logic.LP.VariantObservationWord
public import Mettapedia.Util.IncrementalNameWords
public import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadComparison

/-! # Comparing original head evidence in independently allocated frames
Call tickets and logical variable names have different identity spaces.
Retain one finite correspondence for each across the observed word.
The allocation floor itself is not a variable; only actually opened
coordinates are observed. Capture the literal world observation separately
from any terms in it whose private variables may have different names. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameAlignment
open Mettapedia.Logic.LP
open Mettapedia.Util.IncrementalNameAlignment
open UnificationRenaming (rename)
open IntrinsicTypeFacts (TypeTerm signature)
open MainlineClauseExecution (support matchingHead)
open MainlineBodyPlanning (Clause)
open ClauseHeadEvidence (Site Event)
open VariantObservationWord (Item Related)
variable {C G Eta : Type}

structure Cut (C : Type) where
  rigid : C
  terms : List TypeTerm

structure Invocation where
  ancestors : List Nat
  ticket : Nat
  head : TypeTerm
  args : List TypeTerm
  retained : List TypeTerm
  destination : Option TypeTerm := none

def Invocation.observed (c : Invocation) := c.args ++ c.destination.toList ++ c.retained

structure Packet (C : Type) where
  lineage : List Nat
  terms : Item signature (Nat × Site × C)

/-- A redo/next/fault/pause does not carry the success environment from a
previous answer. Unknown source clauses, missing projections and malformed
payloads decline before comparison. -/
def packet (lookup : Nat → Option (Clause G Eta)) (call : Invocation) (e : Event (Cut C)) : Option (Packet C) := do
  let c ← lookup e.slot
  if !matchingHead call.head call.args.length c then none else
    let locals := support c
    let open_ := locals.map (rename (e.firstName + ·))
    let fixed := [[call.head],call.args,call.destination.toList,call.retained,open_,e.cut.terms]
    let bind := match e.site with
      | .beforeBody | .goal _ .call | .goal _ .yield => true
      | _ => false
    match e.site with
    | .goal j _ => guard (j < c.head.prefixGoals.length)
    | .beforeBody => pure ()
    let fields ← match bind,e.projection with
      | false,none => some fixed
      | true,some (inputs,ts) => if inputs.length = call.observed.length ∧ ts.length = locals.length then
          some (fixed ++ [inputs,ts]) else none
      | _,_ => none
    return ⟨call.ancestors ++ [call.ticket],⟨(e.slot,e.site,e.cut.rigid),fields⟩⟩

structure State where
  vars : Table Nat
  calls : Table Nat

def initial : State := ⟨empty,empty⟩

structure Known (s : State) (vars calls : Links Nat) : Prop where
  terms : Represents s.vars vars
  tickets : Represents s.calls calls

theorem initial_known : Known initial [] [] := ⟨Mettapedia.Util.IncrementalNameAlignment.initial,Mettapedia.Util.IncrementalNameAlignment.initial⟩

/-- Seed with the identities already shared by the callers. In particular
a private name inherited from a parent may already have a nonidentity
correspondence. Never treat a raw reused frame slot as a stable ticket. -/
def seed (vars calls : Links Nat) : Option State := do
  let v ← extend empty vars
  let c ← extend empty calls
  return ⟨v,c⟩

theorem seed_known {vars calls : Links Nat} {s : State} (h : seed vars calls = some s) : Known s vars calls := by
  cases v : extend empty vars <;> cases c : extend empty calls <;> simp [seed,v,c] at h
  subst s
  exact ⟨by simpa using extend_sound Mettapedia.Util.IncrementalNameAlignment.initial vars v,
    by simpa using extend_sound Mettapedia.Util.IncrementalNameAlignment.initial calls c⟩

def same (v k : Equiv.Perm Nat) (a b : Packet C) : Prop :=
  Related v a.terms b.terms ∧ a.lineage.map k = b.lineage

def scan [DecidableEq C] (s : State) (xs ys : List (Packet C)) : Option State := do
  let v ← VariantObservationWord.scan s.vars (xs.map Packet.terms) (ys.map Packet.terms)
  let pairs ← groupLinks (xs.map Packet.lineage) (ys.map Packet.lineage)
  (extend s.calls pairs).map (fun k => ⟨v,k⟩)

private theorem tracks (v k : Equiv.Perm Nat) (xs ys : List (Packet C)) :
    (List.Forall₂ (Related v) (xs.map Packet.terms) (ys.map Packet.terms) ∧
      (xs.map Packet.lineage).map (List.map k) = ys.map Packet.lineage) ↔ List.Forall₂ (same v k) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys => simp only [List.map_cons,List.forall₂_cons,List.cons.injEq,same]
                   rw [← ih]; tauto

/-- Exact for the observed word, not a certificate that either search
has exhausted its alternatives. The same two permutations cover all
nested calls, all retries and everything retained from the preceding word. -/
theorem scan_iff [DecidableEq C] {s : State} {vs cs : Links Nat} (old : Known s vs cs)
    (xs ys : List (Packet C)) :
    (scan s xs ys).isSome = true ↔ ∃ v k : Equiv.Perm Nat,
      Obeys v vs ∧ Obeys k cs ∧ List.Forall₂ (same v k) xs ys := by
  constructor
  · intro yes
    cases t : VariantObservationWord.scan s.vars (xs.map Packet.terms) (ys.map Packet.terms) <;>
      cases g : groupLinks (xs.map Packet.lineage) (ys.map Packet.lineage) <;> simp [scan,t,g] at yes
    obtain ⟨v,prev,vword⟩ := (VariantObservationWord.accepts (σ:=signature) old.terms ..).mp (Option.isSome_iff_exists.mpr ⟨_,t⟩)
    obtain ⟨k,prior,kword⟩ := (exact_extension old.tickets _).mp yes
    exact ⟨v,k,prev,prior,(tracks ..).mp ⟨vword,(group_forces g k).mp kword⟩⟩
  · rintro ⟨v,k,prev,prior,agree⟩
    obtain ⟨vword,kword⟩ := (tracks ..).mpr agree
    obtain ⟨t,tok⟩ := Option.isSome_iff_exists.mp ((VariantObservationWord.accepts (σ:=signature) old.terms ..).mpr ⟨v,prev,vword⟩)
    have g := group_collects k (xs.map Packet.lineage)
    rw [kword] at g
    obtain ⟨links,required⟩ := Option.isSome_iff_exists.mp g
    have yes := extend_complete old.tickets links k prior ((group_forces required k).mpr kword)
    simpa [scan,tok,required] using yes

/-- The state returned by checking a prefix is precisely the constraint
that later matches must satisfy. The proof-only delta need not be logged. -/
theorem next_known [DecidableEq C] {s s' : State} {vs cs : Links Nat} (old : Known s vs cs)
    (xs ys : List (Packet C)) (ok : scan s xs ys = some s') :
    ∃ dv dc, Known s' (dv++vs) (dc++cs) ∧ ∀ v k : Equiv.Perm Nat,
      (Obeys v dv ∧ Obeys k dc) ↔ List.Forall₂ (same v k) xs ys := by
  cases t : VariantObservationWord.scan s.vars (xs.map Packet.terms) (ys.map Packet.terms) <;>
    cases g : groupLinks (xs.map Packet.lineage) (ys.map Packet.lineage) <;> simp [scan,t,g] at ok
  rename_i vt links
  cases h : extend s.calls links <;> simp [h] at ok
  subst s'
  obtain ⟨dv,newV,ev⟩ := VariantObservationWord.history old.terms _ _ t
  refine ⟨dv,links,⟨newV,extend_sound old.tickets _ h⟩,fun v k => ?_⟩
  rw [ev,group_forces g]
  exact tracks ..

private theorem separate {A : Type} (R : A → A → Prop) (xs ys us ws : List A) (len : xs.length = ys.length) :
    List.Forall₂ R (xs++us) (ys++ws) ↔ List.Forall₂ R xs ys ∧ List.Forall₂ R us ws := by
  induction xs generalizing ys with
  | nil => obtain rfl := List.length_eq_zero_iff.mp len.symm; simp
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      simp only [List.cons_append,List.forall₂_cons]
      rw [ih ys (Nat.succ.inj len)]
      tauto

/-- After a successful prefix, retaining the two tables gives exactly
the verdict of replaying the complete word, without retaining its packets. -/
theorem resumed [DecidableEq C] {s next : State} {vs cs : Links Nat} (old : Known s vs cs)
    (xs ys us ws : List (Packet C)) (ok : scan s xs ys = some next) :
    (scan next us ws).isSome = (scan s (xs++us) (ys++ws)).isSome := by
  obtain ⟨dv,dc,mid,matched⟩ := next_known old xs ys ok
  obtain ⟨v,k,_,_,rel⟩ := (scan_iff old xs ys).mp (Option.isSome_iff_exists.mpr ⟨_,ok⟩)
  apply Bool.eq_iff_iff.mpr
  rw [scan_iff mid,scan_iff old]
  apply exists_congr
  intro p
  apply exists_congr
  intro q
  rw [obey_append,obey_append,separate _ _ _ _ _ rel.length_eq,← matched]
  tauto

inductive Result where
  | accepted (state : State) | mismatch | unchecked

/-- Only use mismatch for two present observations. Lack of a source
mark or of a snapshot lookup must never be scored as agreement. -/
def observe [DecidableEq C] (s : State) (x y : Option (Packet C)) : Result :=
  match x,y with
  | some a,some b => match scan s [a] [b] with
    | some next => .accepted next | none => .mismatch
  | _,_ => .unchecked

end Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameAlignment

