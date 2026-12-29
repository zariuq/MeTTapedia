module

import all Init.Prelude

public import Mettapedia.Data.List.BatchMap
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenSchemaMatching
public import Mettapedia.Languages.MeTTa.Relay.SignatureFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenTelescope
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity

/-!
# Named clients at a declaration interface

Slots introduced by declarations and ordinary binders are distinct.
Recover the original written client from its resolved syntax, then
relate checking the closed abstraction to checking at the signature.
The syntax here uses application spines, not external tuple spellings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InterfaceAbstraction

open Mettapedia.Languages.MeTTa.Relay.SignatureFormation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open ExecutableWrittenChecking (SourceContext Agreement)
open WrittenTelescope

variable {n m : Nat}

def primitive (c : DeclName) : Option DeclName :=
  if c = TowerNumbersModel.num then some `Nat
  else if c = TowerNumbersModel.zero then some `zero
  else if c = TowerNumbersModel.succ then some `succ
  else if c = NumbersWithIdentity.J then some `J
  else if c = TowerNumbersModel.numRec then some `IndG
  else none

theorem primitive_builtin {c k : DeclName} (h : builtin c = some k) :
    primitive k = some c := by
  unfold builtin at h
  split_ifs at h <;> (subst c; cases h)
  all_goals decide

abbrev Keys (n m : Nat) := Fin n → ATm Nat m

structure Inverts (env : Names n) (ρ : Ren m n) (keys : Keys n m) : Prop where
  localSlot : ∀ i, keys (ρ i) = .var i
  globalSlot : ∀ c i, env c = some i → keys i = .const c

def under (keys : Keys n m) : Keys (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => ATm.rename wk (keys i))

variable {env : Names n} {ρ : Ren m n} {keys : Keys n m}

theorem Inverts.lift (ok : Inverts env ρ keys) :
    Inverts (up env) (liftRen ρ) (under keys) where
  localSlot i := by
    refine Fin.cases rfl (fun j => ?_) i
    simp only [under, liftRen, Fin.cases_succ, ok.localSlot, ATm.rename]
    rfl
  globalSlot c i h := by
    simp only [up, Option.map_eq_some_iff] at h
    obtain ⟨j,found,rfl⟩ := h
    simp only [under, Fin.cases_succ, ok.globalSlot c j found, ATm.rename]

def restore : {n m : Nat} → Keys n m → ATm Tower.Head n → Option (ATm Nat m)
  | _, _, k, .var i => some (k i)
  | _, _, _, .const x => ATm.const <$> primitive x
  | _, _, _, .head (.sort (.const i)) => some (.head i)
  | _, _, _, .head _ => none
  | _, _, k, .pi a b => do return .pi (← restore k a) (← restore (under k) b)
  | _, _, k, .sigma a b => do return .sigma (← restore k a) (← restore (under k) b)
  | _, _, k, .id a x y => do return .id (← restore k a) (← restore k x) (← restore k y)
  | _, _, k, .lamBare t => do return .lamBare (← restore (under k) t)
  | _, _, k, .lamTyped a b => do return .lamTyped (← restore k a) (← restore (under k) b)
  | _, _, k, .pair x y => do return .pair (← restore k x) (← restore k y)
  | _, _, k, .app f x => do return .app (← restore k f) (← restore k x)
  | _, _, k, .fst x => do return .fst (← restore k x)
  | _, _, k, .snd x => do return .snd (← restore k x)
  | _, _, k, .refl x => do return .refl (← restore k x)

theorem restore_const (ok : Inverts env ρ keys) {c : DeclName} {u : Tm Tower.Head n}
    (found : resolve env c = some u) : restore keys (ATm.ofTm u) = some (.const c) := by
  unfold resolve at found
  split at found
  · rename_i k prim
    cases found
    simp [ATm.ofTm, restore, primitive_builtin prim]
  · obtain ⟨i, h, rfl⟩ := Option.map_eq_some_iff.mp found
    simp [ATm.ofTm, restore, ok.globalSlot c i h]

theorem restore_annotated (ok : Inverts env ρ keys) {t : ATm Nat m} {u : ATm Tower.Head n}
    (read : annotateNames env ρ t = some u) : restore keys u = some t := by
  induction t generalizing n with
  | var i =>
    simp [annotateNames] at read
    subst u
    simp [restore, ok.localSlot]
  | head i =>
    simp [annotateNames] at read
    subst u
    rfl
  | const c =>
    simp [annotateNames, Option.bind_eq_some_iff] at read
    obtain ⟨_, found, rfl⟩ := read
    exact restore_const ok found
  | pi _ _ l r | sigma _ _ l r | lamTyped _ _ l r =>
    simp [annotateNames, Option.bind_eq_some_iff] at read
    obtain ⟨_, a, _, b, rfl⟩ := read
    simp [restore, l ok a, r ok.lift b]
  | pair _ _ l r | app _ _ l r =>
    simp [annotateNames, Option.bind_eq_some_iff] at read
    obtain ⟨_, a, _, b, rfl⟩ := read
    simp [restore, l ok a, r ok b]
  | id _ _ _ l r s =>
    simp [annotateNames, Option.bind_eq_some_iff] at read
    obtain ⟨_, a, _, b, _, c, rfl⟩ := read
    simp [restore, l ok a, r ok b, s ok c]
  | lamBare _ ih =>
    simp [annotateNames, Option.bind_eq_some_iff] at read
    obtain ⟨_, a, rfl⟩ := read
    simp [restore, ih ok.lift a]
  | fst _ ih | snd _ ih | refl _ ih =>
    simp [annotateNames, Option.bind_eq_some_iff] at read
    obtain ⟨_, a, rfl⟩ := read
    simp [restore, ih ok a]

def Indexed (s : Frame) := ∃ k, Inverts s.names (Fin.elim0 : Ren 0 s.size) k

theorem empty_indexed : Indexed Frame.empty :=
  ⟨Fin.elim0, fun i => i.elim0, fun _ i => i.elim0⟩

variable {s t : Frame} {Q : Rules Tower.Head}

theorem Indexed.add (old : Indexed s) (name : DeclName) (T : Tm Tower.Head s.size) :
    Indexed (s.add name T) := by
  obtain ⟨k, ok⟩ := old
  refine ⟨Fin.cases (.const name) k, fun i => i.elim0, ?_⟩
  change ∀ c (i : Fin (s.size + 1)), push s.names name c = some i →
    Fin.cases (.const name) k i = ATm.const c
  intro c i atName
  by_cases same : c = name
  · subst c
    simp [push] at atName
    subst i
    rfl
  · simp only [push, ite_eq_right same, Option.map_eq_some_iff] at atName
    obtain ⟨j, h, rfl⟩ := atName
    exact ok.globalSlot c j h

theorem rows_indexed {u : Tower.Head} {count : Nat} {origin : Frame} {entries}
    (rows : Rows Q u count origin s entries t) (old : Indexed s) : Indexed t := by
  induction rows with
  | empty => exact old
  | next _ _ _ _ _ _ ih => exact ih (old.add _ _)

theorem library_indexed {items : List Item} (library : Library Q s items t)
    (old : Indexed s) : Indexed t := by
  induction library with
  | nil => exact old
  | @cons _ _ _ item _ step _ ih =>
    apply ih
    cases item with
    | definition =>
      cases step
      exact old.add _ _
    | family =>
      cases step with
      | intro _ _ _ _ _ _ rows => exact rows_indexed rows (old.add _ _)

/-- A single inverse works for all the clients of the final library.
In particular constants with the same type do not alias one another. -/
theorem recover_library {items : List Item} (ok : Library Q Frame.empty items s) :
    ∃ k : Keys s.size 0, ∀ {a t}, readSource s a = some t → restore k t = some a := by
  obtain ⟨k, inv⟩ := library_indexed ok empty_indexed
  exact ⟨k, fun {_ _} found => restore_annotated inv found⟩

theorem recover_unique {items : List Item} (ok : Library Q Frame.empty items s)
    {a b : ATm Nat 0} {z : ATm Tower.Head s.size}
    (l : readSource s a = some z) (r : readSource s b = some z) : a = b := by
  obtain ⟨_, recover⟩ := recover_library ok
  exact Option.some.inj ((recover l).symm.trans (recover r))

abbrev Closed := ATm Tower.Head 0

def close (s : Frame) (Γ : SourceContext Tower.Head s.size) (claim : Claim) :
    Option (Closed × Closed) := do
  let t ← readSource s claim.term
  let A ← readSource s claim.type
  return (abstractValue Γ t, abstractType Γ A)

theorem close_iff {S : Setting Tower.Head Nat} (facts : FormFacts S.R S.roles)
    {Γ : SourceContext Tower.Head s.size} (same : Γ.erase = s.context) (claim : Claim) :
    (∃ t A, close s Γ claim = some (t, A) ∧ Agreement S.R .nil t t A) ↔
      Γ.Formed S.R ∧ Supported S.R s claim := by
  constructor
  · rintro ⟨t, A, packed, checked⟩
    simp [close, Option.bind_eq_some_iff] at packed
    obtain ⟨v, h, T, j, rfl, rfl⟩ := packed
    obtain ⟨valid, ⟨u, hu, formed⟩, typed, _⟩ := (agreement_iff facts).mp checked
    rw [same] at formed typed
    exact ⟨valid, T, v, u, j, h, formed, hu, typed⟩
  · rintro ⟨valid, T, v, u, j, h, formed, hu, typed⟩
    rw [← same] at formed typed
    exact ⟨_, _, by simp [close, h, j],
      (agreement_iff facts).mpr ⟨valid, ⟨u, hu, formed⟩, AEqual.refl typed⟩⟩

theorem close_unique {items : List Item} (ok : Library Q Frame.empty items s)
    {Γ : SourceContext Tower.Head s.size} {a b : Claim} {z : Closed × Closed}
    (l : close s Γ a = some z) (r : close s Γ b = some z) : a = b := by
  obtain ⟨t, A⟩ := z
  simp [close, Option.bind_eq_some_iff] at l r
  obtain ⟨x, hx, X, hX, rfl, rfl⟩ := l
  obtain ⟨y, hy, Y, hY, p, q⟩ := r
  obtain rfl := value_injective Γ p
  obtain rfl := type_injective Γ q
  have t := recover_unique ok hx hy
  have ty := recover_unique ok hX hY
  exact congrArg₂ Claim.mk ty t

open NumbersWithIdentity

def checkPair (l : Levels) (fuel : Nat) (p : Closed × Closed) : Bool :=
  ExecutableWrittenChecking.acceptsSource (setting l)
    (facts l) (roots l) (heads l) (algebra l) (formed l)
    (ExecutableNumbersWithIdentity.choices l) (ExecutableNumbersWithIdentity.reducer l)
    fuel .nil p.1 p.2

/-- Check the actual resolved client by closing the interface. An
unresolved search is not a negative answer about the open judgment. -/
def accepts (l : Levels) (fuel : Nat) (s : Frame) (Γ : SourceContext Tower.Head s.size)
    (claim : Claim) : Bool :=
  match close s Γ claim with
  | none => false
  | some p => checkPair l fuel p

theorem accepts_sound {l : Levels} {fuel : Nat} {Γ : SourceContext Tower.Head s.size}
    {claim : Claim} (same : Γ.erase = s.context) (yes : accepts l fuel s Γ claim = true) :
    Γ.Formed (rules l) ∧ Supported (rules l) s claim := by
  apply (close_iff (S := setting l) (facts l) same claim).mp
  unfold accepts at yes
  split at yes
  · contradiction
  next p result =>
    obtain ⟨t, A⟩ := p
    unfold checkPair at yes
    obtain ⟨ctx, ty⟩ := ExecutableWrittenChecking.acceptsSource_formation
      _ _ _ _ _ _ _ _ yes
    have term := ExecutableWrittenChecking.acceptsSource_sound _ _ _ _ _ _ _ _ yes
    exact ⟨t, A, result, ctx, ty, AEqual.refl term⟩

/-- The selected frame can differ at each occurrence, even if the
closed questions coincide. Keep that frame with its recipient. -/
structure Request where
  frame : Frame
  context : SourceContext Tower.Head frame.size
  fits : context.erase = frame.context
  claim : Claim

abbrev Pair := Closed × Closed
abbrev Row := Request × Bool

def Request.prepare (r : Request) : Except Row Pair :=
  match close r.frame r.context r.claim with
  | none => .error (r, false)
  | some p => .ok p

def batch (l : Levels) (fuel : Nat) (rs : List Request) : List Row × List Pair :=
  List.BatchMap.run Request.prepare (fun _ => checkPair l fuel) Prod.mk rs (fun _ => none)

theorem batch_exact (l : Levels) (fuel : Nat) (rs : List Request) :
    (batch l fuel rs).1 =
      rs.map (fun r => (r, accepts l fuel r.frame r.context r.claim)) := by
  unfold batch
  rw [List.BatchMap.by_key]
  apply List.map_eq_map_iff.mpr
  intro r _
  simp only [List.BatchMap.independent, Request.prepare, accepts]
  cases close r.frame r.context r.claim <;> rfl

theorem batch_sound {l : Levels} {fuel : Nat} {rs : List Request} {r : Request}
    (yes : (r, true) ∈ (batch l fuel rs).1) :
    r ∈ rs ∧ r.context.Formed (rules l) ∧ Supported (rules l) r.frame r.claim := by
  rw [batch_exact] at yes
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp yes
  obtain ⟨rfl, accepted⟩ := Prod.mk.inj eq
  exact ⟨hq, accepts_sound q.fits accepted⟩

theorem batch_calls (l : Levels) (fuel : Nat) (rs : List Request) :
    let calls := (batch l fuel rs).2
    calls.Nodup ∧ ∀ p, p ∈ calls ↔ ∃ r ∈ rs, close r.frame r.context r.claim = some p := by
  have law (r : Request) (p : Pair) :
      r.prepare = .ok p ↔ close r.frame r.context r.claim = some p := by
    unfold Request.prepare
    cases close r.frame r.context r.claim <;> simp
  simpa only [batch, law, true_and] using
    List.BatchMap.calls_exact Request.prepare (fun _ => checkPair l fuel) Prod.mk rs (fun _ => none)

namespace Controls

def request (slot used : DeclName) : Request :=
  ⟨Frame.empty.add slot (.const TowerNumbersModel.num),
   .snoc .nil (.const TowerNumbersModel.num), rfl, ⟨.const `Nat, .const used⟩⟩

def clients : List Request :=
  [request `left `left, request `left `right, request `right `zero,
   request `left `Nat, request `right `right, request `right `Nat]

def results : List Bool × Nat :=
  let rows := batch ⟨.const 0, .const 1, .const 2⟩ 64 clients
  (rows.1.map Prod.snd, rows.2.length)

/-- Two names for the same slot shape, a missing name, a closed numeral
and a repeated ill-typed claim. Only the missing name has no key. -/
theorem distinct_recipients : results = ([true, false, true, false, true, false], 3) := by
  decide +kernel

end Controls

end Mettapedia.Languages.MeTTa.Relay.InterfaceAbstraction
