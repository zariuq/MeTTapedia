module

import all Init.Prelude
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Equiv.Basic
public import TCalcSpec.Sets
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.ProductiveScopedCalls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.FreshCallClosure

/-!
# Table keys for opened calls

An opened call includes the names of its active binders, from innermost to
outermost. A table key uses those positions while preserving ambient names,
the complete ordered assumption context, and all de Bruijn indices inside
terms. A caller opens a stored reply using its own names at those positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedTableKeys

open TCalcSpec (Term)
open ProductiveScopedCalls (Request groundAt groundFields groundRequest)
open Mettapedia.GSLT.Compilation.Hosting.Premises

local instance : DecidableEq Term := fun a b =>
  if h : a.beq b = true then isTrue ((TCalcSpec.HigherOrder.termBeq_iff a b).mp h)
  else isFalse (fun e => h ((TCalcSpec.HigherOrder.termBeq_iff a b).mpr e))

structure Scope where
  ambient : Nat
  opened : List Nat

def Scope.ofRequest (ambient : Nat) (q : Request) : Scope := ⟨ambient, q.opened⟩

def Scope.width (s : Scope) : Nat := s.ambient + s.opened.length

def Scope.valid (s : Scope) : Bool :=
  decide s.opened.Nodup && s.opened.all (fun n => decide (s.ambient ≤ n))

def Scope.Admitted (s : Scope) : Prop :=
  s.opened.Nodup ∧ ∀ n ∈ s.opened, s.ambient ≤ n

theorem Scope.valid_iff (s : Scope) : s.valid = true ↔ s.Admitted := by
  simp [Scope.valid, Scope.Admitted, List.all_eq_true]

def Scope.visible (s : Scope) (n : Nat) : Prop := n < s.ambient ∨ n ∈ s.opened

private theorem findOwner {s : Scope} {n : Nat} (h : n ∈ s.opened) :
    ∃ i, s.opened.idxOf? n = some i := by
  cases found : s.opened.idxOf? n with
  | none => exact ((List.idxOf?_eq_none_iff.mp found) h).elim
  | some i => exact ⟨i, rfl⟩

def Scope.closeName (s : Scope) (n : Nat) : Nat :=
  if n < s.ambient then n else (s.opened.idxOf? n).elim n (s.ambient + ·)

def Scope.openName (s : Scope) (n : Nat) : Nat :=
  if n < s.ambient then n else s.opened[n - s.ambient]?.getD n

/-- Follow the same lexical owner into another opening of the scope. -/
def Scope.follow (source target : Scope) (n : Nat) : Nat :=
  if n < source.ambient then n
  else ((source.opened.idxOf? n).bind (fun i => target.opened[i]?)).getD n

private theorem Scope.close_bound {s : Scope} {n : Nat} (h : s.visible n) :
    s.closeName n < s.width := by
  by_cases ambient : n < s.ambient
  · simp only [Scope.closeName, ite_eq_left ambient, Scope.width]
    omega
  · obtain ⟨i, found⟩ := findOwner (h.resolve_left ambient)
    obtain ⟨bound, _, _⟩ := List.idxOf?_eq_some_iff.mp found
    simp only [Scope.closeName, ite_eq_right ambient, found, Option.elim, Scope.width]
    omega

private theorem Scope.open_visible {s : Scope} {n : Nat} (h : n < s.width) :
    s.visible (s.openName n) := by
  by_cases ambient : n < s.ambient
  · exact Or.inl (by simp [Scope.openName, ambient])
  · have bound : n - s.ambient < s.opened.length := by unfold Scope.width at h; omega
    exact Or.inr (by simp [Scope.openName, ambient, List.getElem?_eq_getElem bound])

private theorem Scope.open_close {s : Scope} {n : Nat} (h : s.visible n) :
    s.openName (s.closeName n) = n := by
  by_cases ambient : n < s.ambient
  · simp [Scope.openName, Scope.closeName, ambient]
  · obtain ⟨i, found⟩ := findOwner (h.resolve_left ambient)
    obtain ⟨bound, owner, _⟩ := List.idxOf?_eq_some_iff.mp found
    have outside : ¬ s.ambient + i < s.ambient := by omega
    simpa [Scope.openName, Scope.closeName, ambient, outside, found, List.getElem?_eq_getElem bound] using owner

private theorem Scope.close_open {s : Scope} {n : Nat} (sane : s.Admitted) (h : n < s.width) :
    s.closeName (s.openName n) = n := by
  by_cases ambient : n < s.ambient
  · simp [Scope.openName, Scope.closeName, ambient]
  · let i := n - s.ambient
    have bound : i < s.opened.length := by unfold Scope.width at h; dsimp [i]; omega
    have member : s.opened[i] ∈ s.opened := List.getElem_mem bound
    have outside := Nat.not_lt_of_ge (sane.2 _ member)
    have found : s.opened.idxOf? s.opened[i] = some i :=
      List.idxOf?_eq_some_iff.mpr ⟨bound, rfl, fun j earlier equal =>
        (Nat.ne_of_lt earlier) (sane.1.getElem_inj_iff.mp equal)⟩
    have split : s.ambient + i = n := by dsimp [i]; omega
    have opened : s.openName n = s.opened[i] := by
      simp only [Scope.openName, ite_eq_right ambient]
      change s.opened[i]?.getD n = s.opened[i]
      simp [List.getElem?_eq_getElem bound]
    rw [opened]
    simpa [Scope.closeName, outside, found] using split

private theorem Scope.open_close_eq_follow {source target : Scope} {n : Nat}
    (same : source.ambient = target.ambient) (length : source.opened.length = target.opened.length)
    (h : source.visible n) :
    target.openName (source.closeName n) = source.follow target n := by
  by_cases ambient : n < source.ambient
  · simp [Scope.closeName, Scope.openName, Scope.follow, ambient, ← same]
  · obtain ⟨i, found⟩ := findOwner (h.resolve_left ambient)
    obtain ⟨bound, _, _⟩ := List.idxOf?_eq_some_iff.mp found
    have targetBound : i < target.opened.length := length ▸ bound
    have outside : ¬ source.ambient + i < source.ambient := by omega
    simp [Scope.closeName, Scope.openName, Scope.follow, ambient, outside, found, ← same,
      List.getElem?_eq_getElem targetBound]

/-- Match two lists of distinct owners by position and fix every name outside
their union. Each step moves the first owner, then fixes it while matching the tail. -/
private theorem permuteOpened : ∀ (source target : List Nat),
    source.Nodup → target.Nodup → source.length = target.length →
    ∃ ρ : Nat ≃ Nat, source.map ρ = target ∧ ∀ n, n ∉ source → n ∉ target → ρ n = n
  | [], [], _, _, _ => ⟨Equiv.refl Nat, rfl, fun _ _ _ => rfl⟩
  | [], _ :: _, _, _, length => by simp at length
  | _ :: _, [], _, _, length => by simp at length
  | x :: xs, y :: ys, sourceOK, targetOK, length => by
      obtain ⟨freshX, tailX⟩ := List.nodup_cons.mp sourceOK
      obtain ⟨freshY, tailY⟩ := List.nodup_cons.mp targetOK
      let step := Equiv.swap x y
      have moved : step x = y := Equiv.swap_apply_left _ _
      have sameLength : (xs.map step).length = ys.length := by simpa using length
      obtain ⟨after, arranged, fixes⟩ :=
        permuteOpened (xs.map step) ys (List.Nodup.map step.injective tailX) tailY sameLength
      have headOutside : y ∉ xs.map step := by
        intro member
        obtain ⟨name, before, atHead⟩ := List.mem_map.mp member
        have same := step.injective (atHead.trans moved.symm)
        exact freshX (same ▸ before)
      have headFixed := fixes y headOutside freshY
      refine ⟨step.trans after, ?_, ?_⟩
      · change (x :: xs).map (⇑after ∘ ⇑step) = y :: ys
        rw [← List.map_map]
        simp only [List.map_cons, moved, headFixed, arranged]
      · intro n outsideSource outsideTarget
        have stayed : step n = n := Equiv.swap_apply_of_ne_of_ne
          (fun same => outsideSource (same ▸ List.mem_cons_self))
          (fun same => outsideTarget (same ▸ List.mem_cons_self))
        rw [Equiv.trans_apply, stayed]
        apply fixes
        · intro member
          obtain ⟨name, before, equal⟩ := List.mem_map.mp member
          have same := step.injective (equal.trans stayed.symm)
          exact outsideSource (List.mem_cons_of_mem _ (same ▸ before))
        · exact fun member => outsideTarget (List.mem_cons_of_mem _ member)
termination_by source => source.length

private theorem Scope.follow_eq_perm {source target : Scope} {ρ : Nat ≃ Nat}
    (fixes : ∀ n < source.ambient, ρ n = n) (opens : source.opened.map ρ = target.opened)
    {n : Nat} (visible : source.visible n) : source.follow target n = ρ n := by
  by_cases ambient : n < source.ambient
  · simp [Scope.follow, ambient, fixes n ambient]
  · obtain ⟨i, found⟩ := findOwner (visible.resolve_left ambient)
    obtain ⟨within, owner, _⟩ := List.idxOf?_eq_some_iff.mp found
    have targetOwner : target.opened[i]? = some (ρ n) := by
      rw [← opens, List.getElem?_map, List.getElem?_eq_getElem within, owner]
      rfl
    simp [Scope.follow, ambient, found, targetOwner]

mutual

def mapNames (ρ : Nat → Nat) : Term → Term
  | .name n => .name (ρ n)
  | .lam b => .lam (mapNames ρ b)
  | .app h fields => .app h (mapFields ρ fields)
  | t => t

def mapFields (ρ : Nat → Nat) : List Term → List Term
  | [] => []
  | t :: ts => mapNames ρ t :: mapFields ρ ts

end

private theorem visible_iff {s : Scope} {n : Nat} :
    (decide (n < s.ambient) || s.opened.contains n) = true ↔ s.visible n := by
  simp [Scope.visible]

mutual

private theorem mapNames_ground {source target : Scope} {ρ : Nat → Nat}
    (visible : ∀ n, source.visible n → target.visible (ρ n)) (depth : Nat) :
    ∀ t, groundAt source.ambient source.opened depth t = true →
      groundAt target.ambient target.opened depth (mapNames ρ t) = true
  | .name n, h => visible_iff.mpr (visible n (visible_iff.mp h))
  | .lam b, h => mapNames_ground visible (depth + 1) b h
  | .app _ fields, h => mapFields_ground visible depth fields h
  | .code _, h | .str _, h | .bvar _, h | .var _, h | .loc _, h | .fresh _, h => h

private theorem mapFields_ground {source target : Scope} {ρ : Nat → Nat}
    (visible : ∀ n, source.visible n → target.visible (ρ n)) (depth : Nat) :
    ∀ ts, groundFields source.ambient source.opened depth ts = true →
      groundFields target.ambient target.opened depth (mapFields ρ ts) = true
  | [], h => h
  | t :: ts, h => by
      have fields := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr
        ⟨mapNames_ground visible depth t fields.1, mapFields_ground visible depth ts fields.2⟩

end

mutual

private theorem mapNames_congr {s : Scope} {ρ τ : Nat → Nat}
    (eq : ∀ n, s.visible n → ρ n = τ n) (depth : Nat) :
    ∀ t, groundAt s.ambient s.opened depth t = true → mapNames ρ t = mapNames τ t
  | .name n, h => congrArg Term.name (eq n (visible_iff.mp h))
  | .lam b, h => congrArg Term.lam (mapNames_congr eq (depth + 1) b h)
  | .app name fields, h => congrArg (Term.app name) (mapFields_congr eq depth fields h)
  | .code _, _ | .str _, _ | .bvar _, _ | .var _, _ | .loc _, _ | .fresh _, _ => rfl

private theorem mapFields_congr {s : Scope} {ρ τ : Nat → Nat}
    (eq : ∀ n, s.visible n → ρ n = τ n) (depth : Nat) :
    ∀ ts, groundFields s.ambient s.opened depth ts = true → mapFields ρ ts = mapFields τ ts
  | [], _ => rfl
  | t :: ts, h => by
      have fields := Bool.and_eq_true_iff.mp h
      simp only [mapFields, mapNames_congr eq depth t fields.1, mapFields_congr eq depth ts fields.2]

end

mutual

private theorem mapNames_comp (ρ τ : Nat → Nat) : ∀ t,
    mapNames τ (mapNames ρ t) = mapNames (fun n => τ (ρ n)) t
  | .lam b => congrArg Term.lam (mapNames_comp ρ τ b)
  | .app h fields => congrArg (Term.app h) (mapFields_comp ρ τ fields)
  | .name _ | .code _ | .str _ | .bvar _ | .var _ | .loc _ | .fresh _ => rfl

private theorem mapFields_comp (ρ τ : Nat → Nat) : ∀ fields,
    mapFields τ (mapFields ρ fields) = mapFields (fun n => τ (ρ n)) fields
  | [] => rfl
  | t :: ts => by simp only [mapFields, mapNames_comp ρ τ t, mapFields_comp ρ τ ts]

end

mutual

private theorem mapNames_id : ∀ t, mapNames id t = t
  | .lam b => congrArg Term.lam (mapNames_id b)
  | .app h fields => congrArg (Term.app h) (mapFields_id fields)
  | .name _ | .code _ | .str _ | .bvar _ | .var _ | .loc _ | .fresh _ => rfl

private theorem mapFields_id : ∀ fields, mapFields id fields = fields
  | [] => rfl
  | t :: ts => by simp only [mapFields, mapNames_id t, mapFields_id ts]

end

def mapAssumption (ρ : Nat → Nat) : Nat × ScopedCalls.Judgment → Nat × ScopedCalls.Judgment
  | (family, relation, input, output) => (family, relation, mapNames ρ input, mapNames ρ output)

def mapCall (ρ : Nat → Nat) (q : ScopedCalls.Request) : ScopedCalls.Request :=
  (q.1.map (mapAssumption ρ), q.2.1, mapNames ρ q.2.2)

private theorem mapCall_comp (ρ τ : Nat → Nat) (q : ScopedCalls.Request) :
    mapCall τ (mapCall ρ q) = mapCall (fun n => τ (ρ n)) q := by
  simp only [mapCall, List.map_map, mapNames_comp, Prod.mk.injEq, and_true]
  apply List.map_congr_left
  rintro ⟨family, relation, input, output⟩ _
  simp [mapAssumption, mapNames_comp]

private theorem mapCall_id (q : ScopedCalls.Request) : mapCall id q = q := by
  have : q.1.map (mapAssumption id) = q.1 := by
    conv => rhs; rw [← List.map_id q.1]
    apply List.map_congr_left
    rintro ⟨family, relation, input, output⟩ _
    simp [mapAssumption, mapNames_id]
  simp [mapCall, this, mapNames_id]

private theorem mapCall_congr {s : Scope} {q : ScopedCalls.Request} {ρ τ : Nat → Nat}
    (eq : ∀ n, s.visible n → ρ n = τ n)
    (h : groundRequest s.ambient ⟨s.opened, q⟩ = true) : mapCall ρ q = mapCall τ q := by
  simp only [groundRequest, Bool.and_eq_true, List.all_eq_true] at h
  simp only [mapCall, mapNames_congr eq 0 q.2.2 h.1, Prod.mk.injEq, and_true]
  apply List.map_congr_left
  rintro ⟨family, relation, input, output⟩ member
  have fields := h.2 _ member
  simp [mapAssumption, mapNames_congr eq 0 input fields.1, mapNames_congr eq 0 output fields.2]

private theorem mapCall_ground {source target : Scope} {q : ScopedCalls.Request} {ρ : Nat → Nat}
    (visible : ∀ n, source.visible n → target.visible (ρ n))
    (h : groundRequest source.ambient ⟨source.opened, q⟩ = true) :
    groundRequest target.ambient ⟨target.opened, mapCall ρ q⟩ = true := by
  simp only [groundRequest, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨mapNames_ground visible 0 _ h.1, ?_⟩
  intro a member
  change a ∈ q.1.map (mapAssumption ρ) at member
  obtain ⟨⟨family, relation, input, output⟩, old, rfl⟩ := List.mem_map.mp member
  have fields := h.2 _ old
  change groundAt target.ambient target.opened 0 (mapNames ρ input) = true ∧
    groundAt target.ambient target.opened 0 (mapNames ρ output) = true
  exact ⟨mapNames_ground visible 0 input fields.1, mapNames_ground visible 0 output fields.2⟩

/-- The structural key within a single table's fixed theory and store view. -/
structure Key where
  ambient : Nat
  binders : Nat
  call : ScopedCalls.Request
  deriving DecidableEq

def closeRequest (ambient : Nat) (q : Request) : Option Key :=
  let scope := Scope.ofRequest ambient q
  if scope.valid && groundRequest ambient q then
    some ⟨ambient, q.opened.length, mapCall scope.closeName q.call⟩
  else none

def storeReply (key : Key) (caller : Request) (reply : Term) : Option Term :=
  let scope := Scope.ofRequest key.ambient caller
  if closeRequest key.ambient caller = some key ∧ groundAt scope.ambient scope.opened 0 reply = true
  then some (mapNames scope.closeName reply)
  else none

def openReply (key : Key) (caller : Request) (stored : Term) : Option Term :=
  let scope := Scope.ofRequest key.ambient caller
  if closeRequest key.ambient caller = some key ∧ groundAt scope.width [] 0 stored = true
  then some (mapNames scope.openName stored)
  else none

private theorem close_data {ambient : Nat} {q : Request} {key : Key}
    (h : closeRequest ambient q = some key) :
    (Scope.ofRequest ambient q).Admitted ∧ groundRequest ambient q = true ∧
      key = ⟨ambient, q.opened.length, mapCall (Scope.ofRequest ambient q).closeName q.call⟩ := by
  simpa [closeRequest, Scope.valid_iff, and_assoc, eq_comm (a := key)] using h

/-- Two admitted requests share a key exactly when following binder positions
from the first opening gives the second ordered context and input. -/
theorem same_key_iff {ambient : Nat} {source target : Request} {a b : Key}
    (first : closeRequest ambient source = some a) (second : closeRequest ambient target = some b) :
    a = b ↔ source.opened.length = target.opened.length ∧
      mapCall ((Scope.ofRequest ambient source).follow (Scope.ofRequest ambient target))
        source.call = target.call := by
  obtain ⟨_, sourceGround, rfl⟩ := close_data first
  obtain ⟨targetOK, targetGround, rfl⟩ := close_data second
  let s := Scope.ofRequest ambient source
  let t := Scope.ofRequest ambient target
  change (Key.mk ambient source.opened.length (mapCall s.closeName source.call) =
    Key.mk ambient target.opened.length (mapCall t.closeName target.call)) ↔
      source.opened.length = target.opened.length ∧ mapCall (s.follow t) source.call = target.call
  have translate (length : source.opened.length = target.opened.length) :
      mapCall t.openName (mapCall s.closeName source.call) =
      mapCall (s.follow t) source.call := by
    rw [mapCall_comp]
    exact mapCall_congr (fun _ => Scope.open_close_eq_follow rfl length) sourceGround
  constructor
  · intro equal
    have calls : mapCall s.closeName source.call = mapCall t.closeName target.call :=
      congrArg Key.call equal
    have length : source.opened.length = target.opened.length := congrArg Key.binders equal
    refine ⟨length, ?_⟩
    rw [← translate length, calls, mapCall_comp]
    exact (mapCall_congr (fun _ => Scope.open_close) targetGround).trans (mapCall_id _)
  · rintro ⟨length, followed⟩
    have widths : s.width = t.width := congrArg (ambient + ·) length
    have callGround : groundRequest t.width ⟨[], mapCall s.closeName source.call⟩ = true :=
      mapCall_ground (source := s) (target := ⟨t.width, []⟩)
        (fun _ h => Or.inl (widths ▸ Scope.close_bound h)) sourceGround
    have roundtrip : mapCall t.closeName (mapCall t.openName (mapCall s.closeName source.call)) =
        mapCall s.closeName source.call := by
      rw [mapCall_comp]
      conv => rhs; rw [← mapCall_id (mapCall s.closeName source.call)]
      exact mapCall_congr (s := ⟨t.width, []⟩) (fun n h => by
        rcases h with bound | member
        · exact Scope.close_open targetOK bound
        · simp at member) callGround
    have calls : mapCall s.closeName source.call = mapCall t.closeName target.call :=
      roundtrip.symm.trans (congrArg (mapCall t.closeName) ((translate length).trans followed))
    simp [length, calls]

/-- Equal keys admit a total name permutation with support confined to the
owners in the two openings. The permutation fixes all ambient names. -/
theorem same_key_nominal_iff {ambient : Nat} {source target : Request} {a b : Key}
    (first : closeRequest ambient source = some a) (second : closeRequest ambient target = some b) :
    a = b ↔ ∃ ρ : Nat ≃ Nat, (∀ n, n ∉ source.opened → n ∉ target.opened → ρ n = n) ∧
      source.opened.map ρ = target.opened ∧ mapCall ρ source.call = target.call := by
  have ⟨sourceOK, sourceGround, _⟩ := close_data first
  have ⟨targetOK, _, _⟩ := close_data second
  let s := Scope.ofRequest ambient source
  let t := Scope.ofRequest ambient target
  have follows (ρ : Nat ≃ Nat) (fixed : ∀ n, n ∉ source.opened → n ∉ target.opened → ρ n = n)
      (opened : source.opened.map ρ = target.opened) : mapCall (s.follow t) source.call = mapCall ρ source.call :=
    mapCall_congr (fun _ => Scope.follow_eq_perm (source := s) (target := t)
      (fun n small => fixed n
        (fun member => (Nat.not_le_of_lt small) (sourceOK.2 n member))
        (fun member => (Nat.not_le_of_lt small) (targetOK.2 n member))) opened) sourceGround
  rw [same_key_iff first second]
  constructor
  · rintro ⟨length, carried⟩
    obtain ⟨ρ, opened, fixed⟩ := permuteOpened source.opened target.opened sourceOK.1 targetOK.1 length
    exact ⟨ρ, fixed, opened, (follows ρ fixed opened).symm.trans carried⟩
  · rintro ⟨ρ, fixed, opened, moves⟩
    simpa [List.length_map] using And.intro (congrArg List.length opened) ((follows ρ fixed opened).trans moves)

/-- A reply reopens by lexical owner position and remains scoped at the caller. -/
theorem open_stored {key : Key} {source target : Request} {reply stored : Term}
    (put : storeReply key source reply = some stored)
    (atTarget : closeRequest key.ambient target = some key) :
    openReply key target stored =
      some (mapNames ((Scope.ofRequest key.ambient source).follow (Scope.ofRequest key.ambient target)) reply) := by
  let s := Scope.ofRequest key.ambient source
  let t := Scope.ofRequest key.ambient target
  have data : (closeRequest key.ambient source = some key ∧
      groundAt s.ambient s.opened 0 reply = true) ∧ mapNames s.closeName reply = stored := by
    dsimp only [storeReply] at put
    split at put
    · exact ⟨by assumption, Option.some.inj put⟩
    · contradiction
  obtain ⟨⟨atSource, replyGround⟩, rfl⟩ := data
  have length := ((same_key_iff atSource atTarget).mp rfl).1
  have widths : s.width = t.width := congrArg (key.ambient + ·) length
  have inKey : groundAt t.width [] 0 (mapNames s.closeName reply) = true :=
    mapNames_ground (source := s) (target := ⟨t.width, []⟩)
      (fun _ h => Or.inl (widths ▸ Scope.close_bound h)) 0 _ replyGround
  change (if closeRequest key.ambient target = some key ∧
      groundAt t.width [] 0 (mapNames s.closeName reply) = true then
    some (mapNames t.openName (mapNames s.closeName reply)) else none) =
      some (mapNames (s.follow t) reply)
  rw [ite_eq_left ⟨atTarget, inKey⟩, mapNames_comp]
  exact congrArg some (mapNames_congr
    (fun _ => Scope.open_close_eq_follow (source := s) (target := t) rfl length) 0 reply replyGround)

/-- Decoding any accepted table reply cannot introduce an invisible name. -/
theorem opened_ground {key : Key} {caller : Request} {stored reply : Term}
    (h : openReply key caller stored = some reply) :
    groundAt key.ambient caller.opened 0 reply = true := by
  let s := Scope.ofRequest key.ambient caller
  dsimp only [openReply] at h
  split at h
  · next valid =>
      cases h
      exact mapNames_ground (source := ⟨s.width, []⟩) (target := s) (fun n visible => by
        rcases visible with bound | member
        · exact Scope.open_visible bound
        · simp at member) 0 _ valid.2
  · contradiction

/-- Opening and then storing an accepted reply reproduces its table representation. -/
theorem store_opened {key : Key} {caller : Request} {stored reply : Term}
    (h : openReply key caller stored = some reply) :
    storeReply key caller reply = some stored := by
  let s := Scope.ofRequest key.ambient caller
  have replyGround := opened_ground h
  dsimp only [openReply] at h
  split at h
  · next valid =>
      cases h
      have admitted := (close_data valid.1).1
      have closes : mapNames s.closeName (mapNames s.openName stored) = stored := by
        rw [mapNames_comp]
        refine (mapNames_congr (s := ⟨s.width, []⟩) (τ := id) (fun n visible => ?_) 0 stored valid.2).trans
          (mapNames_id _)
        rcases visible with bound | member
        · exact Scope.close_open admitted bound
        · simp at member
      change (if closeRequest key.ambient caller = some key ∧
          groundAt s.ambient s.opened 0 (mapNames s.openName stored) = true then
        some (mapNames s.closeName (mapNames s.openName stored)) else none) = some stored
      rw [ite_eq_left ⟨valid.1, replyGround⟩, closes]
  · contradiction

private theorem open_present {key : Key} {caller : Request} (stored : Term)
    (found : closeRequest key.ambient caller = some key) :
    (openReply key caller stored).isSome = groundAt (Scope.ofRequest key.ambient caller).width [] 0 stored := by
  cases ground : groundAt (Scope.ofRequest key.ambient caller).width [] 0 stored <;>
    simp [openReply, found, ground]

theorem openReply_follows {key : Key} {source target : Request} (stored : Term)
    (first : closeRequest key.ambient source = some key) (second : closeRequest key.ambient target = some key) :
    openReply key target stored = (openReply key source stored).map
      (mapNames ((Scope.ofRequest key.ambient source).follow (Scope.ofRequest key.ambient target))) := by
  cases h : openReply key source stored with
  | some reply => exact open_stored (store_opened h) second
  | none =>
      have widths : (Scope.ofRequest key.ambient source).width = (Scope.ofRequest key.ambient target).width :=
        congrArg (key.ambient + ·) ((same_key_iff first second).mp rfl).1
      have same : (openReply key target stored).isSome = (openReply key source stored).isSome := by
        rw [open_present stored second, open_present stored first, widths]
      cases targetReply : openReply key target stored <;> simp [h, targetReply] at same ⊢

/-- Read a retained snapshot within its fixed world. An unencodable or
unregistered request has no observed demand. Stored reply order is retained. -/
def snapshotView (ambient : Nat) (snapshot : CallTableReplay.Snapshot Key Term) :
    FreshCallClosure.View Request Term where
  contains q := match closeRequest ambient q with
    | none => false
    | some k => snapshot.requests.contains k
  read q := match closeRequest ambient q with
    | none => []
    | some k => (snapshot.read k).filterMap (openReply k q)

def snapshotWellScoped (ambient : Nat) (snapshot : CallTableReplay.Snapshot Key Term) : Bool :=
  snapshot.requests.all (fun k => k.ambient == ambient && groundRequest (k.ambient + k.binders) ⟨[], k.call⟩) &&
  snapshot.publications.all (fun (k, reply) =>
    snapshot.requests.contains k && groundAt (k.ambient + k.binders) [] 0 reply)

/-- Reject malformed snapshots before observing any complete miss. -/
def checkSnapshot (ambient : Nat) (snapshot : CallTableReplay.Snapshot Key Term) :
    Option (FreshCallClosure.View Request Term) :=
  if snapshotWellScoped ambient snapshot then some (snapshotView ambient snapshot) else none

private theorem checkSnapshot_data {ambient : Nat} {snapshot : CallTableReplay.Snapshot Key Term}
    {view : FreshCallClosure.View Request Term} (checked : checkSnapshot ambient snapshot = some view) :
    snapshotWellScoped ambient snapshot = true ∧ view = snapshotView ambient snapshot := by
  cases h : snapshotWellScoped ambient snapshot <;> simp_all [checkSnapshot]

theorem checkedSnapshot_follows {snapshot : CallTableReplay.Snapshot Key Term}
    {view : FreshCallClosure.View Request Term}
    {key : Key} {source target : Request}
    (checked : checkSnapshot key.ambient snapshot = some view)
    (first : closeRequest key.ambient source = some key) (second : closeRequest key.ambient target = some key) :
    view.read target = (view.read source).map
      (mapNames ((Scope.ofRequest key.ambient source).follow (Scope.ofRequest key.ambient target))) := by
  obtain ⟨_, rfl⟩ := checkSnapshot_data checked
  simp only [snapshotView, first, second, List.map_filterMap, ← openReply_follows _ first second]

/-- Every reply in an admitted snapshot opens. Order and multiplicity follow
by mapping the original list, including in the case of an empty reply list. -/
theorem checkedSnapshot_reads_all {snapshot : CallTableReplay.Snapshot Key Term}
    {view : FreshCallClosure.View Request Term} {key : Key} {caller : Request}
    (checked : checkSnapshot key.ambient snapshot = some view)
    (lookup : closeRequest key.ambient caller = some key) :
    view.read caller = (snapshot.read key).map (mapNames (Scope.ofRequest key.ambient caller).openName) := by
  obtain ⟨valid, rfl⟩ := checkSnapshot_data checked
  have scopeSize : (Scope.ofRequest key.ambient caller).width = key.ambient + key.binders := by
    exact congrArg (key.ambient + ·) (congrArg Key.binders (close_data lookup).2.2).symm
  have publications := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2
  simp only [snapshotView, lookup, ← List.filterMap_eq_map']
  apply List.filterMap_congr
  intro stored member
  have item := publications (key, stored) ((CallTableReplay.Snapshot.mem_read snapshot key stored).mp member)
  have scopedReply := (Bool.and_eq_true_iff.mp item).2
  simp [openReply, lookup, scopeSize, scopedReply]

def renameRequest (ρ : Nat ≃ Nat) (q : Request) : Request :=
  ⟨q.opened.map ρ, mapCall ρ q.call⟩

private theorem renameRequest_comp (ρ τ : Nat ≃ Nat) (q : Request) :
    renameRequest τ (renameRequest ρ q) = renameRequest (ρ.trans τ) q := by
  simp [renameRequest, List.map_map, mapCall_comp, Function.comp_def]

private theorem renameRequest_id (q : Request) : renameRequest (Equiv.refl Nat) q = q := by
  simp [renameRequest, mapCall_id]

def requestEquiv (ρ : Nat ≃ Nat) : Request ≃ Request where
  toFun := renameRequest ρ
  invFun := renameRequest ρ.symm
  left_inv q := by rw [renameRequest_comp, Equiv.self_trans_symm, renameRequest_id]
  right_inv q := by rw [renameRequest_comp, Equiv.symm_trans_self, renameRequest_id]

def replyEquiv (ρ : Nat ≃ Nat) : Term ≃ Term where
  toFun := mapNames ρ
  invFun := mapNames ρ.symm
  left_inv t := by
    rw [mapNames_comp, show (fun n => ρ.symm (ρ n)) = id from funext ρ.symm_apply_apply, mapNames_id]
  right_inv t := by
    rw [mapNames_comp, show (fun n => ρ (ρ.symm n)) = id from funext ρ.apply_symm_apply, mapNames_id]

private theorem close_permutedSome {ambient : Nat} {q : Request} {key : Key} (ρ : Nat ≃ Nat)
    (fixes : ∀ n < ambient, ρ n = n) (closed : closeRequest ambient q = some key) :
    closeRequest ambient (renameRequest ρ q) = some key := by
  obtain ⟨admitted, ground, _⟩ := close_data closed
  let s := Scope.ofRequest ambient q
  let t := Scope.ofRequest ambient (renameRequest ρ q)
  have moved : t.Admitted := by
    refine ⟨List.Nodup.map ρ.injective admitted.1, ?_⟩
    intro n member
    have movedMember : n ∈ q.opened.map ρ := member
    obtain ⟨before, supported, rfl⟩ := List.mem_map.mp movedMember
    by_contra! small
    have fixed := ρ.injective (fixes (ρ before) small).symm
    exact Nat.not_lt_of_ge (admitted.2 before supported) (fixed ▸ small)
  have movedGround : groundRequest ambient (renameRequest ρ q) = true :=
    mapCall_ground (source := s) (target := t) (fun n visible => by
      rcases visible with global | localName
      · exact Or.inl (show ρ n < ambient by rwa [fixes n global])
      · exact Or.inr (List.mem_map.mpr ⟨n, localName, rfl⟩)) ground
  let movedKey := Key.mk ambient t.opened.length (mapCall t.closeName (renameRequest ρ q).call)
  have movedClosed : closeRequest ambient (renameRequest ρ q) = some movedKey := by
    have valid := (Scope.valid_iff t).mpr moved
    unfold closeRequest
    change (if t.valid && groundRequest ambient (renameRequest ρ q) then some movedKey else none) = some movedKey
    simp [valid, movedGround]
  have keyEq := (same_key_iff closed movedClosed).mpr
    ⟨by simp [renameRequest], mapCall_congr
      (fun _ => Scope.follow_eq_perm (target := t) (ρ := ρ) fixes rfl) ground⟩
  simpa only [← keyEq] using movedClosed

theorem closeRequest_rename {ambient : Nat} (ρ : Nat ≃ Nat) (fixes : ∀ n < ambient, ρ n = n)
    (q : Request) : closeRequest ambient (renameRequest ρ q) = closeRequest ambient q := by
  cases closed : closeRequest ambient q with
  | some _ => exact close_permutedSome ρ fixes closed
  | none =>
      cases moved : closeRequest ambient (renameRequest ρ q) with
      | none => rfl
      | some key =>
          have fixedBack : ∀ n < ambient, ρ.symm n = n := fun n small =>
            ρ.injective (by rw [ρ.apply_symm_apply, fixes n small])
          have returned := close_permutedSome ρ.symm fixedBack moved
          simp [renameRequest_comp, Equiv.self_trans_symm, renameRequest_id, closed] at returned

private theorem checkedSnapshot_read_ground {snapshot : CallTableReplay.Snapshot Key Term}
    {view : FreshCallClosure.View Request Term} {key : Key} {caller : Request}
    (checked : checkSnapshot key.ambient snapshot = some view)
    (lookup : closeRequest key.ambient caller = some key) {reply : Term} (member : reply ∈ view.read caller) :
    groundAt key.ambient caller.opened 0 reply = true := by
  obtain ⟨_, rfl⟩ := checkSnapshot_data checked
  simp only [snapshotView, lookup, List.mem_filterMap] at member
  obtain ⟨_, _, opened⟩ := member
  exact opened_ground opened

/-- The retained answer interpretation supplies the answer component of a
fresh representative's renaming law. Guard invariance is a separate premise. -/
theorem checkedSnapshot_answers_equivariant {ambient : Nat} {snapshot : CallTableReplay.Snapshot Key Term}
    {view : FreshCallClosure.View Request Term} (checked : checkSnapshot ambient snapshot = some view)
    (ρ : Nat ≃ Nat) (fixes : ∀ n < ambient, ρ n = n) (q : Request) (reply : Term) :
    view.answer (renameRequest ρ q) (replyEquiv ρ reply) ↔ view.answer q reply := by
  have same := closeRequest_rename ρ fixes q
  have registered : view.contains (renameRequest ρ q) = view.contains q := by
    obtain ⟨_, rfl⟩ := checkSnapshot_data checked
    simp only [snapshotView, same]
  cases close : closeRequest ambient q with
  | none =>
      obtain ⟨_, rfl⟩ := checkSnapshot_data checked
      simp [FreshCallClosure.View.answer, snapshotView, same, close]
  | some key =>
      have world : key.ambient = ambient := congrArg Key.ambient (close_data close).2.2
      rw [← world] at checked close same fixes
      have moved := same.trans close
      have reads : view.read (renameRequest ρ q) = (view.read q).map (replyEquiv ρ) := by
        apply (checkedSnapshot_follows checked close moved).trans
        apply List.map_congr_left
        intro v hv
        let s := Scope.ofRequest key.ambient q
        let t := Scope.ofRequest key.ambient (renameRequest ρ q)
        exact mapNames_congr (fun _ => Scope.follow_eq_perm (source := s) (target := t) fixes rfl) 0 v
          (checkedSnapshot_read_ground checked close hv)
      simp [FreshCallClosure.View.answer, registered, reads, (replyEquiv ρ).injective.eq_iff]

def tableRenaming {Test : Type} (ρ : Nat ≃ Nat) (test : Test ≃ Test) :
    CallReturn.Renaming Request Term Test :=
  ⟨ρ, requestEquiv ρ, replyEquiv ρ, test⟩

theorem tableRenaming_preserves {Test : Type} {ambient : Nat} {snapshot : CallTableReplay.Snapshot Key Term}
    {view : FreshCallClosure.View Request Term} (checked : checkSnapshot ambient snapshot = some view)
    (ρ : Nat ≃ Nat) (fixes : ∀ n < ambient, ρ n = n) (test : Test ≃ Test) (holds : Test → Prop)
    (guards : ∀ g, holds (test g) ↔ holds g) : (tableRenaming ρ test).Preserves holds view.answer :=
  ⟨guards, checkedSnapshot_answers_equivariant checked ρ fixes⟩

/-- For a declared set carrier, canonicalize after moving its members.
Canonicalizing the source first does not affect that result. -/
theorem setC_rename_factor (ρ : Nat → Nat) (members : List Term) :
    TCalcSpec.Sets.setC (members.map (mapNames ρ)) =
      TCalcSpec.Sets.setC ((TCalcSpec.Sets.setC members).map (mapNames ρ)) := by
  apply TCalcSpec.Sets.canon_ext (TCalcSpec.Sets.canon_setC _) (TCalcSpec.Sets.canon_setC _)
  intro member
  simp only [TCalcSpec.Sets.mem_setC, List.mem_map]

#print axioms same_key_iff
#print axioms same_key_nominal_iff
#print axioms open_stored
#print axioms opened_ground
#print axioms store_opened
#print axioms checkedSnapshot_follows
#print axioms checkedSnapshot_reads_all
#print axioms tableRenaming_preserves
#print axioms setC_rename_factor

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedTableKeys
