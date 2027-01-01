module

public import Mettapedia.GSLT.Control.LocalStrategyTransitions
public import Mettapedia.GSLT.Core.InevitableDeadlines

/-!
# Sharing the execution of resolved local strategies

The source may have several names for a mode. A call to the current
mode may be implicit. The core names modes by their class and makes
every call explicit. A class can share its program when all its members
have the same normalized words and acceptance tests. The continuation
remembers the caller's mode when a field invokes another strategy.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.LocalStrategy.Core

open Cursor
open Mettapedia.GSLT.InevitableObservation

variable {T M N F E : Type}

def instruction (key : M → N) (caller : M) : Item M F → Item N F
  | .field f sub => .field f (some (key (sub.getD caller)))
  | .guarded test f sub => .guarded test f (some (key (sub.getD caller)))
  | .root => .root

variable (l : Language T M F E) (key : M → N)

def word (m : M) (t : T) := (l.word m t).map (instruction key m)

/-- Local checks on the controller alone. The key may identify
different source modes, including mutually recursive ones. -/
structure Sharing where
  representative : N → M
  section_key : ∀ i, key (representative i) = i
  words : ∀ m n, key m = key n → ∀ t, word l key m t = word l key n t
  values : ∀ m n, key m = key n → ∀ t, l.accepts m t = l.accepts n t

namespace Sharing

variable {l key} (p : Sharing l key)

def program : Language T N F E where
  word i t := word l key (p.representative i) t
  accepts i t := l.accepts (p.representative i) t
  locate := l.locate
  readback := l.readback
  hasHead := l.hasHead
  roots := l.roots
  closed := l.closed

theorem call (m : M) (t : T) :
    p.program.word (key m) t = (l.word m t).map (instruction key m) :=
  p.words _ _ (p.section_key (key m)) t

theorem finish (m : M) (t : T) :
    p.program.accepts (key m) t = l.accepts m t :=
  p.values _ _ (p.section_key (key m)) t

variable {root : M}

def stack : {m : M} → Saved l root m → Saved p.program (key root) (key m)
  | _, .nil => .nil
  | _, .push (outer := outer) k t f rest place found inner =>
    .push (stack k) t f (rest.map (instruction key outer)) place found (key inner)

def state : State l root → State p.program (key root)
  | .eval t k => .eval t (p.stack k)
  | .run (m := mode) t rest k => .run t (rest.map (instruction key mode)) (p.stack k)
  | .request t k => .request t (p.stack k)
  | .ret t k => .ret t (p.stack k)

def listing (language : Language T M F E) (s : State language root) :=
  (moves language s).map Subtype.val

/-- Agreement is of the ordered lists of labeled occurrences. Equal
events and equal targets keep their original multiplicity. -/
theorem occurrences (s : State l root) :
    (listing l s).map (fun r => (r.1,p.state r.2)) =
      listing p.program (p.state s) := by
  cases s with
  | eval t k => simp [state,listing,moves,call]
  | request t k => simp [state,listing,moves,program]
  | ret t k => cases k <;> simp [state,stack,listing,moves]
  | @run mode t rest k =>
    cases rest with
    | nil =>
      simp only [state,List.map_nil]
      by_cases accept : l.accepts mode t = true <;> simp [listing,moves,finish,accept]
    | cons hd tail =>
      simp only [state,List.map_cons]
      cases hd with
      | field f sub =>
        simp only [instruction,listing,moves]
        split <;> split
        · rfl
        · rename_i h _ e
          cases h.symm.trans e
        · rename_i h e
          cases h.symm.trans e
        · rename_i h _ e
          cases Option.some.inj (h.symm.trans e)
          rfl
      | guarded g f sub =>
        simp only [instruction,listing,moves]
        split <;> split <;> first | rfl | (rename_i h e; cases h.symm.trans e)
      | root =>
        simp only [instruction,listing,moves]
        split
        · rename_i yes
          split
          · rfl
          · rename_i no
            cases yes.symm.trans no
        · rename_i no
          have closed : p.program.closed t = l.closed t := rfl
          split
          · rename_i h
            split
            · rename_i yes
              cases no.symm.trans yes
            · simp [closed,h]
          · rename_i h
            split
            · rename_i yes
              cases no.symm.trans yes
            · simp [closed,h]

theorem step_iff (s : State l root) (events : List (T × E)) (u : State p.program (key root)) :
    Step p.program (p.state s) events u ↔ ∃ t, Step l s events t ∧ p.state t = u := by
  rw [← moves_exact]
  change (events,u) ∈ listing p.program (p.state s) ↔ _
  rw [← p.occurrences,List.mem_map]
  constructor
  · rintro ⟨⟨w,t⟩,inside,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨t,(moves_exact l).mp inside,rfl⟩
  · rintro ⟨t,move,rfl⟩
    exact ⟨(events,t),(moves_exact l).mpr move,rfl⟩

/-- Continuations in the folded controller always lift to a computation
of the initial source mode, with exactly the same event sequence. -/
theorem walk_iff (s : State l root) (events : List (T × E)) (u : State p.program (key root)) :
    Walk p.program (p.state s) events u ↔ ∃ t, Walk l s events t ∧ p.state t = u := by
  constructor
  · intro run
    generalize before : p.state s = v at run
    induction run generalizing s with
    | nil => exact ⟨s,.nil,before⟩
    | cons edge _ ih =>
      subst_vars
      obtain ⟨t,move,lifted⟩ := (p.step_iff s _ _).mp edge
      obtain ⟨z,tail,eq⟩ := ih t lifted
      exact ⟨z,.cons move tail,eq⟩
  · rintro ⟨t,run,rfl⟩
    induction run with
    | nil => exact .nil
    | cons edge _ ih => exact .cons ((p.step_iff ..).mpr ⟨_,edge,rfl⟩) ih

def returned : State l root → Option T
  | .ret v .nil => some v
  | _ => none

private theorem final_iff (s : State l root) (v : T) :
    p.state s = .ret v .nil ↔ s = .ret v .nil := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ rfl⟩
  have eq := congrArg returned h
  cases s with
  | ret t k =>
    cases k with
    | nil =>
      have same : t = v := Option.some.inj eq
      rw [same]
    | push => cases eq
  | _ => cases eq

theorem returns_iff (m : M) (input v : T) (events : List (T × E)) :
    Walk p.program (root := key m) (.eval input .nil) events (.ret v .nil) ↔
      Walk l (root := m) (.eval input .nil) events (.ret v .nil) := by
  have lift := p.walk_iff (root := m) (.eval input .nil) events (.ret v .nil)
  simp only [p.final_iff,exists_eq_right] at lift
  exact lift

def advances (language : Language T M F E) (x y : State language root) :=
  ∃ events, Step language x events y

theorem advances_iff (s : State l root) (u : State p.program (key root)) :
    advances p.program (p.state s) u ↔ ∃ t, advances l s t ∧ p.state t = u := by
  constructor
  · rintro ⟨w,e⟩
    obtain ⟨t,move,eq⟩ := (p.step_iff ..).mp e
    exact ⟨t,⟨w,move⟩,eq⟩
  · rintro ⟨t,⟨w,e⟩,rfl⟩
    exact ⟨w,(p.step_iff ..).mpr ⟨_,e,rfl⟩⟩

variable (goal : State p.program (key root) → Prop)

theorem may_iff (s : State l root) (n : ℕ) :
    MayWithin (advances p.program) goal n (p.state s) ↔
      MayWithin (advances l) (goal ∘ p.state) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [MayWithin,MayWithin]
    apply or_congr_right
    constructor
    · rintro ⟨u,e,w⟩
      obtain ⟨t,move,rfl⟩ := (p.advances_iff s u).mp e
      exact ⟨_,move,(ih t).mp w⟩
    · rintro ⟨t,move,w⟩
      exact ⟨_,(p.advances_iff ..).mpr ⟨t,move,rfl⟩,(ih t).mpr w⟩

theorem must_iff (s : State l root) (n : ℕ) :
    Within (advances p.program) goal n (p.state s) ↔
      Within (advances l) (goal ∘ p.state) n s := by
  induction n generalizing s with
  | zero =>
    constructor <;> intro win <;> cases win with | hit good => exact .hit good
  | succ k ih =>
    constructor
    · intro win
      cases win with
      | hit good => exact .hit good
      | progress enabled all =>
        obtain ⟨u,e⟩ := enabled
        obtain ⟨t,move,_⟩ := (p.advances_iff s u).mp e
        exact .progress ⟨t,move⟩ fun z m =>
          (ih z).mp (all _ ((p.advances_iff ..).mpr ⟨z,m,rfl⟩))
    · intro win
      cases win with
      | hit good => exact .hit good
      | progress enabled all =>
        obtain ⟨t,e⟩ := enabled
        refine .progress ⟨_,(p.advances_iff ..).mpr ⟨t,e,rfl⟩⟩ ?_
        intro v m
        obtain ⟨z,move,rfl⟩ := (p.advances_iff ..).mp m
        exact (ih z).mpr (all z move)

end Sharing
end Mettapedia.GSLT.Control.LocalStrategy.Core
