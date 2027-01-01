module

public import Mettapedia.GSLT.Control.StrategyNativeTypes

/-!
# Reading a strategy as an ordinary presentation

A record exposes a return test or one instruction and its optional
callee. The mode graph has one label for every input and slot. The
record presentation uses two operations, reading a record and following
its child. A compositional translation turns a question about the former
into a question about the latter. It never tests a private mode name.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.LocalStrategy.Core.Records

open Mettapedia.GSLT.HennessyMilner (System Formula)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT gsltOSLF)
open Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes (formulaNativeType)

variable {T M F E : Type}

inductive Object (T M F : Type) where
  | mode (id : M)
  | accepts (term : T)
  | slot (site : T × ℕ) (op : Item Empty F) (next : Option M)

inductive Test (T F : Type) where
  | accepts (term : T)
  | atSite (site : T × ℕ)
  | item (site : T × ℕ) (op : Item Empty F)

inductive Label where
  | read | follow

def inspect : Test T F → Object T M F → Prop
  | .accepts t, .accepts u => t = u
  | .atSite a, .slot b _ _ => a = b
  | .item a op, .slot b other _ => a = b ∧ op = other
  | _, _ => False

variable (l : Language T M F E)

def edge : Label → Object T M F → Object T M F → Prop
  | .read, .mode m, .accepts t => l.accepts m t = true
  | .read, .mode m, .slot site op next =>
      ∃ item, readSlot l site m = some item ∧ shape item = op ∧ callee m item = next
  | .follow, .slot _ _ next, .mode m => next = some m
  | _, _, _ => False

abbrev theory := equalityGSLT (Object T M F) fun s t => ∃ a, edge l a s t

abbrev system : System (theory l) where
  Atom := Test T F
  Label := Label
  observes := inspect
  observes_resp _ _ _ e := by cases e; rfl
  act := edge l
  act_resp_left e h := by cases e; exact ⟨_,h,rfl⟩
  act_resp_right e h := by cases h; exact e

def ask : Probe T F → Formula (Test T F) Label
  | .accepts t => .dia .read (.atom (.accepts t))
  | .slot site none => .neg (.dia .read (.atom (.atSite site)))
  | .slot site (some op) => .dia .read (.atom (.item site op))

def translate : Question (T := T) (F := F) → Formula (Test T F) Label
  | .top => .top
  | .atom a => ask a
  | .conj a b => .conj (translate a) (translate b)
  | .neg a => .neg (translate a)
  | .dia site f => .dia .read (.conj (.atom (.atSite site)) (.dia .follow (translate f)))

theorem read_iff (m : M) (a : Probe T F) :
    (system l).sat (ask a) (.mode m) ↔ observes l a m := by
  cases a with
  | accepts t =>
    constructor
    · rintro ⟨_ | u | _,h,test⟩
      · exact False.elim h
      · exact (show t = u from test).symm ▸ (show l.accepts m u = true from h)
      · exact False.elim test
    · exact fun h => ⟨.accepts t,h,rfl⟩
  | slot s op =>
    cases op with
    | none =>
      constructor
      · intro missing
        change (readSlot l s m).map shape = none
        cases h : readSlot l s m with
        | none => rfl
        | some i => exact (missing ⟨.slot s (shape i) (callee m i),⟨i,h,rfl,rfl⟩,rfl⟩).elim
      · rintro empty ⟨_ | _ | ⟨u,op,next⟩,edge,test⟩
        · exact False.elim edge
        · exact False.elim test
        · obtain rfl : s = u := test
          obtain ⟨i,found,_,_⟩ := edge
          change (readSlot l s m).map shape = none at empty
          simp [found] at empty
    | some op =>
      constructor
      · rintro ⟨_ | _ | ⟨u,v,next⟩,edge,test⟩
        · exact False.elim edge
        · exact False.elim test
        · obtain ⟨rfl,rfl⟩ : s = u ∧ op = v := test
          obtain ⟨i,found,eq,_⟩ := edge
          exact Option.map_eq_some_iff.mpr ⟨i,found,eq⟩
      · intro h
        obtain ⟨i,found,rfl⟩ := Option.map_eq_some_iff.mp
          (show (readSlot l s m).map shape = some op from h)
        exact ⟨.slot s (shape i) (callee m i),⟨i,found,rfl,rfl⟩,rfl,rfl⟩

theorem call_iff (m : M) (s : T × ℕ) (f : Formula (Test T F) Label) :
    (system l).sat (.dia .read (.conj (.atom (.atSite s)) (.dia .follow f))) (.mode m) ↔
      ∃ n, callAt l s m = some n ∧ (system l).sat f (.mode n) := by
  constructor
  · rintro ⟨_ | _ | ⟨u,op,next⟩,h,test,rest⟩
    · exact False.elim h
    · exact False.elim test
    · obtain rfl : s = u := test
      obtain ⟨i,found,_,rfl⟩ := h
      obtain ⟨n | _ | _,step,ok⟩ := rest
      · exact ⟨n,by rw [callAt,found]; exact step,ok⟩
      · exact False.elim step
      · exact False.elim step
  · rintro ⟨n,call,ok⟩
    obtain ⟨i,found,selected⟩ := Option.bind_eq_some_iff.mp call
    exact ⟨.slot s (shape i) (some n),⟨i,found,rfl,selected⟩,rfl,.mode n,rfl,ok⟩

theorem exact (f : Question (T := T) (F := F)) (m : M) :
    (system l).sat (translate f) (.mode m) ↔ (Core.system l).sat f m := by
  induction f generalizing m with
  | top => rfl
  | atom a => exact read_iff l m a
  | neg f ih => exact not_congr (ih m)
  | conj f g hf hg => exact and_congr (hf m) (hg m)
  | dia site f ih =>
    rw [translate,call_iff]
    exact exists_congr fun n => and_congr_right (fun _ => ih n)

theorem native_iff (f : Question (T := T) (F := F)) (m : M) :
    (gsltOSLF (theory l)).satisfies (S := ()) (.mode m) (formulaNativeType (system l) (translate f)).pred ↔
      holds l f m :=
  exact l f m

section Folding

variable {l} {N : Type} {key : M → N} (p : Sharing l key)

include p

private theorem slot_image (m : M) (s : T × ℕ) :
    (readSlot p.program s (key m)).map shape = (readSlot l s m).map shape ∧
    callAt p.program s (key m) = (callAt l s m).map key := by
  simp only [callAt,readSlot,p.call,List.getElem?_map]
  cases (l.word m s.1)[s.2]? with
  | none => exact ⟨rfl,rfl⟩
  | some i => cases i <;> exact ⟨rfl,rfl⟩

/-- All tests on a word or a sequence of calls give the same answer
in the shared program. The test language cannot inspect a mode's name. -/
theorem folded (f : Question (T := T) (F := F)) (m : M) :
    (system p.program).sat (translate f) (.mode (key m)) ↔ (system l).sat (translate f) (.mode m) := by
  rw [exact,exact]
  induction f generalizing m with
  | top => rfl
  | atom a =>
    change observes p.program a (key m) ↔ observes l a m
    cases a with
    | accepts t => simp only [observes,p.finish]
    | slot site x => simp only [observes,(slot_image p m site).1]
  | neg f ih => exact not_congr (ih m)
  | conj f g hf hg => exact and_congr (hf m) (hg m)
  | dia site f ih =>
    change (∃ n, callAt p.program site (key m) = some n ∧ (Core.system p.program).sat f n) ↔
      ∃ n, callAt l site m = some n ∧ (Core.system l).sat f n
    rw [(slot_image p m site).2]
    constructor
    · rintro ⟨n,h,q⟩
      obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨v,e,(ih v).mp q⟩
    · rintro ⟨n,h,q⟩
      exact ⟨key n,by rw [h]; rfl,(ih n).mpr q⟩

theorem folded_native (f : Question (T := T) (F := F)) (m : M) :
    (gsltOSLF (theory p.program)).satisfies (S := ()) (.mode (key m))
      (formulaNativeType (system p.program) (translate f)).pred ↔ holds l f m :=
  (folded p f m).trans (exact l f m)

end Folding

end Mettapedia.GSLT.Control.LocalStrategy.Core.Records
