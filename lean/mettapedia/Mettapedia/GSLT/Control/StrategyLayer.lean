module

public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.GSLT.LanguageDef.Authoring
public import Mettapedia.GSLT.Control.StrategyRoles
public import Mettapedia.GSLT.Control.StrategyBlockMeaning
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.FiniteCommands

/-!
# An authored control layer over a checked language

The declarations belong to a checked core. Resolve rule names once
to positions in its ordered clauses. Attaching an evaluation block
preserves the original spelling, including the distinction between
a constructor word and a plan for answering a judgment. A document
is an ordered catalogue. The named reader checks ambiguity on use.

An action can have several possible replies. A rule outside the
catalogue contributes a mandatory reply to every enabled action.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.StrategyLayer

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ExtensionComposition
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open AuthoredEvaluation AuthoredEvaluation.Named

abbrev Rule (C : CoreLanguageDef) := Fin C.rewrites.length

inductive Entry (C : CoreLanguageDef) where
  | block (b : StrategyBlock) (belongs : b.target = C.name)
  | command (name : String) (slot : Rule C)

inductive Phrase where
  | attached (b : StrategyBlock)
  | rule (name label : String)
  | atIndex (name : String) (slot : Nat)

variable (C : CoreLanguageDef)

def matchingRules (label : String) : List (Rule C) :=
  (List.finRange C.rewrites.length).filter fun i => C.rewrites[i].name == label

def issue : Phrase → Option (Entry C)
  | .attached b => if ok : b.target = C.name then some (.block b ok) else none
  | .atIndex name i => if ok : i < C.rewrites.length then some (.command name ⟨i,ok⟩) else none
  | .rule name label =>
    match matchingRules C label with
    | [i] => some (.command name i)
    | _ => none

def spell : Entry C → Phrase
  | .block b _ => .attached b
  | .command name slot => .atIndex name slot.val

@[simp] theorem issue_spell (e : Entry C) : issue C (spell C e) = some e := by
  cases e with
  | block b ok => simp [spell,issue,ok]
  | command name i => simp [spell,issue,i.isLt]

/-- Selecting a clause by spelling is legitimate only at a unique match. -/
inductive Resolve : Phrase → Phrase → Prop where
  | rule (name label : String) (index : Rule C)
      (single : matchingRules C label = [index]) :
      Resolve (.rule name label) (.atIndex name index.val)

abbrev generators : GSLT where
  Term := Phrase
  equations := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩
  rewrites := Resolve C
  rewrites_resp_left := by rintro x _ y rfl h; exact ⟨y,h,rfl⟩
  rewrites_resp_right := by rintro x y _ h rfl; exact h

theorem issue_rewrite {x y : Phrase} (h : (generators C).Step x y) :
    issue C x = issue C y := by
  cases h with
  | rule name label i found => simp [issue,found,i.isLt]

def read (doc : List Phrase) : Option (List (Entry C)) := doc.mapM (issue C)

theorem read_equation : ∀ {xs ys : List Phrase}, GSLT.DocumentEquiv (generators C) xs ys →
    read C xs = read C ys
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
    cases head
    simp only [read,List.mapM_cons]
    rw [show List.mapM (issue C) _ = _ from read_equation tail]
    rfl

theorem read_step : ∀ {xs ys : List Phrase}, GSLT.RawDocumentStep (generators C) xs ys →
    read C xs = read C ys
  | _, _, .head h => by simp only [read,List.mapM_cons,issue_rewrite C h]
  | _, _, .tail h => by
    simp only [read,List.mapM_cons]
    rw [show List.mapM (issue C) _ = _ from read_step h]
    rfl

def documents : GSLT.FreeDocumentElaboration (List (Entry C)) where
  generators := generators C
  elaboration :=
    { elaborate := read C
      quote := List.map (spell C)
      elaborate_quote := by
        intro xs
        induction xs with
        | nil => rfl
        | cons e xs ih => simp only [read,List.map_cons,List.mapM_cons,issue_spell] at *; rw [ih]; rfl
      equation := fun h => read_equation C h
      rewrite := by
        intro xs ys step
        change GSLT.DocumentStep (generators C) xs ys at step
        obtain ⟨_,_,a,b,c⟩ := step
        exact (read_equation C a).trans ((read_step C b).trans (read_equation C c)) }
  emptyPayload := []
  merge xs ys := some (xs ++ ys)
  elaborate_empty := rfl
  elaborate_append := by
    intro xs ys
    simp only [read,List.mapM_append]
    cases xs.mapM (issue C) <;> cases ys.mapM (issue C) <;> rfl

def layer : FreeDocumentLayer CoreLanguageDef where
  Fiber := fun c => List (Entry c)
  system := documents

def strategies : CompositionalLayer CoreLanguageDef := layer.toCompositionalLayer

variable {C}

def blocks (entries : List (Entry C)) : List StrategyBlock :=
  entries.filterMap fun
    | .block b _ => some b
    | .command .. => none

/-- Instantiation at the checked core uses the ordered, guard-free rule
presentation. Named and focus declarations have an independent reading. -/
theorem evaluation_iff (entries : List (Entry C)) (name : String) (s : Spec) :
    (∃ b, StrategyRoles.select C.language .evaluation (blocks entries) C.name name = .ok b ∧
      resolveStrategy C.name C.language b = .ok s) ↔
    ∃ b, StrategyRoles.select C.language .evaluation (blocks entries) C.name name = .ok b ∧
      Means C.name C.language b s := by
  simp only [resolve_iff_means]

def names (entries : List (Entry C)) (i : Rule C) : List String :=
  entries.filterMap fun
    | .block .. => none
    | .command name slot => if slot = i then some name else none

/-- At most one action controls each occurrence. Several occurrences
may belong to the same action. -/
def Disjoint (entries : List (Entry C)) := ∀ i, (names entries i).length ≤ 1

variable {X : Type*} (entries : List (Entry C)) (edges : X → List (Rule C × X))

def actions (x : X) := (edges x).flatMap fun e => names entries e.1

def catalogue : List String :=
  entries.filterMap fun
    | .command name _ => some name
    | .block .. => none

/-- At a purely environmental state the controller can be silent, or
send the same command that it needs at an indistinguishable controlled
state. None of those commands can filter an environmental response. -/
def menu (x : X) : List (Option String) :=
  match actions entries edges x with
  | [] => none :: (catalogue entries).map some
  | a::as => (a::as).map some

def replies (x : X) (action : Option String) : List X :=
  (edges x).filterMap fun e =>
    let assigned := names entries e.1
    if assigned.isEmpty || action.any (· ∈ assigned) then some e.2 else none

def table (goal : X → Bool) : Commands.Table X (Option String) :=
  ⟨menu entries edges,replies entries edges,goal⟩

theorem reply_iff (x y : X) (a : Option String) :
    y ∈ replies entries edges x a ↔
      ∃ slot, (slot,y) ∈ edges x ∧
        (names entries slot = [] ∨ ∃ name, a = some name ∧ name ∈ names entries slot) := by
  rw [replies,List.mem_filterMap]
  constructor
  · rintro ⟨⟨slot,z⟩,edge,h⟩
    dsimp only at h
    split at h
    · rename_i selected
      obtain rfl : z = y := Option.some.inj h
      refine ⟨slot,edge,?_⟩
      cases a <;> simpa [Option.any] using selected
    · contradiction
  · rintro ⟨slot,edge,h⟩
    refine ⟨(slot,y),edge,?_⟩
    have test : ((names entries slot).isEmpty || a.any (· ∈ names entries slot)) = true := by
      cases a <;> simpa [Option.any] using h
    simp [test]

theorem mandatory (x y : X) (a : Option String) (slot : Rule C)
    (edge : (slot,y) ∈ edges x) (free : names entries slot = []) :
    y ∈ replies entries edges x a :=
  (reply_iff entries edges x y a).mpr ⟨slot,edge,.inl free⟩

theorem no_invention (x y : X) (a : Option String) (h : y ∈ replies entries edges x a) :
    ∃ i, (i,y) ∈ edges x := by
  obtain ⟨i,e,_⟩ := (reply_iff entries edges x y a).mp h
  exact ⟨i,e⟩

/-- A permitted command retains all its occurrences, even those producing
the same term. This statement is a list equality before any set projection. -/
theorem occurrence_list (x : X) (action : Option String) :
    replies entries edges x action = ((edges x).filter fun e =>
      let assigned := names entries e.1
      assigned.isEmpty || action.any (· ∈ assigned)).map Prod.snd := by
  let keep := fun e : Rule C × X =>
    (names entries e.1).isEmpty || action.any (· ∈ names entries e.1)
  change (edges x).filterMap (fun e => if keep e then some e.2 else none) =
    ((edges x).filter keep).map Prod.snd
  induction edges x with
  | nil => rfl
  | cons h t ih =>
    cases heq : keep h <;> simp [heq,ih]

theorem quiet_replies (x : X) (quiet : actions entries edges x = []) (a : Option String) :
    replies entries edges x a = (edges x).map Prod.snd := by
  rw [occurrence_list]
  congr 1
  apply List.filter_eq_self.mpr
  rintro ⟨i,y⟩ hit
  have free : names entries i = [] := by
    by_contra active
    obtain ⟨name,m⟩ := List.exists_mem_of_ne_nil _ active
    have e : name ∈ actions entries edges x := List.mem_flatMap.mpr ⟨_,hit,m⟩
    simp [quiet] at e
  simp [free]

theorem quiet_command (x : X) (quiet : actions entries edges x = [])
    (name : String) (declared : name ∈ catalogue entries) :
    some name ∈ menu entries edges x ∧
    replies entries edges x (some name) = (edges x).map Prod.snd := by
  refine ⟨?_,quiet_replies entries edges x quiet _⟩
  simp [menu,quiet,declared]

theorem replies_append (left right : X → List (Rule C × X)) (x : X) (a : Option String) :
    replies entries (fun y => left y ++ right y) x a =
      replies entries left x a ++ replies entries right x a := by
  simp [replies]

/-- Every guest step survives in some admissible command. A rule for
which the author gave no permission is retained by every command. -/
theorem menu_total (x : X) : ∃ a, a ∈ menu entries edges x := by
  rw [menu]
  cases actions entries edges x <;> simp

theorem underlying (x y : X) :
    (∃ a, a ∈ menu entries edges x ∧ y ∈ replies entries edges x a) ↔
      ∃ slot, (slot,y) ∈ edges x := by
  constructor
  · rintro ⟨a,_,h⟩
    exact no_invention entries edges x y a h
  · rintro ⟨i,e⟩
    cases assigned : names entries i with
    | nil =>
      obtain ⟨a,ma⟩ := menu_total entries edges x
      exact ⟨a,ma,mandatory entries edges x y a i e assigned⟩
    | cons h t =>
      have mem : h ∈ names entries i := by simp [assigned]
      have occurs : h ∈ actions entries edges x :=
        List.mem_flatMap.mpr ⟨(i,y),e,mem⟩
      refine ⟨some h,?_,(reply_iff entries edges x y _).mpr ⟨i,e,.inr ⟨h,rfl,mem⟩⟩⟩
      rw [menu]
      cases ha : actions entries edges x <;> simp_all

/-- Attach checked declarations over a particular core. -/
def enrich (C : CoreLanguageDef) (entries : List (Entry C)) : LanguageDef strategies :=
  languageDef! (C) with layer (strategies) { entries }

theorem read_after_attachment (d : LanguageDef strategies) :
    read d.base d.authoredSource = some d.extension :=
  d.elaborate_authoredSource

theorem underlying_after_attachment (d : LanguageDef strategies) {X : Type*}
    (edges : X → List (Rule d.base × X)) (goal : X → Bool) (x y : X) :
    (∃ a, (table d.extension edges goal).step x a y) ↔
      ∃ i, (i,y) ∈ edges x :=
  underlying d.extension edges x y

end Mettapedia.GSLT.Control.StrategyLayer
