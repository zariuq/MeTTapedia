module

public import Mettapedia.GSLT.Control.DeclaredFrames
public import Mettapedia.GSLT.LanguageDef.ReflectiveSupportRenaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
public import Mathlib.Data.Fintype.EquivFin

/-!
# Addressed frames: the framed step at an address

The framed step (`Framed`) enters a port at every name outside a finite set, each name with its
own derivation. A runtime contracts at one address, under a name no rule knows: below a port the
address does not depend on the name. `FramedAt` is that step, with its address.

* Forgetting the address gives a framed step (`framed_of_framedAt`).
* **Name-generic rules and frames make the two equal** (`framed_iff_framedAt`). When the root
  contraction and the frames commute with swapping two names (`Equivariant`,
  `FrameSet.Equivariant`), every framed step has an address: a port's body steps at one name
  outside the bodies' names, and swapping that name with any other such name carries the
  derivation, along the same address, to the other (`framedAt_swap`).
* Swapping commutes with opening a binder (`renameFVars_openBVar`, `renameFVars_openNames`), with
  reading a part and merging a contractum (`renameFVars_packPart`, `splice_renameFVars`), and fixes
  a pattern whose free names it fixes (`renameFVars_fresh`).
* Below a binder of several variables, a step at one list of fresh names is carried to any other,
  one swap at a time (`framedAt_rename_opened`).
* A theory may also distinguish a finite set of literal names. Then it suffices to swap names
  outside that set (`framedAt_rename_away`). Literal names need never be chosen to open a binder.
* The frames a language declares read no names (`declared_equivariant`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar freeVars)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (Laws splice)
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector Address Take partOf restOf Cut Segment partOf_map restOf_map)

/-- **The framed step at an address**: a root contraction at the end of the address, through the
frames it names. Below a port the address is the same at every list of fresh names outside a finite
set. A cut or a segment ends an address. -/
inductive FramedAt (F : FrameSet) (root : Pattern → Pattern → Prop) :
    Pattern → Address → Pattern → Prop
  | root {r r' : Pattern} : root r r' → FramedAt F root r [] r'
  | argument {c : String} {args : List Pattern} {i : Nat} {x y : Pattern} {p : Address} :
      F.argument () c args i = some () → args[i]? = some x → FramedAt F root x p y →
      FramedAt F root (.apply c args) (.argument i :: p) (.apply c (args.set i y))
  | port {c : String} {args : List Pattern} {i : Nat} {b : Pattern} {n : Nat} {body body' : Pattern}
      {p : Address} {opened : List String → Unit} (avoid : List String) :
      F.port () c args i = some opened → args[i]? = some b → binderOf b = some (n, body) →
      (∀ xs : List String, xs.length = n → xs.Nodup → (∀ x ∈ xs, x ∉ avoid) →
        FramedAt F root (openNames 0 xs body) p (openNames 0 xs body')) →
      FramedAt F root (.apply c args) (.port i :: p) (.apply c (args.set i (withBody b body')))
  | consume {ct : CollType} {elems : List Pattern} {rest : Option String} {i : Nat} {x y : Pattern}
      {p : Address} :
      F.element () ct elems rest i = some () → elems[i]? = some x → FramedAt F root x p y →
      FramedAt F root (.collection ct elems rest) (.consume i :: p) (.collection ct (elems.set i y) rest)
  | keep {elems : List Pattern} {rest : Option String} {i : Nat} {x y : Pattern} {p : Address} :
      F.element () .hashSet elems rest i = some () → elems[i]? = some x → FramedAt F root x p y →
      FramedAt F root (.collection .hashSet elems rest) (.keep i :: p)
        (.collection .hashSet (y :: elems) rest)
  | group {ct : CollType} {elems : List Pattern} {rest : Option String} {unit : Option String}
      {codes : List Take} {y : Pattern} :
      F.group () ct elems rest = some (unit, ()) → ct ≠ .vec → Cut (ct == .hashSet) codes elems.length →
      root (packPart ct unit (partOf codes elems)) y →
      FramedAt F root (.collection ct elems rest) [.group codes]
        (.collection ct (splice ⟨ct, unit⟩ y ++ restOf codes elems) rest)
  | segment {elems : List Pattern} {rest : Option String} {unit : Option String} {start len : Nat}
      {y : Pattern} :
      F.group () .vec elems rest = some (unit, ()) → Segment start len elems.length →
      root (packPart .vec unit ((elems.drop start).take len)) y →
      FramedAt F root (.collection .vec elems rest) [.segment start len]
        (.collection .vec (elems.take start ++ splice ⟨.vec, unit⟩ y ++ elems.drop (start + len)) rest)

/-- **Forgetting the address gives a framed step.** -/
theorem framed_of_framedAt {F : FrameSet} {root : Pattern → Pattern → Prop} {s t : Pattern}
    {p : Address} (step : FramedAt F root s p t) : Framed F root s t := by
  induction step with
  | root contracts => exact .root contracts
  | argument frame at' _ ih => exact .argument frame at' ih
  | port avoid frame at' binder _ ih => exact .port avoid frame at' binder ih
  | consume frame at' _ ih => exact .element frame at' ih
  | keep frame at' _ ih => exact .keep frame at' ih
  | group frame unordered cut contracts => exact .group frame unordered cut contracts
  | segment frame segment contracts => exact .segment frame segment contracts

/-! ## Swapping two names -/

/-- Swap two names. -/
def swapName (a b x : String) : String := if x = a then b else if x = b then a else x

theorem swapName_left (a b : String) : swapName a b a = b := by simp [swapName]

theorem swapName_of_ne {a b x : String} (ha : x ≠ a) (hb : x ≠ b) : swapName a b x = x := by
  simp [swapName, ha, hb]

/-- **Renaming free names commutes with opening a binder.** -/
theorem renameFVars_openBVar (σ : String → String) (u : Pattern) (p : Pattern) :
    ∀ k : Nat, renameFVars σ (openBVar k u p) = openBVar k (renameFVars σ u) (renameFVars σ p) := by
  induction p using Pattern.inductionOn with
  | hbvar n =>
      intro k
      simp only [openBVar, renameFVars]
      split <;> simp [renameFVars]
  | hfvar x => intro k; simp [openBVar, renameFVars]
  | happly c args ih =>
      intro k
      simp only [openBVar, renameFVars, List.map_map]
      congr 1
      exact List.map_congr_left fun q hq => ih q hq k
  | hlambda nm body ih => intro k; simp only [openBVar, renameFVars]; rw [ih]
  | hmultiLambda n nms body ih => intro k; simp only [openBVar, renameFVars]; rw [ih]
  | hsubst body repl ihb ihr => intro k; simp only [openBVar, renameFVars]; rw [ihb, ihr]
  | hcollection ct elems rest ih =>
      intro k
      simp only [openBVar, renameFVars, List.map_map]
      congr 1
      exact List.map_congr_left fun q hq => ih q hq k

/-- **Renaming free names commutes with opening a binder's variables at names.** -/
theorem renameFVars_openNames (σ : String → String) :
    ∀ (xs : List String) (d : Nat) (p : Pattern),
      renameFVars σ (openNames d xs p) = openNames d (xs.map σ) (renameFVars σ p)
  | [], _, _ => rfl
  | x :: xs, d, p => by
      simp only [openNames, List.map_cons, renameFVars_openBVar, renameFVars_openNames σ xs]
      simp [renameFVars]

/-- Renaming free names keeps a binder, with its body renamed. -/
theorem binderOf_renameFVars (σ : String → String) {b body : Pattern} {n : Nat}
    (binder : binderOf b = some (n, body)) : binderOf (renameFVars σ b) = some (n, renameFVars σ body) := by
  rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩ <;> simp [renameFVars]

theorem renameFVars_withBody (σ : String → String) {b body : Pattern} {n : Nat}
    (binder : binderOf b = some (n, body)) (body' : Pattern) :
    renameFVars σ (withBody b body') = withBody (renameFVars σ b) (renameFVars σ body') := by
  rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩ <;> simp [renameFVars]

/-- **Renaming free names commutes with reading a part.** -/
theorem renameFVars_packPart (σ : String → String) (ct : CollType) (unit : Option String) :
    ∀ xs : List Pattern,
      renameFVars σ (packPart ct unit xs) = packPart ct unit (xs.map (renameFVars σ))
  | [] => by cases unit <;> simp [packPart, renameFVars]
  | [_] => rfl
  | _ :: _ :: _ => by simp [packPart, renameFVars]

/-- **Renaming free names commutes with merging a contractum.** -/
theorem splice_renameFVars (σ : String → String) (law : Laws) (y : Pattern) :
    (splice law y).map (renameFVars σ) = splice law (renameFVars σ y) := by
  cases y with
  | collection ct ys rest =>
      cases rest with
      | none => by_cases same : ct = law.kind <;> simp [splice, renameFVars, same]
      | some r => simp [splice, renameFVars]
  | apply label args =>
      cases args with
      | nil => by_cases unit : law.unit = some label <;> simp [splice, renameFVars, unit]
      | cons a as => simp [splice, renameFVars]
  | _ => simp [splice, renameFVars]

/-- **A renaming that fixes a pattern's free names fixes the pattern.** -/
theorem renameFVars_fresh (σ : String → String) (p : Pattern) :
    (∀ x ∈ freeVars p, σ x = x) → renameFVars σ p = p := by
  induction p using Pattern.inductionOn with
  | hbvar n => intro _; simp [renameFVars]
  | hfvar x => intro fixes; simp [renameFVars, fixes x (by simp [freeVars])]
  | happly c args ih =>
      intro fixes
      simp only [renameFVars]
      congr 1
      exact (List.map_congr_left (g := id) fun q hq => ih q hq fun x hx =>
        fixes x (by simp only [freeVars]; exact List.mem_flatMap.mpr ⟨q, hq, hx⟩)).trans (List.map_id _)
  | hlambda nm body ih =>
      intro fixes
      simp only [renameFVars]
      rw [ih fun x hx => fixes x (by simpa [freeVars] using hx)]
  | hmultiLambda n nms body ih =>
      intro fixes
      simp only [renameFVars]
      rw [ih fun x hx => fixes x (by simpa [freeVars] using hx)]
  | hsubst body repl ihb ihr =>
      intro fixes
      simp only [renameFVars]
      rw [ihb fun x hx => fixes x (by simp [freeVars, hx]),
        ihr fun x hx => fixes x (by simp [freeVars, hx])]
  | hcollection ct elems rest ih =>
      intro fixes
      simp only [renameFVars]
      congr 1
      exact (List.map_congr_left (g := id) fun q hq => ih q hq fun x hx =>
        fixes x (by simp only [freeVars]; exact List.mem_flatMap.mpr ⟨q, hq, hx⟩)).trans (List.map_id _)

/-- A name outside any finite list of names. -/
theorem exists_fresh (L : List String) : ∃ x, x ∉ L := by
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset L.toFinset
  exact ⟨x, fun mem => hx (List.mem_toFinset.mpr mem)⟩

/-- `n` distinct names outside any finite list of names. -/
theorem exists_fresh_names : ∀ (n : Nat) (L : List String),
    ∃ xs : List String, xs.length = n ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∉ L
  | 0, _ => ⟨[], rfl, .nil, by simp⟩
  | n + 1, L => by
      obtain ⟨x, hx⟩ := exists_fresh L
      obtain ⟨xs, length, nodup, fresh⟩ := exists_fresh_names n (x :: L)
      refine ⟨x :: xs, by simp [length], List.nodup_cons.mpr ⟨fun member => ?_, nodup⟩, ?_⟩
      · exact (fresh x member) (List.mem_cons_self ..)
      · intro y member
        rcases List.mem_cons.mp member with rfl | member
        · exact hx
        · exact fun inL => fresh y member (List.mem_cons_of_mem _ inL)

/-! ## Name-generic rules and frames -/

/-- **A name-generic relation**: it commutes with swapping two names. -/
def Equivariant (R : Pattern → Pattern → Prop) : Prop :=
  ∀ a b r r', R r r' → R (renameFVars (swapName a b) r) (renameFVars (swapName a b) r')

/-- The literal names fixed by a theory may occur in values. A fresh
opening can range over the complement of this finite support. -/
def SupportedBy (literals : List String) (R : Pattern → Pattern → Prop) : Prop :=
  ∀ a b, a ∉ literals → b ∉ literals →
    ∀ r r', R r r' → R (renameFVars (swapName a b) r) (renameFVars (swapName a b) r')

theorem Equivariant.supportedBy {R} (h : Equivariant R) (literals : List String) :
    SupportedBy literals R :=
  fun a b _ _ => h a b

/-- **Name-generic frames**: no guard reads a name. -/
structure FrameSet.Equivariant (F : FrameSet) : Prop where
  argument : ∀ a b c args i,
    F.argument () c (args.map (renameFVars (swapName a b))) i = F.argument () c args i
  port : ∀ a b c args i, F.port () c (args.map (renameFVars (swapName a b))) i = F.port () c args i
  element : ∀ a b ct elems rest i,
    F.element () ct (elems.map (renameFVars (swapName a b))) rest i = F.element () ct elems rest i
  group : ∀ a b ct elems rest,
    F.group () ct (elems.map (renameFVars (swapName a b))) rest = F.group () ct elems rest

/-- **The frames a language declares read no names**: only the arity of an application. -/
theorem declared_equivariant (lang : LanguageDef.Source) : (FrameSet.declared lang).Equivariant :=
  ⟨fun _ _ _ _ _ => by simp [FrameSet.declared], fun _ _ _ _ _ => by simp [FrameSet.declared],
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem arguments_equivariant : FrameSet.arguments.Equivariant :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-! ## Evaluation declarations read no names -/

section Declarations

variable (d : Declaration TermView.ofPattern) (σ : String → String)

/-- Renaming free names keeps a term's head, so whether it is a value. -/
theorem isValue_renameFVars (t : Pattern) : d.isValue (renameFVars σ t) = d.isValue t := by
  cases t <;> simp [renameFVars, Declaration.isValue, TermView.ofPattern]

theorem reached_renameFVars (args : List Pattern) (q : Nat) :
    ∀ order : List Nat, FrameSet.reached d (args.map (renameFVars σ)) q order =
      FrameSet.reached d args q order
  | [] => rfl
  | first :: later => by
      simp only [FrameSet.reached, List.getElem?_map, Option.any_map, reached_renameFVars args q later]
      congr 2
      cases args[first]? <;> simp [isValue_renameFVars]

/-- **A declaration's frames read no names.** -/
theorem ofDeclaration_equivariant : (FrameSet.ofDeclaration d).Equivariant :=
  ⟨fun a b c args i => by simp only [FrameSet.ofDeclaration, reached_renameFVars],
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- Renaming free names keeps a term ready. -/
theorem ready_renameFVars (t : Pattern) : d.Ready (renameFVars σ t) ↔ d.Ready t := by
  cases t with
  | apply c args =>
      simp only [Declaration.Ready, renameFVars, TermView.ofPattern, Option.some.injEq, Prod.mk.injEq,
        and_imp]
      constructor
      · intro ready c' args' same same' q member
        subst same same'
        obtain ⟨v, at', value⟩ := ready _ _ rfl rfl q member
        rw [List.getElem?_map] at at'
        obtain ⟨w, at'', rfl⟩ := Option.map_eq_some_iff.mp at'
        exact ⟨w, at'', by rwa [isValue_renameFVars] at value⟩
      · intro ready c' args' same same' q member
        subst same same'
        obtain ⟨v, at', value⟩ := ready _ _ rfl rfl q member
        exact ⟨renameFVars σ v, by rw [List.getElem?_map, at']; rfl, by rw [isValue_renameFVars]; exact value⟩
  | _ => simp [Declaration.Ready, renameFVars, TermView.ofPattern]

/-- **A declaration's contraction at ready terms is name-generic** when its root contraction is. -/
theorem readyRoot_equivariant {root : Pattern → Pattern → Prop} (generic : Equivariant root) :
    Equivariant (fun r r' => d.Ready r ∧ root r r') :=
  fun a b _ _ ⟨ready, rooted⟩ => ⟨(ready_renameFVars d _ _).mpr ready, generic a b _ _ rooted⟩

end Declarations

/-- **Swapping two names carries an addressed step along its address.** -/
theorem framedAt_swap_of {F : FrameSet} {root : Pattern → Pattern → Prop} (frames : F.Equivariant)
    {a b : String}
    (generic : ∀ r r', root r r' →
      root (renameFVars (swapName a b) r) (renameFVars (swapName a b) r'))
    {s t : Pattern} {p : Address}
    (step : FramedAt F root s p t) :
    FramedAt F root (renameFVars (swapName a b) s) p (renameFVars (swapName a b) t) := by
  induction step with
  | root contracts => exact .root (generic _ _ contracts)
  | argument frame at' _ ih =>
      simp only [renameFVars]
      rw [List.map_set]
      exact .argument (by rw [frames.argument]; exact frame) (by rw [List.getElem?_map, at']; rfl) ih
  | @port c args i bnd n body body' p opened avoid frame at' binder _ ih =>
      have source : renameFVars (swapName a b) (.apply c args) =
          .apply c (args.map (renameFVars (swapName a b))) := by
        simp [renameFVars]
      have result : renameFVars (swapName a b) (.apply c (args.set i (withBody bnd body'))) =
          .apply c ((args.map (renameFVars (swapName a b))).set i
            (withBody (renameFVars (swapName a b) bnd) (renameFVars (swapName a b) body'))) := by
        simp only [renameFVars, List.map_set, renameFVars_withBody _ binder]
      rw [source, result]
      refine .port (body := renameFVars (swapName a b) body) (opened := opened) (a :: b :: avoid) ?_ ?_
        (binderOf_renameFVars _ binder) (fun xs length nodup fresh => ?_)
      · rw [frames.port]
        exact frame
      · rw [List.getElem?_map, at']
        rfl
      · have avoids : ∀ x ∈ xs, x ≠ a ∧ x ≠ b ∧ x ∉ avoid := fun x member => by
          simpa only [List.mem_cons, not_or] using fresh x member
        have fixed : xs.map (swapName a b) = xs :=
          (List.map_congr_left fun x member =>
            swapName_of_ne (avoids x member).1 (avoids x member).2.1).trans (List.map_id _)
        have moved := ih xs length nodup fun x member => (avoids x member).2.2
        rw [renameFVars_openNames, renameFVars_openNames, fixed] at moved
        exact moved
  | consume frame at' _ ih =>
      simp only [renameFVars]
      rw [List.map_set]
      exact .consume (by rw [frames.element]; exact frame) (by rw [List.getElem?_map, at']; rfl) ih
  | keep frame at' _ ih =>
      simp only [renameFVars, List.map_cons]
      exact .keep (by rw [frames.element]; exact frame) (by rw [List.getElem?_map, at']; rfl) ih
  | @group ct elems rest unit codes y frame unordered cut contracts =>
      have moved := generic _ _ contracts
      rw [renameFVars_packPart, ← partOf_map] at moved
      have result : renameFVars (swapName a b) (.collection ct (splice ⟨ct, unit⟩ y ++ restOf codes elems) rest) =
          .collection ct (splice ⟨ct, unit⟩ (renameFVars (swapName a b) y) ++
            restOf codes (elems.map (renameFVars (swapName a b)))) rest := by
        simp only [renameFVars, List.map_append, splice_renameFVars, restOf_map]
      have source : renameFVars (swapName a b) (.collection ct elems rest) =
          .collection ct (elems.map (renameFVars (swapName a b))) rest := by
        simp [renameFVars]
      rw [source, result]
      exact .group (by rw [frames.group]; exact frame) unordered (by rwa [List.length_map]) moved
  | @segment elems rest unit start len y frame segment contracts =>
      have moved := generic _ _ contracts
      rw [renameFVars_packPart, List.map_take, List.map_drop] at moved
      have result : renameFVars (swapName a b)
          (.collection .vec (elems.take start ++ splice ⟨.vec, unit⟩ y ++ elems.drop (start + len)) rest) =
          .collection .vec ((elems.map (renameFVars (swapName a b))).take start ++
            splice ⟨.vec, unit⟩ (renameFVars (swapName a b) y) ++
            (elems.map (renameFVars (swapName a b))).drop (start + len)) rest := by
        simp only [renameFVars, List.map_append, splice_renameFVars, List.map_take, List.map_drop]
      have source : renameFVars (swapName a b) (.collection .vec elems rest) =
          .collection .vec (elems.map (renameFVars (swapName a b))) rest := by
        simp [renameFVars]
      rw [source, result]
      exact .segment (by rw [frames.group]; exact frame) (by rwa [List.length_map]) moved

theorem framedAt_swap {F : FrameSet} {root : Pattern → Pattern → Prop} (frames : F.Equivariant)
    (generic : Equivariant root) (a b : String) {s t : Pattern} {p : Address}
    (step : FramedAt F root s p t) :
    FramedAt F root (renameFVars (swapName a b) s) p (renameFVars (swapName a b) t) :=
  framedAt_swap_of frames (generic a b) step

/-- Below a binder the names already moved (`done`) stay, and each next
name `x` is swapped with its target `y`. Both names avoid the literals. -/
theorem framedAt_rename_away {F : FrameSet} {root : Pattern → Pattern → Prop} (frames : F.Equivariant)
    {literals : List String} (generic : SupportedBy literals root)
    {body body' : Pattern} {p : Address} :
    ∀ (done xs ys : List String), xs.length = ys.length → xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∉ ys) →
      (∀ z ∈ done, z ∉ xs ∧ z ∉ ys) → (∀ x ∈ xs ++ ys, x ∉ freeVars body ∧ x ∉ freeVars body') →
      (∀ x ∈ xs ++ ys, x ∉ literals) →
      FramedAt F root (openNames 0 (done ++ xs) body) p (openNames 0 (done ++ xs) body') →
      FramedAt F root (openNames 0 (done ++ ys) body) p (openNames 0 (done ++ ys) body')
  | _, [], [], _, _, _, _, _, _, _, step => step
  | done, x :: xs, y :: ys, length, nodupX, nodupY, apart, before, fresh, away, step => by
      obtain ⟨xNotXs, nodupXs⟩ := List.nodup_cons.mp nodupX
      obtain ⟨yNotYs, nodupYs⟩ := List.nodup_cons.mp nodupY
      have yNotXs : y ∉ xs := fun member =>
        apart y (List.mem_cons_of_mem _ member) (List.mem_cons_self ..)
      have freshX := fresh x (by simp)
      have freshY := fresh y (by simp)
      have moved := framedAt_swap_of frames
        (generic x y (away x (by simp)) (away y (by simp))) step
      rw [renameFVars_openNames, renameFVars_openNames] at moved
      have fixBody : renameFVars (swapName x y) body = body :=
        renameFVars_fresh _ body fun z hz =>
          swapName_of_ne (fun same => freshX.1 (same ▸ hz)) (fun same => freshY.1 (same ▸ hz))
      have fixBody' : renameFVars (swapName x y) body' = body' :=
        renameFVars_fresh _ body' fun z hz =>
          swapName_of_ne (fun same => freshX.2 (same ▸ hz)) (fun same => freshY.2 (same ▸ hz))
      have fixDone : done.map (swapName x y) = done :=
        (List.map_congr_left fun z member => swapName_of_ne
          (fun (same : z = x) => (before z member).1 (by rw [same]; exact List.mem_cons_self ..))
          (fun (same : z = y) => (before z member).2 (by rw [same]; exact List.mem_cons_self ..))).trans
          (List.map_id _)
      have fixXs : xs.map (swapName x y) = xs :=
        (List.map_congr_left fun z member => swapName_of_ne
          (fun (same : z = x) => xNotXs (by rw [← same]; exact member))
          (fun (same : z = y) => yNotXs (by rw [← same]; exact member))).trans (List.map_id _)
      have names : (done ++ x :: xs).map (swapName x y) = (done ++ [y]) ++ xs := by
        rw [List.map_append, List.map_cons, fixDone, fixXs, swapName_left, List.append_assoc,
          List.singleton_append]
      rw [names, fixBody, fixBody'] at moved
      have subset : ∀ z ∈ xs ++ ys, z ∈ (x :: xs) ++ y :: ys := by
        intro z member
        rcases List.mem_append.mp member with member | member
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ member)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ member)
      have rest := framedAt_rename_away frames generic (done ++ [y]) xs ys
        (by simpa using length) nodupXs nodupYs
        (fun z member hz => apart z (List.mem_cons_of_mem _ member) (List.mem_cons_of_mem _ hz))
        (fun z member => by
          rcases List.mem_append.mp member with member | member
          · exact ⟨fun hz => (before z member).1 (List.mem_cons_of_mem _ hz),
              fun hz => (before z member).2 (List.mem_cons_of_mem _ hz)⟩
          · obtain rfl := List.mem_singleton.mp member
            exact ⟨yNotXs, yNotYs⟩)
        (fun z member => fresh z (subset z member))
        (fun z member => away z (subset z member))
        moved
      simpa only [List.append_assoc, List.singleton_append] using rest
  | _, [], _ :: _, length, _, _, _, _, _, _, _ => by simp at length
  | _, _ :: _, [], length, _, _, _, _, _, _, _ => by simp at length

theorem framedAt_rename_opened {F : FrameSet} {root : Pattern → Pattern → Prop} (frames : F.Equivariant)
    (generic : Equivariant root) {body body' : Pattern} {p : Address}
    (done xs ys : List String) (length : xs.length = ys.length)
    (nodupX : xs.Nodup) (nodupY : ys.Nodup) (apart : ∀ x ∈ xs, x ∉ ys)
    (before : ∀ z ∈ done, z ∉ xs ∧ z ∉ ys)
    (fresh : ∀ x ∈ xs ++ ys, x ∉ freeVars body ∧ x ∉ freeVars body') :
    FramedAt F root (openNames 0 (done ++ xs) body) p (openNames 0 (done ++ xs) body') →
    FramedAt F root (openNames 0 (done ++ ys) body) p (openNames 0 (done ++ ys) body') :=
  framedAt_rename_away frames (generic.supportedBy []) done xs ys length nodupX nodupY
    apart before fresh (by simp)

/-- **Under name-generic rules and frames, every framed step has an address.** -/
theorem framedAt_of_framed {F : FrameSet} {root : Pattern → Pattern → Prop} (frames : F.Equivariant)
    (generic : Equivariant root) {u : Unit} {s t : Pattern}
    (step : SortedFramed F (fun _ => root) u s t) : ∃ p, FramedAt F root s p t := by
  induction step with
  | root contracts => exact ⟨[], .root contracts⟩
  | argument frame at' _ ih =>
      obtain ⟨p, inner⟩ := ih
      exact ⟨_, .argument frame at' inner⟩
  | @port u opened c args i bnd n body body' avoid frame at' binder _ ih =>
      obtain ⟨xs₀, length₀, nodup₀, fresh₀⟩ := exists_fresh_names n (avoid ++ freeVars body ++ freeVars body')
      obtain ⟨p, inner⟩ := ih xs₀ length₀ nodup₀ fun x member => by
        have := fresh₀ x member
        simp only [List.mem_append, not_or] at this
        exact this.1.1
      refine ⟨.port i :: p, .port (xs₀ ++ avoid ++ freeVars body ++ freeVars body') frame at' binder
        (fun xs length nodup fresh => ?_)⟩
      have away : ∀ x ∈ xs, x ∉ xs₀ ∧ x ∉ freeVars body ∧ x ∉ freeVars body' := fun x member => by
        have := fresh x member
        simp only [List.mem_append, not_or] at this
        exact ⟨this.1.1.1, this.1.2, this.2⟩
      have away₀ : ∀ x ∈ xs₀, x ∉ freeVars body ∧ x ∉ freeVars body' := fun x member => by
        have := fresh₀ x member
        simp only [List.mem_append, not_or] at this
        exact ⟨this.1.2, this.2⟩
      refine framedAt_rename_opened frames generic [] xs₀ xs (length₀.trans length.symm) nodup₀ nodup
        (fun x member₀ member => (away x member).1 member₀) (fun _ member => by simp at member)
        (fun x member => ?_) inner
      rcases List.mem_append.mp member with member | member
      · exact away₀ x member
      · exact (away x member).2
  | element frame at' _ ih =>
      obtain ⟨p, inner⟩ := ih
      exact ⟨_, .consume frame at' inner⟩
  | keep frame at' _ ih =>
      obtain ⟨p, inner⟩ := ih
      exact ⟨_, .keep frame at' inner⟩
  | group frame unordered cut contracts => exact ⟨_, .group frame unordered cut contracts⟩
  | segment frame segment contracts => exact ⟨_, .segment frame segment contracts⟩

/-- **The framed step is the framed step at some address**, for name-generic rules and frames. -/
theorem framed_iff_framedAt {F : FrameSet} {root : Pattern → Pattern → Prop}
    (frames : F.Equivariant) (generic : Equivariant root) {s t : Pattern} :
    Framed F root s t ↔ ∃ p, FramedAt F root s p t :=
  ⟨framedAt_of_framed frames generic, fun ⟨_, step⟩ => framed_of_framedAt step⟩

/-! ## Axiom audit -/

#print axioms framed_of_framedAt
#print axioms renameFVars_openBVar
#print axioms renameFVars_fresh
#print axioms declared_equivariant
#print axioms renameFVars_openNames
#print axioms splice_renameFVars
#print axioms framedAt_swap
#print axioms framedAt_rename_opened
#print axioms framedAt_of_framed
#print axioms framed_iff_framedAt
#print axioms ofDeclaration_equivariant
#print axioms readyRoot_equivariant

end Mettapedia.GSLT.Control
