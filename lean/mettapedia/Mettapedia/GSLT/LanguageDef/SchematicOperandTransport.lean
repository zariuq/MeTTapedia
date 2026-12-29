module

public import Mettapedia.GSLT.LanguageDef.SchematicPassageNaturality

/-!
# Transporting computed arguments at an occurrence

The distinguished application constructor in an operand is syntax.
An ordinary constructor may neither acquire this role nor lose it.
Absence of the corresponding test at ordinary data occurrences does
not justify such a change in an operand.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open StructuralRenamingSemantics (mapBindings)
open SymbolMapSimulation (lookup_mapBindings)

def Supports {α β : Type} (f : α → β) (x : Option α) (y : Option β) : Prop :=
  ∀ ⦃a⦄, x = some a → y = some (f a)

namespace Supports

variable {α β γ δ : Type} {x : Option α} {y : Option β} {f : α → β} {g : γ → δ}

theorem bind {u : α → Option γ} {v : β → Option δ}
    (h : Supports f x y) (each : ∀ a, Supports g (u a) (v (f a))) :
    Supports g (x.bind u) (y.bind v) := by
  intro b ok
  obtain ⟨a,seen,read⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨_,h seen,each a read⟩

theorem map {u : α → γ} {v : β → δ}
    (h : Supports f x y) (each : ∀ a, v (f a) = g (u a)) :
    Supports g (x.map u) (y.map v) := by
  intro b ok
  obtain ⟨a,seen,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Option.map_eq_some_iff.mpr ⟨_,h seen,each a⟩

theorem cons {xs : Option (List α)} {ys : Option (List β)} (h : Supports f x y)
    (tail : Supports (List.map f) xs ys) :
    Supports (List.map f) (x.bind fun a => xs.bind fun l => some (a::l))
      (y.bind fun b => ys.bind fun l => some (b::l)) := by
  refine h.bind fun _ => tail.bind fun _ => ?_
  intro _ eq
  cases eq
  rfl

theorem pure {a : α} {b : β} (eq : f a = b) : Supports f (some a) (some b) := by
  intro z h
  cases h
  exact congrArg some eq.symm

theorem list {u : α → Option γ} {v : β → Option δ}
    (h : ∀ x, Supports g (u x) (v (f x))) (xs : List α) :
    Supports (List.map g) (xs.mapM u) ((xs.map f).mapM v) := by
  induction xs with
  | nil => intro _ eq; cases eq; rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.map_cons,List.mapM_cons]
    exact (h a).cons ih

end Supports

def Reserved (s : LanguageDefSymbolMap) : Prop :=
  ∀ c, (s.constructor c == Pattern.evalHead) = (c == Pattern.evalHead)

variable {s : LanguageDefSymbolMap} {f g : Frame} (m : Frames s f g) (role : Reserved s)

theorem spread {x y : Option Pattern} (s : LanguageDefSymbolMap) (k : CollType)
    (ok : Supports (mapPattern s) x y) :
    let extract := fun o : Option Pattern => do
      let .collection kind values none ← o | none
      if kind == k then return values else none
    Supports (List.map (mapPattern s)) (extract x) (extract y) := by
  intro extract
  refine ok.bind ?_
  intro a
  cases a <;> try exact fun _ impossible => by cases impossible
  rename_i kind vals rest
  cases rest with
  | some => exact fun _ impossible => by cases impossible
  | none =>
    simp only [mapPattern,mapPatternList_eq_map]
    split
    · intro _ h
      cases h
      rfl
    · exact fun _ impossible => by cases impossible

include m in
theorem Frames.splice (bs d k x) :
    Supports (List.map (mapPattern s)) (f.splice bs d k x) (g.splice (mapBindings s bs) d k x) := by
  cases x with
  | none => intro _ eq; cases eq; rfl
  | some x => exact spread s k (fun _ => m.call bs d x [])

include m in
theorem Frames.splice_map (bs d k x) :
    g.splice (mapBindings s bs) d k x = (f.splice bs d k x).map (List.map (mapPattern s)) := by
  cases x with
  | none => rfl
  | some x =>
    have sent := m.call_map bs d x []
    rw [List.map_nil] at sent
    simp only [Frame.splice, sent]
    cases f.call bs d x [] with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      rename_i actual values rest
      cases rest with
      | some => rfl
      | none =>
        simp only [Option.map_some, Option.bind_some, mapPattern, mapPatternList_eq_map, closedElements]
        split <;> rfl

mutual
theorem Frames.expression_map (m : Frames s f g) (role : Reserved s) (bs : Bindings) (d : Nat) :
    ∀ p : Pattern, g.expression (mapBindings s bs) d (mapPattern s p) =
      (f.expression bs d p).map (mapPattern s)
  | .fvar x => m.call_map bs d x []
  | .bvar _ => rfl
  | .lambda _ t => by
    simp only [Frame.expression,mapPattern,Frames.expression_map m role bs]
    cases f.expression bs (d+1) t <;> rfl
  | .multiLambda k _ t => by
    simp only [Frame.expression,mapPattern,Frames.expression_map m role bs]
    cases f.expression bs (d+k) t <;> rfl
  | .subst t u => by
    simp only [Frame.expression,mapPattern,Frames.expression_map m role bs]
    cases f.expression bs (d+1) t <;> cases f.expression bs d u <;>
      simp
  | .collection k xs rest => by
    simp only [mapPattern,mapPatternList_eq_map,Frame.expression,Frames.expressions_map m role bs,
      m.splice_map]
    cases f.expressions bs d xs <;> cases f.splice bs d k rest <;>
      simp [mapPattern,mapPatternList_eq_map]
  | .apply op args => by
    have regular : (g.expressions (mapBindings s bs) d (args.map (mapPattern s))).map
          (.apply (s.constructor op)) =
        ((f.expressions bs d args).map (.apply op)).map (mapPattern s) := by
      rw [Frames.expressions_map m role bs]
      cases f.expressions bs d args <;> simp [mapPattern,mapPatternList_eq_map]
    cases args with
    | nil => exact regular
    | cons t ts =>
      simp only [mapPattern,mapPatternList_eq_map,List.map_cons]
      cases t <;> try exact regular
      rename_i x
      simp only [Frame.expression,mapPattern,role op]
      split
      · rw [Frames.expressions_map m role bs]
        cases f.expressions bs d ts with
        | none => rfl
        | some ys => exact m.call_map bs d x ys
      · exact regular
termination_by structural p => p

theorem Frames.expressions_map (m : Frames s f g) (role : Reserved s) (bs : Bindings) (d : Nat) :
    ∀ xs : List Pattern, g.expressions (mapBindings s bs) d (xs.map (mapPattern s)) =
      (f.expressions bs d xs).map (List.map (mapPattern s))
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons,Frame.expressions,Frame.expressions,Frames.expression_map m role,
      Frames.expressions_map m role]
    cases f.expression bs d x <;> cases f.expressions bs d xs <;> rfl
termination_by structural xs => xs
end

include m role in
theorem Frames.expression (bs : Bindings) (d : Nat) (p : Pattern) :
    Supports (mapPattern s) (f.expression bs d p) (g.expression (mapBindings s bs) d (mapPattern s p)) := by
  intro t read
  rw [m.expression_map role, read]
  rfl

include m role in
theorem Frames.expressions (bs : Bindings) (d : Nat) (xs : List Pattern) :
    Supports (List.map (mapPattern s)) (f.expressions bs d xs)
      (g.expressions (mapBindings s bs) d (xs.map (mapPattern s))) := by
  intro ts read
  rw [m.expressions_map role, read]
  rfl

include m role in
theorem Frames.resolve_map (bs : Bindings) (p : Passage) :
    g.resolveUse (mapBindings s bs) (passage s p) = passage s (f.resolveUse bs p) := by
  cases p with
  | apply ds d args e operands outer =>
    simp only [passage,Frame.resolveUse,m.expressions_map role]
    cases f.expressions bs e operands <;> simp [extra]
  | _ => rfl

include m role in
theorem Frames.resolve (bs : Bindings) (p : Passage) {x y : Pattern}
    (ok : (f.resolveUse bs p).act x = some y) :
    (g.resolveUse (mapBindings s bs) (passage s p)).act (mapPattern s x) = some (mapPattern s y) := by
  rw [m.resolve_map role, act_map, ok]
  rfl

include m role in
theorem Frames.sending_map (port bs x path d) (v : Pattern) :
    (g.sending (mapBindings s bs) port x path d).act (mapPattern s v) =
      ((f.sending bs port x path d).act v).map (mapPattern s) := by
  simp only [Frame.sending,Frame.forward,m.address.usage m.sites,m.resolve_map role,act_map]

include m role in
theorem Frames.sending (port bs x path d) :
    ∀ v, Supports (mapPattern s) ((f.sending bs port x path d).act v)
      ((g.sending (mapBindings s bs) port x path d).act (mapPattern s v)) := by
  intro v w ok
  rw [m.sending_map role,ok]
  rfl

include m role in
theorem Frames.compareAt (bs i) :
    Reads s (f.compareAt bs i) (g.compareAt (mapBindings s bs) i) := by
  intro x path d v w
  simp only [Frame.compareAt,lookup_mapBindings]
  cases bs.lookup x with
  | none =>
    simp only [Option.map_none,Frame.backward,m.address.usage m.sites]
    exact act s _
  | some held =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_eq_some_iff]
    rintro ⟨t,read,ok⟩
    refine ⟨_,m.sending role i bs _ _ _ _ read,?_⟩
    split at ok
    · rename_i eq
      obtain rfl := Option.some.inj ok
      rw [ite_eq_left (agrees s _ _ eq)]
    · cases ok

#print axioms Frames.expressions
#print axioms Frames.compareAt

end Mettapedia.GSLT.LanguageDef.SchematicTransport
