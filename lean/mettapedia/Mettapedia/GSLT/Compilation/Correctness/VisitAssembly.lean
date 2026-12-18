module

public import Mettapedia.GSLT.Compilation.Correctness.VisitSearch
public import Mettapedia.GSLT.Compilation.Correctness.VisitRealization

/-!
# Constructing checked observations from a receiver and its frames

Every constructor returns a typed observation of the declared language.
The receiving proof is rechecked at its actual local index. On a
binding port the selected opening and the family of fresh instances
have distinct roles. A single successful instance cannot open a port.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed

open Mettapedia.OSLF.MeTTaIL Syntax CollectionLaws
open ReferenceStep (Witness)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.GSLT.Control (Focus SortedSelection packPart binderOf withBody)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Take Cut Segment partOf restOf)
open ContextualReduction (Judgment)
open SymbolMap (Ticket)

variable (A : Stage) (i : Judgment)

abbrev Selection (x : Pattern) (p : Address) (y : Pattern) :=
  {z : Focus (Label (installed A)) // SortedSelection (frames A) Label.stated i x p y z}

namespace Selection

def root (x : Pattern) (d : Witness) (y : Pattern) (sites : List (Ticket A))
    (depth : Nat) : Option (Selection A i x [] y) :=
  let p := (⟨i,x,d,y,sites⟩ : A.Visit)
  if ok : p.verify depth then
    have observed : p.observed := ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ ok
    let label : Label (installed A) := ⟨i,d,⟨sites,SymbolMap.operational _ observed⟩⟩
    some ⟨⟨[],x,label,y⟩,.root ⟨rfl,observed⟩⟩
  else none

variable {A i} {x y : Pattern} {p : Address}

def issue (r : Selection A i x p y) : Event.emitted.obj (installed A) :=
  let e : Event (installed A) := ⟨i,x,p,r.val,y⟩
  Subtype.mk e ((replay_iff e).mpr r.property)

theorem origin (z : Selection A i x [] y) : Label.stated i x z.val.proof y := by
  obtain ⟨_,h⟩ := z
  cases h with
  | root ok => exact ok

variable (A i) (level : Nat) (c : String) (xs : List Pattern)
  (k : CollType) (tail : Option String) (n : Nat)

def argument (atArg : xs[n]? = some x) (next : ∀ j, List (Selection A j x p y)) :
    List (Selection A i (.apply c xs) (.argument n :: p) (.apply c (xs.set n y))) :=
  let menu := arguments A i c xs (xs.set n y) n
  (menu.run level).attach.flatMap fun j =>
    (next j.val).map fun child =>
      ⟨child.val,.argument (menu.sound level j.property) atArg child.property⟩

def consume (atElement : xs[n]? = some x) (next : ∀ j, List (Selection A j x p y)) :
    List (Selection A i (.collection k xs tail) (.consume n :: p)
      (.collection k (xs.set n y) tail)) :=
  let menu := elements A i k xs (xs.set n y) tail n
  (menu.run level).attach.flatMap fun j =>
    (next j.val).map fun child =>
      ⟨child.val,.consume (menu.sound level j.property) atElement child.property⟩

def keep (atElement : xs[n]? = some x) (next : ∀ j, List (Selection A j x p y)) :
    List (Selection A i (.collection .hashSet xs tail) (.keep n :: p)
      (.collection .hashSet (y::xs) tail)) :=
  let menu := elements A i .hashSet xs (y::xs) tail n
  (menu.run level).attach.flatMap fun j =>
    (next j.val).map fun child =>
      ⟨child.val,.keep (menu.sound level j.property) atElement child.property⟩

variable {b u v : Pattern} {arity : Nat} {opening : List String → Judgment}

def port (atArg : xs[n]? = some b) (shape : binderOf b = some (arity,u))
    (position : opening ∈ (ports A i c xs (xs.set n (withBody b v)) n).run level)
    (avoid names : List String)
    (all : ∀ ys, ys.length = arity → ys.Nodup → (∀ name ∈ ys, name ∉ avoid) →
      Selection A (opening ys) (openNames 0 ys u) p (openNames 0 ys v))
    (len : names.length = arity) (unique : names.Nodup) (fresh : ∀ name ∈ names, name ∉ avoid)
    (chosen : Selection A (opening names) (openNames 0 names u) p (openNames 0 names v)) :
    Selection A i (.apply c xs) (.port n :: p) (.apply c (xs.set n (withBody b v))) :=
  ⟨chosen.val.under names,.port avoid names (fun z l nd fr => (all z l nd fr).val)
    ((ports A i c xs (xs.set n (withBody b v)) n).sound level position) atArg shape
    (fun z l nd fr => (all z l nd fr).property) len unique fresh chosen.property⟩

variable {unit : Option String} {codes : List Take} {start len : Nat}

def cut (kind : k ≠ .vec) (valid : Cut (k == .hashSet) codes xs.length)
    (next : ∀ j, List (Selection A j (packPart k unit (partOf codes xs)) [] y)) :
    List (Selection A i (.collection k xs tail) [.group codes]
      (.collection k (splice ⟨k,unit⟩ y ++ restOf codes xs) tail)) :=
  let menu := groups A i k xs (splice ⟨k,unit⟩ y ++ restOf codes xs) tail unit
  (menu.run level).attach.flatMap fun j =>
    (next j.val).map fun child =>
      ⟨⟨[],_,child.val.proof,y⟩,.group (menu.sound level j.property) kind valid child.origin⟩

def segment (valid : Segment start len xs.length)
    (next : ∀ j, List (Selection A j (packPart .vec unit ((xs.drop start).take len)) [] y)) :
    List (Selection A i (.collection .vec xs tail) [.segment start len]
      (.collection .vec (xs.take start ++ splice ⟨.vec,unit⟩ y ++ xs.drop (start+len)) tail)) :=
  let menu := groups A i .vec xs
    (xs.take start ++ splice ⟨.vec,unit⟩ y ++ xs.drop (start+len)) tail unit
  (menu.run level).attach.flatMap fun j =>
    (next j.val).map fun child =>
      ⟨⟨[],_,child.val.proof,y⟩,.segment (menu.sound level j.property) valid child.origin⟩

#print axioms issue
#print axioms port

end Selection
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed
