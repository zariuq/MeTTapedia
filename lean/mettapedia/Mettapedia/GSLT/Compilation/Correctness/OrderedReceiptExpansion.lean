module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionJoins

/-!
# Typed continuations with independently selected receiving blocks

Each intermediate event can have a different ordered list of final
commitments. The continuation specifies their common exterior action
on terms and sorts. Its projected proof and every retained receipt
are computed by composition of the actual selected maps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known)

open ContextualReduction (Judgment)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext HasType)

structure Continuation (I J R : Type) where
  term : Pattern → Pattern
  natural : Control.SyntaxAction term
  types : TypeExpr → TypeExpr
  free : FreeTypeContext
  ambient : List TypeExpr
  entries : Entry I J → List (Entry J R)

variable {I J R : Type}

def Entry.comp (d : Entry I J) (e : Entry J R) : Entry I R :=
  ⟨d.phase.comp e.phase,e.site ∘ d.site,e.input,e.output⟩

namespace Continuation

variable (k : Continuation I J R)

def path (e : Entry I J) : Path J R := ⟨k.term,k.natural,k.entries e⟩

def expand (p : Path I J) : Path I R :=
  ⟨k.term ∘ p.term,p.natural.comp k.natural,
    p.entries.flatMap fun e => (k.entries e).map e.comp⟩

def question (q : Judgment) : Judgment := ⟨k.free,k.ambient,k.types q.input,k.types q.output⟩

def atEntry (e : Entry I J) : Judgment := ⟨k.free,k.ambient,k.types e.input,k.types e.output⟩

theorem phases (p : Path I J) :
    (k.expand p).erase.phases =
      p.entries.flatMap fun d => ((k.path d).erase.phases.map d.phase.comp) := by
  simp only [expand,Path.erase,List.map_flatMap,path,List.map_map,Function.comp_def,Entry.comp]

theorem steps (p : Path I J) (c : Call) :
    (k.expand p).erase.steps c =
      p.entries.flatMap fun e => (k.path e).erase.steps (e.phase.send c) := by
  rw [Interpretation.steps,phases,List.map_flatMap]
  apply List.flatMap_congr
  intro d _
  rw [List.map_map,Interpretation.steps]
  exact List.map_congr_left fun e _ => Phase.send_comp _ _ _

theorem wire_append (a b c : TypeExpr) (ps qs : List (Entry I J))
    (first : wired b a ps) (last : wired c b qs) : wired c a (ps ++ qs) := by
  induction ps generalizing a with
  | nil =>
    have eq : a = b := of_decide_eq_true first
    subst a;exact last
  | cons p ps ih =>
    rw [wired,Bool.and_eq_true] at first
    rw [List.cons_append,wired,Bool.and_eq_true]
    exact ⟨first.1,ih _ first.2⟩

theorem wire_map (d : Entry I J) (a b : TypeExpr) (es : List (Entry J R))
    (good : wired b a es) : wired b a (es.map d.comp) := by
  induction es generalizing a with
  | nil => exact good
  | cons e es ih =>
    rw [wired,Bool.and_eq_true] at good
    rw [List.map_cons,wired,Bool.and_eq_true]
    exact ⟨good.1,ih _ good.2⟩

theorem wire_all (ps : List (Entry I J)) (a b : TypeExpr)
    (first : wired b a ps)
    (next : ∀ d ∈ ps, wired (k.types d.output) (k.types d.input) (k.entries d)) :
    wired (k.types b) (k.types a) (ps.flatMap fun e => (k.entries e).map e.comp) := by
  induction ps generalizing a with
  | nil =>
    have eq : a = b := of_decide_eq_true first
    subst a
    simp [wired]
  | cons d ps ih =>
    rw [wired,Bool.and_eq_true,decide_eq_true_eq] at first
    rw [List.flatMap_cons,← first.1]
    exact wire_append _ _ _ _ _ (wire_map _ _ _ _ (next d List.mem_cons_self))
      (ih _ first.2 (fun _ m => next _ (List.mem_cons_of_mem _ m)))

end Continuation

variable {L K M : LanguageDef.Source} {S : Sites L} {T : Sites K} {U : Sites M}
    {X Y Z : Setoid Pattern} {E F G : RelationEnv} {a : Request S.Site}
    {q : Judgment} {p : Path S.Site T.Site} {k : Continuation S.Site T.Site U.Site}

theorem Entry.composed (k : Continuation S.Site T.Site U.Site)
    {d : Entry S.Site T.Site} (e : Entry T.Site U.Site) (ok : Consistent S T a q d) :
    (d.comp e).request (index S) a (k.question q) =
      e.request (index T) (d.request (index S) a q) (k.atEntry d) := by
  have observed : d.phase.Projects (index S) (index T) d.site a.proof := ok
  simp only [Entry.request,Entry.comp,Phase.compose_local _ _ _ _ _ _ _ observed]
  rfl

theorem Consistent.comp {d : Entry S.Site T.Site} {e : Entry T.Site U.Site}
    (ok : Consistent S T a q d)
    (next : Consistent T U (d.request (index S) a q) (k.atEntry d) e) :
    Consistent S U a (k.question q) (d.comp e) := by
  rw [Consistent,Entry.composed k e ok,next,ok,Entry.comp]
  exact (Phase.tree_comp d.phase e.phase _).symm

def Continues (F : RelationEnv) (S : Sites L) (T : Sites K) (G : RelationEnv)
    (U : Sites M) (Y Z : Setoid Pattern)
    (a : Request S.Site) (q : Judgment) (p : Path S.Site T.Site)
    (k : Continuation S.Site T.Site U.Site) :=
  ∀ d ∈ p.entries, Accepted F T G U Y Z (d.request (index S) a q) (k.atEntry d) (k.path d)

theorem Continues.images (h : Continues F S T G U Y Z a q p k)
    (left : Accepted E S F T X Y a q p) :
    ∀ e ∈ (k.expand p).entries, Consistent S U a (k.question q) e ∧
      Ready G U Z (e.request (index S) a (k.question q)) := by
  intro u mem
  obtain ⟨d,hd,part⟩ := List.mem_flatMap.mp mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp part
  have same := (left.2.2.2.2.2.2 _ hd).1
  obtain ⟨aligned,valid⟩ := (h d hd).2.2.2.2.2.2 e he
  rw [Entry.composed k e same]
  exact ⟨same.comp aligned,valid⟩

theorem Continues.coverage (h : Continues F S T G U Y Z a q p k)
    (left : Accepted E S F T X Y a q p) :
    Covers (index S) (k.expand p).erase a.proof := by
  intro ps required
  obtain ⟨d,part,used⟩ := coverage_forward left.2.2.2.2.2.1.1 ps required
  obtain ⟨f,member,rfl⟩ := List.mem_map.mp part
  have same : f.phase.Projects (index S) (index T) f.site a.proof :=
    (left.2.2.2.2.2.2 f member).1
  obtain ⟨qs,moved,pull⟩ := transfer required used same
  obtain ⟨e,he,active⟩ := coverage_forward (h f member).2.2.2.2.2.1.1 qs moved
  rw [Continuation.phases]
  exact ⟨_,List.mem_flatMap.mpr ⟨f,member,List.mem_map_of_mem he⟩,pull _ active⟩

#print axioms Entry.composed
#print axioms Continues.images
#print axioms Continues.coverage

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
