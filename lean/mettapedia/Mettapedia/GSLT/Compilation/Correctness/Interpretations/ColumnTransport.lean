module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ColumnReduction

/-!
# Which observations a surrounding constructor can carry

An ordinary field carries equations. A marked field can also carry a
sequence of proper steps. Both preserve a stationary path, so a client
asking for equality never receives an arbitrary path as its evidence.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives SameFibre Stationary Segment Parts Level)

variable {P A B : Program} {n m : Nat} {a : ActionOf A B} {c : Column}
variable {X x Y y : P.State} {active : Bool}

/-- The two uses of a column. Fields without a movement rule still
admit replacement of provably equal arguments. -/
structure Passage (active : Bool) (x y X Y : P.State) : Prop where
  quiet : Stationary x y → Stationary X Y
  move : active → Segment x y → Segment X Y

structure Region (P : Program) : Prop where
  formed : P.root.Formed
  fixed : fixedResults P
  plain : Motion.Display.plainTerms P.root
  scalar : scalarFields P.root
  distinct : Column.distinct P.root

theorem Region.retypes (h : Region P) : P.Retypes :=
  Program.retypes_of_plain h.plain (scalar_heads h.scalar)

namespace Passage

variable {Γ : Context n} {hs : List (Call P.root.judgments n)} {s t v w : Endpoint n}
    {hs' : AtPoint P.root ⟨_,Γ,hs,s⟩} {ht : AtPoint P.root ⟨_,Γ,hs,t⟩}
    {hv : AtPoint P.root ⟨_,Γ,hs,v⟩} {hw : AtPoint P.root ⟨_,Γ,hs,w⟩}

theorem constant (fixed : Stationary X Y) : Passage active x y X Y :=
  ⟨fun _ => fixed, fun _ _ => .inr fixed⟩

theorem same (x y : P.State) : Passage active x y x y := ⟨id,fun _ => id⟩

theorem compose {s t : P.State} (first : Passage active x y s t)
    (last : Passage active s t X Y) : Passage active x y X Y :=
  ⟨fun h => last.quiet (first.quiet h),fun on h => last.move on (first.move on h)⟩

theorem display (h : Region P) (left : Alternatives P s v) (right : Alternatives P t w)
    (pass : Passage active x y ⟨_,hs'⟩ ⟨_,ht⟩) :
    Passage active x y ⟨_,hv⟩ ⟨_,hw⟩ := by
  refine ⟨fun q => (pass.quiet q).display h.retypes (fun _ => Iff.rfl) left right,?_⟩
  intro on run
  obtain ⟨k,l,r⟩ := left.together right
  exact (pass.move on run).redisplay h.plain h.scalar rfl rfl (fun _ => Iff.rfl) l r hv hw

theorem position (h : Region P) {j : Nat} (part : Parts j X x Y y)
    (room : P.Replaces j) : Passage active x y X Y :=
  ⟨fun q => q.in_position h.retypes part (one_sort h.formed h.fixed part),
   fun _ p => p.in_position h.retypes room (fun inside => one_sort h.formed h.fixed inside) part⟩

end Passage

namespace Column

theorem Opening.convert (clear : distinct P.root) (mem : c ∈ columns P.root) (o : Opening c X x Y y)
    (typed : Level X Y) (eq : P.sourceGraph.Equiv x y) : P.sourceGraph.Equiv X Y := by
  have level := o.level
  cases o with
  | @atSlot n m Γ hs v w Δ ks p q V W u z σ τ left right off inner =>
    have outer := (Program.level_iff (P := P) (x := ⟨_,V⟩) (y := ⟨_,W⟩) rfl rfl).mp typed
    have same := (Program.level_iff (P := P) (x := ⟨_,u⟩) (y := ⟨_,z⟩) rfl rfl).mp level
    obtain ⟨b,y⟩ := q
    obtain rfl : p.type = b := same
    obtain ⟨proof,seen⟩ := Program.equation_question (P := P) (x := ⟨_,u⟩) (y := ⟨_,z⟩) rfl rfl rfl
    obtain ⟨goal,asked⟩ := Program.equation_question (P := P) (x := ⟨_,V⟩) (y := ⟨_,W⟩) rfl rfl outer
    let r : P.Claim := ⟨_,proof⟩
    let s : P.Claim := ⟨_,goal⟩
    obtain ⟨j,width,atField⟩ := permission clear
      (.field Γ hs _ _ _ c mem _ _ left right off Δ ks p.type p.value y inner)
    have use := (P.congruence_iff .modulo s r j).mpr ⟨rfl,width,atField⟩
    apply (P.law_iff s asked).mpr
    refine Program.closed_by_use use fun w hw => ?_
    obtain rfl := List.mem_singleton.mp hw
    exact (P.law_iff r seen).mp eq

theorem Opening.equate (h : Region P) (mem : c ∈ columns P.root) (o : Opening c X x Y y)
    (common : SameFibre X Y) (quiet : Stationary x y) : Stationary X Y := by
  have eq := quiet.equation o.level
  cases o with
  | @atSlot n m Γ hs v w Δ ks p q V W u z σ τ left right off inner =>
    have types := (Program.sameFibre_iff (P := P) (x := ⟨_,V⟩) (y := ⟨_,W⟩) rfl rfl).mp common
    let last := Alternatives.exchange h.retypes (.computation (.symm _ _ types)) W V
    have use : Opening c (P := P) ⟨_,V⟩ ⟨_,u⟩ ⟨_,last⟩ ⟨_,z⟩ :=
      .atSlot σ τ left right off inner
    have level : Level (P := P) ⟨_,V⟩ ⟨_,last⟩ :=
      (Program.level_iff (P := P) (x := ⟨_,V⟩) (y := ⟨_,last⟩) rfl rfl).mpr rfl
    exact (Stationary.of_equation (use.convert h.distinct mem level eq)).trans h.retypes
      (.of_related h.retypes ⟨.computation types,.same _⟩)

def available (P : Program) (active : Bool) : List Column :=
  if active then
    ((List.range P.source.sites.length).filterMap (atPosition P)).filter independent
  else columns P.root

theorem Opening.passage (h : Region P) (mem : c ∈ available P active)
    (o : Opening c X x Y y) (common : SameFibre X Y) : Passage active x y X Y := by
  cases active with
  | false => exact ⟨o.equate h mem common,by intro bad; cases bad⟩
  | true =>
    obtain ⟨used,free⟩ := List.mem_filter.mp mem
    obtain ⟨j,_,sel⟩ := List.mem_filterMap.mp used
    exact Passage.position h (o.parts sel) (replaces sel free)

end Column

#print axioms Column.Opening.passage

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
