module

public import Mettapedia.GSLT.Compilation.Correctness.ModalReceiptSearch
public import Mettapedia.GSLT.Compilation.Correctness.IndFiringCoverage

/-!
# Signed observations on typed firings

At one declaration a step is a movement with its actual rule selections,
scoped conversions and ordered replies. In a filtered presentation, use
the event colimit and a comparison at a common stage. Along an ind-map,
pull back the receiving point tests. Replacing such a pullback with one
source point would silently assume reflection of equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModalReceipts

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes
open Mettapedia.GSLT.ProofRelevant (StepEvidence)
open IndexedOperational
open DependentGuardStageTransport SharedStage

variable {S T : GSLT.{0}}

/-- At a positive literal retain the conversion certificate. A negative
literal needs an actual separation argument, even at finite depth. -/
def points (E : StepEvidence S) (f : EquationRespectingMap S T)
    (Code : T.Term → T.Term → Type) (exactCode : ∀ x y, Nonempty (Code x y) ↔ T.Equiv x y) :
    Readings S T.Term where
  valuation a := f.pullback (point T a)
  Literal a x b := if b then Code (f.toFun x) a else PLift (¬ T.Equiv (f.toFun x) a)
  valid := by
    intro a x b h
    cases b
    · exact iff_of_false h.down (by decide)
    · exact iff_of_true ((exactCode ..).mp ⟨h⟩) rfl
  Edge x := Σ y, E.Evidence x y
  target e := e.1
  checked e := E.erase e.2

theorem points_supplied (E : StepEvidence S) (f : EquationRespectingMap S T)
    (Code : T.Term → T.Term → Type) (exactCode : ∀ x y, Nonempty (Code x y) ↔ T.Equiv x y) :
    Supplied (points E f Code exactCode) where
  literal a x b h := by
    cases b
    · exact ⟨⟨fun eq => nomatch h.mp eq⟩⟩
    · exact (exactCode ..).mpr (h.mpr rfl)
  step x y h := by
    obtain ⟨e⟩ := E.witness h
    exact ⟨⟨y,e⟩,rfl⟩

/-- Singletons pull back to singletons of the indicated source
representative exactly when classes do not collapse. -/
theorem point_pullback_iff (f : EquationRespectingMap S T) :
    (∀ a, f.pullback (point T (f.toFun a)) = point S a) ↔ Function.Injective f.onClasses := by
  constructor
  · intro h a b
    induction a using Quotient.inductionOn with
    | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
    intro eq
    apply Quotient.sound
    change point S b a
    rw [← h]
    exact Quotient.exact eq
  · intro h a
    apply Subtype.ext
    funext x
    apply propext
    change T.Equiv (f.toFun x) (f.toFun a) ↔ S.Equiv x a
    exact ⟨fun eq => Quotient.exact (h (a₁ := Quotient.mk S.equations x)
      (a₂ := Quotient.mk S.equations a) (Quotient.sound eq)),f.map_equiv⟩

noncomputable section

section Transport

universe u v w

variable {Atom : Type u} {A : Readings.{u,v} S Atom} {B : Readings.{u,w} T Atom}

/-- The finite support of a signed proof records proofs of literals,
individual edge occurrences and the states visited exhaustively. -/
inductive Receipt.Use (R : Readings.{u,v} S Atom) : Type (max u v)
  | literal {a x b} (cert : R.Literal a x b)
  | edge {x} (e : R.Edge x)
  | coverage (x : S.Term) (rows : List (R.Edge x)) (closed : Covers R rows)

/-- A selector applies only to coverage rows. A decisive witness is
always required, even if its image is an empty or a longer path. -/
abbrev Receipt.Selector (R : Readings.{u,v} S Atom) := ∀ {x}, R.Edge x → Bool

def Receipt.uses (keep : Receipt.Selector A) {p : Question Atom} {x : S.Term} {b : Bool} (r : Receipt A p x b) :
    List (Receipt.Use A) := by
  induction r with
  | top => exact []
  | atom cert => exact [.literal cert]
  | both _ _ l r => exact l ++ r
  | left _ child | right _ child | flip _ child => exact child
  | witness e _ child => exact .edge e :: child
  | @coverage p x rows closed _ children =>
    exact .coverage x rows closed :: (rows.filter keep).attach.flatMap
      (fun e => .edge e.val :: children e.val (List.mem_of_mem_filter e.property))

/-- The finite list of sites where this particular proof used
exhaustiveness. Witnesses and Boolean choices add no sites. -/
def coverageSites {p : Question Atom} {x : S.Term} {b : Bool} (r : Receipt A p x b) :
    List S.Term :=
  (r.uses (fun _ => true)).filterMap fun use => match use with
    | .coverage z _ _ => some z
    | _ => none

/-- An image for each actual use. Other literals may change truth and
other steps may expand into paths. Only selected rows must travel,
but they must represent every receiving successor class. -/
structure Receipt.Images (m : EquationRespectingMap S T) (B : Readings.{u,w} T Atom)
    (keep : Receipt.Selector A) (uses : List (Receipt.Use A)) where
  literal : ∀ {a x b} (l : A.Literal a x b), .literal l ∈ uses → B.Literal a (m.toFun x) b
  edge : ∀ {x} (e : A.Edge x), .edge e ∈ uses →
    {d : B.Edge (m.toFun x) // B.target d = m.toFun (A.target e)}
  cover : ∀ z rows closed, .coverage z rows closed ∈ uses → ∀ y, T.Step (m.toFun z) y →
    ∃ e ∈ rows.filter keep, T.Equiv y (m.toFun (A.target e))

def Receipt.Images.restrict {m : EquationRespectingMap S T}
    {keep : Receipt.Selector A} {us vs : List (Receipt.Use A)}
    (images : Receipt.Images m B keep us) (sub : ∀ u ∈ vs, u ∈ us) :
    Receipt.Images m B keep vs where
  literal l h := images.literal l (sub _ h)
  edge e h := images.edge e (sub _ h)
  cover z rows closed h := images.cover z rows closed (sub _ h)

/-- Exact semantic test for carrying the indicated uses, when the
receiver supplies evidence for each true branch and actual movement.
It concerns the chosen proof. Another proof can survive different edits. -/
theorem Receipt.images_iff (m : EquationRespectingMap S T) (supply : Supplied B)
    (keep : Receipt.Selector A) (uses : List (Receipt.Use A)) :
    Nonempty (Receipt.Images m B keep uses) ↔
      (∀ {a x b} (l : A.Literal a x b), .literal l ∈ uses →
        (A.valuation a x ↔ B.valuation a (m.toFun x))) ∧
      (∀ {x} (e : A.Edge x), .edge e ∈ uses → T.Step (m.toFun x) (m.toFun (A.target e))) ∧
      (∀ z rows closed, .coverage z rows closed ∈ uses → ∀ y, T.Step (m.toFun z) y →
        ∃ e ∈ rows.filter keep, T.Equiv y (m.toFun (A.target e))) := by
  constructor
  · rintro ⟨images⟩
    refine ⟨fun l h => (A.valid l).trans (B.valid (images.literal l h)).symm,?_,images.cover⟩
    intro x e h
    rw [← (images.edge e h).property]
    exact B.checked _
  · rintro ⟨atoms,steps,lift⟩
    refine ⟨⟨?_,?_,lift⟩⟩
    · intro a x b l h
      exact Classical.choice (supply.literal _ _ _ ((atoms l h).symm.trans (A.valid l)))
    · intro x e h
      exact ⟨_,(supply.step _ _ (steps e h)).choose_spec⟩

#print axioms Receipt.images_iff

/-- Transport the chosen branches. An equation-respecting term map
suffices when it carries the finite support of this tree. -/
def transferUsing (m : EquationRespectingMap S T)
    {p : Question Atom} {x : S.Term} {b : Bool} (r : Receipt A p x b)
    (keep : Receipt.Selector A) (images : Receipt.Images m B keep (r.uses keep)) : Receipt B p (m.toFun x) b := by
  induction r with
  | top => exact .top
  | atom cert => exact .atom (images.literal cert (.head _))
  | both _ _ l r =>
    exact .both (l (images.restrict (fun _ h => List.mem_append_left _ h)))
      (r (images.restrict (fun _ h => List.mem_append_right _ h)))
  | left _ l => exact .left (l images)
  | right _ r => exact .right (r images)
  | flip _ child => exact .flip (child images)
  | witness e _ child =>
    let d := images.edge e (.head _)
    refine .witness d.val ?_
    rw [d.property]
    exact child (images.restrict fun _ h => .tail _ h)
  | @coverage p x rows closed trees children =>
    let chosen := rows.filter keep
    have inside (e : {e // e ∈ chosen}) :
        ∀ u ∈ Receipt.Use.edge e.val :: (trees e.val (List.mem_of_mem_filter e.property)).uses keep,
          u ∈ (Receipt.coverage rows closed trees).uses keep := by
      intro u h
      exact .tail _ (List.mem_flatMap.mpr ⟨e,List.mem_attach ..,h⟩)
    let send := fun e : {e // e ∈ chosen} => images.edge e.val (inside e _ (.head _))
    refine .coverage (chosen.attach.map (fun e => (send e).val)) ?_ ?_
    · intro z step
      obtain ⟨e,hit,eq⟩ := images.cover x rows closed (.head _) z step
      let row : {e // e ∈ chosen} := ⟨e,hit⟩
      refine ⟨(send row).val,List.mem_map.mpr ⟨row,List.mem_attach ..,rfl⟩,?_⟩
      rw [(send row).property]
      exact eq
    · intro y hy
      let row := (List.mem_map.mp hy).choose
      have hy' : (send row).val = y := (List.mem_map.mp hy).choose_spec.2
      rw [← hy',(send row).property]
      exact children row.val (List.mem_of_mem_filter row.property)
        (images.restrict fun u h => inside row u (.tail _ h))

/-- A global step translation need only lift at the sites where this
particular tree consulted a complete frontier. -/
def transferOn (m : OperationalTranslation S T)
    (atomic : ∀ {a x b}, A.Literal a x b → B.Literal a (m.mapTerm x) b)
    (edge : ∀ {x}, A.Edge x → B.Edge (m.mapTerm x))
    (endpoints : ∀ {x} (e : A.Edge x), B.target (edge e) = m.mapTerm (A.target e))
    {p : Question Atom} {x : S.Term} {b : Bool} (r : Receipt A p x b)
    (lift : ∀ z ∈ coverageSites r, ∀ y, T.Step (m.mapTerm z) y →
      ∃ w, S.Step z w ∧ T.Equiv (m.mapTerm w) y) :
    Receipt B p (m.mapTerm x) b :=
  transferUsing m.equationMap r (fun _ => true) {
    literal := fun l _ => atomic l
    edge := fun e _ => ⟨edge e,endpoints e⟩
    cover := by
      intro z rows closed h y step
      obtain ⟨w,move,same⟩ := lift z
        (List.mem_filterMap.mpr ⟨.coverage z rows closed,h,rfl⟩) y step
      obtain ⟨e,hit,eq⟩ := closed w move
      exact ⟨e,List.mem_filter.mpr ⟨hit,rfl⟩,
        T.equations.iseqv.trans (T.equations.iseqv.symm same) (m.mapEquiv eq)⟩
  }

#print axioms transferUsing

def transfer (m : OperationalTranslation S T) (lift : m.CoversClasses)
    (atomic : ∀ {a x b}, A.Literal a x b → B.Literal a (m.mapTerm x) b)
    (edge : ∀ {x}, A.Edge x → B.Edge (m.mapTerm x))
    (endpoints : ∀ {x} (e : A.Edge x), B.target (edge e) = m.mapTerm (A.target e))
    {p : Question Atom} {x : S.Term} {b : Bool} (r : Receipt A p x b) :
    Receipt B p (m.mapTerm x) b :=
  transferOn m atomic edge endpoints r (fun z _ => lift z)

/-- Re-express a computed receipt using the original step witnesses
and literal certificates. The endpoints stay fixed. Different proofs
of the same step remain possible. -/
def reissue {D : Readings.{u,w} S Atom} (supply : Supplied D)
    (agree : ∀ a x, A.valuation a x ↔ D.valuation a x)
    {p : Question Atom} {x : S.Term} {b : Bool} (r : Receipt A p x b) : Receipt D p x b :=
  transfer (OperationalTranslation.id S) (fun _ y h => ⟨y,h,S.equations.iseqv.refl _⟩)
    (fun {a x b} l => Classical.choice (supply.literal a x b ((agree a x).symm.trans (A.valid l))))
    (fun e => (supply.step _ _ (A.checked e)).choose)
    (fun e => (supply.step _ _ (A.checked e)).choose_spec) r

end Transport

variable {n : Nat} {X Y : IndDiagram (SharedStage n)}

abbrev localPoints (A : SharedStage n) :=
  points (Movement.evidence A) (T := A.toGSLT) ⟨id,fun h => h⟩
    Movement.CheckedConversion Movement.conversion_iff

theorem local_supplied (A : SharedStage n) : Supplied (localPoints A) :=
  points_supplied ..

/-- All signed observations on an authored declaration have receipts
exactly under image finiteness modulo its typed equations. -/
theorem local_complete_iff (A : SharedStage n) :
    (∀ p x b, ((logic (point A.toGSLT)).sat p x ↔ b = true) →
      Nonempty (Receipt (localPoints A) p x b)) ↔
      (logic (point A.toGSLT)).ImageFiniteModulo :=
  all_signs_iff_finite (local_supplied A)

section Search

open Mettapedia.OSLF.NativeTypes.Decision.Reference.Core

variable {A : SharedStage n} {admitted : A.toGSLT.Term → Prop}
  (B : Backend A.toGSLT admitted) (tests : A.State → Test A.toGSLT admitted)
  (atoms : ∀ a x, (tests a).predicate x ↔ A.Equiv x a)
  {φ : Formula A.State} {p : Question A.State} {x : A.State} {b : Bool} {k : Nat}

include atoms in
theorem typed_of_check (ok : Search.question φ = some p)
    (read : (check B tests φ x k).answer = some b) :
    Nonempty (Receipt (localPoints A) p x b) :=
  Nonempty.map (reissue (local_supplied A) (A := Search.recording B tests) atoms)
    (Search.of_check B tests ok read)

include atoms in
theorem typed_iff (ok : Search.question φ = some p) (inside : admitted x)
    (enough : workBound B tests φ x ≤ k) :
    (check B tests φ x k).answer = some b ↔ Nonempty (Receipt (localPoints A) p x b) := by
  refine ⟨typed_of_check B tests atoms ok,?_⟩
  rintro ⟨r⟩
  obtain ⟨a,read⟩ := checked_complete B tests φ x inside k enough
  obtain ⟨generated⟩ := typed_of_check B tests atoms ok read
  have same := generated.sound.symm.trans r.sound
  have eq : a = b := by cases a <;> cases b <;> simp_all
  exact eq ▸ read

end Search

#print axioms typed_iff

structure Agreement (X : IndDiagram (SharedStage n)) (x y : (indAmbient X).Term) where
  stage : X.I
  left : (X.F.obj stage).State
  right : (X.F.obj stage).State
  source : Movement.point X stage left = x
  target : Movement.point X stage right = y
  comparison : Movement.CheckedConversion left right

theorem agreement_iff (X : IndDiagram (SharedStage n)) (x y : (indAmbient X).Term) :
    Nonempty (Agreement X x y) ↔ (indAmbient X).Equiv x y := by
  refine Iff.trans ?_ (OperationalColimits.equivalent_iff_has_stage_equation
    (X.F ⋙ sharedOperational n)).symm
  constructor
  · rintro ⟨a⟩
    exact ⟨a.stage,a.left,a.right,a.source,a.target,(Movement.conversion_iff ..).mp ⟨a.comparison⟩⟩
  · rintro ⟨i,u,v,left,right,eq⟩
    obtain ⟨cert⟩ := (Movement.conversion_iff ..).mpr eq
    exact ⟨⟨i,u,v,left,right,cert⟩⟩

abbrev events (X : IndDiagram (SharedStage n)) : StepEvidence (indAmbient X) :=
  ((Movement.span n).realized X).steps

abbrev ambient (X : IndDiagram (SharedStage n)) :=
  points (events X) (T := indAmbient X) ⟨id,fun h => h⟩ (Agreement X) (agreement_iff X)

variable (f : X.value ⟶ Y.value)

abbrev pulled :=
  points (events X) (indCarry f).equationMap (Agreement Y) (agreement_iff Y)

/-- An arbitrary finite formula transports in both directions. The
lifting premise is outgoing, including for `every`. -/
theorem native_transport (h : Movement.Outgoing f) {Atom : Type*}
    (V : Atom → EquationPredicate (indAmbient Y)) (p : Question Atom) (x : (indAmbient X).Term) :
    let m := indCarry f
    (gsltOSLF (indAmbient Y)).satisfies (S := ()) (m.mapTerm x)
      (formulaNativeType (logic V) p).pred ↔
    (gsltOSLF (indAmbient X)).satisfies (S := ()) x
      (formulaNativeType (logic (fun a => m.equationMap.pullback (V a))) p).pred :=
  ((Movement.witnesses n).covered h).modal V p x

/-- A target witness with an arbitrary target literal already detects
the need for a lift. No finite branching assumption is needed. -/
theorem outgoing_iff_witness :
    Movement.Outgoing f ↔ ∀ x y,
      Nonempty (Receipt (ambient Y) (.dia () (.atom y)) ((indCarry f).mapTerm x) true) →
      Nonempty (Receipt (pulled f) (.dia () (.atom y)) x true) := by
  refine ((Movement.witnesses n).outgoing_iff f).trans ?_
  constructor
  · rintro cover x y ⟨r⟩
    obtain ⟨z,step,same⟩ := r.sound.mpr rfl
    obtain ⟨u,move,eq⟩ := cover x z step
    obtain ⟨e⟩ := (events X).witness move
    obtain ⟨c⟩ := (agreement_iff Y _ _).mpr ((indAmbient Y).equations.iseqv.trans eq same)
    exact ⟨.witness ⟨u,e⟩ (.atom c)⟩
  · intro lifts x y step
    obtain ⟨e⟩ := (events Y).witness step
    obtain ⟨c⟩ := (agreement_iff Y y y).mpr ((indAmbient Y).equations.iseqv.refl _)
    obtain ⟨r⟩ := lifts x y ⟨.witness ⟨y,e⟩ (.atom c)⟩
    exact r.sound.mpr rfl

variable {x : (indAmbient X).Term} {p : Question (indAmbient Y).Term} {b : Bool}

/-- Carry the original event, including its selected applications. -/
def carryEdge (e : (pulled f).Edge x) : (ambient Y).Edge ((indCarry f).mapTerm x) :=
  ⟨(indCarry f).mapTerm e.1,(Movement.span n).onFibre f e.2⟩

/-- Decisive trees with no coverage sites can therefore move along
every arrow, even if the receiving language adds new steps. -/
def carryDecisive (r : Receipt (pulled f) p x b) (openTree : coverageSites r = []) :
    Receipt (ambient Y) p ((indCarry f).mapTerm x) b :=
  transferOn (indCarry f) (fun c => c) (carryEdge f) (fun _ => rfl) r
    (fun _ h => by rw [openTree] at h; contradiction)

/-- The selected applications at each witness and the full mapped list
at each coverage node are kept. Distinct events can name the same output. -/
def carry (h : Movement.Outgoing f) (r : Receipt (pulled f) p x b) :
    Receipt (ambient Y) p ((indCarry f).mapTerm x) b :=
  transfer (indCarry f) (((Movement.witnesses n).outgoing_iff f).mp h)
    (fun c => c) (carryEdge f) (fun _ => rfl) r

/-- Exactness on signs needs no finite receiver assumption. For the
reverse implication a finite source supplies complete source rows even
if the map has infinite fibres elsewhere. -/
theorem signed_iff (h : Movement.Outgoing f)
    (finite : (logic (pulled f).valuation).ImageFiniteModulo) :
    Nonempty (Receipt (pulled f) p x b) ↔
      Nonempty (Receipt (ambient Y) p ((indCarry f).mapTerm x) b) := by
  refine ⟨Nonempty.map (carry f h),?_⟩
  rintro ⟨r⟩
  apply (exists_iff (points_supplied ..) finite).mpr
  exact (native_transport f h (point (indAmbient Y)) p x).symm.trans r.native

#print axioms carryDecisive
#print axioms carry
#print axioms signed_iff
#print axioms point_pullback_iff
#print axioms local_complete_iff
#print axioms native_transport
#print axioms outgoing_iff_witness

end

end Mettapedia.GSLT.Compilation.Correctness.ModalReceipts
