module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionProofTransport
public import Mettapedia.GSLT.Compilation.Correctness.SignatureInterpretations
public import Mettapedia.GSLT.Compilation.Correctness.InterpretedOccurrences
public import Mettapedia.GSLT.Control.TemplateOrigins
meta import Mettapedia.GSLT.Control.TemplateOrigins
meta import Mettapedia.GSLT.Compilation.Correctness.CollectionProofTransport

/-!
# Inferring match placements from operation templates

Run the interpretation on each side of a match and trace the resulting
leaves to the original pair. Only choose positions in that pair's two
fibres. Each admissible permutation has a list of checked receiving
proofs, potentially with several ways to read the same declaration.

This construction concerns occurrences of open parameters in the
binding tree. Normalizing a collection can subsequently identify
several of those occurrences or splice children into the parent.

The proof reader accepts a syntax action and a family map. Their
joint application is stated for those two inputs. In `Events` one
checked arrow of the interpretation category determines both actions.
On filtered diagrams with linear internal growth, `list_at` computes
the images from any representative. `exact_iff` characterizes when a
direct interpretation agrees with going through a second language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Descent.Alignment

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open Control (SyntaxAction)
open Control.SyntaxAction.Occurrences (Positions pull pull_comp live)
open AuthoredCompilation.Family (Stage)
open AuthoredCompilation.Family.MapReplay.Checked

namespace Templates

variable {p q : Pattern} {f g : Pattern → Pattern} {A B C : Type} {n m : ℕ}

abbrev Rows (p q : Pattern) (A : Type) := Matching (Positions p) (Positions q) A

/-- Infer the inverse from the proposed address word and check both
composites. Works also when there are no surviving occurrences. -/
def invert (v : Fin n → Fin m) : Option (Fin n ≃ Fin m) :=
  if onto : ∀ j, ∃ i, v i = j then
    permutation v (fun j => (pick v onto (List.finRange n) List.mem_finRange j).val)
  else none

theorem invert_iff (v : Fin n → Fin m) (e : Fin n ≃ Fin m) :
    invert v = some e ↔ v = e := by
  constructor
  · intro hit
    unfold invert permutation at hit
    split at hit
    · split at hit
      · exact congrArg Equiv.toFun (Option.some.inj hit)
      · contradiction
    · contradiction
  · rintro rfl
    have right : ∀ j, ∃ i, e i = j := e.surjective
    have inv : (fun j => (pick e right (List.finRange n) List.mem_finRange j).val) = e.symm := by
      funext j
      apply e.injective
      exact (pick e right (List.finRange n) List.mem_finRange j).property.trans
        (e.apply_symm_apply j).symm
    rw [invert,dite_eq_left right,inv,permutation,dite_eq_left ⟨e.symm_apply_apply,e.apply_symm_apply⟩]
    exact congrArg some (Equiv.ext (fun _ => rfl))

variable (h : SyntaxAction f) (p q : Pattern)

def Square (a : Positions p ≃ Positions q) (b : Positions (f p) ≃ Positions (f q)) :=
  ∀ i, a (pull h p i) = pull h q (b i)

def shapes (a : Positions p ≃ Positions q) :=
  let targets := fun i =>
    (List.finRange (live (f q)).length).filter fun j => decide (a (pull h p i) = pull h q j)
  (product targets).filterMap invert

theorem shapes_iff (a : Positions p ≃ Positions q) (b : Positions (f p) ≃ Positions (f q)) :
    b ∈ shapes h p q a ↔ Square h p q a b := by
  simp only [shapes,List.mem_filterMap,invert_iff,exists_eq_right,product_iff,
    List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  rfl

def placement (b : Positions (f p) ≃ Positions (f q)) :
    Alignment (Positions p) (Positions q) (Positions (f p)) (Positions (f q)) where
  Use := Positions (f p)
  pat := pull h p
  subj i := pull h q (b i)
  left := id
  right := b
  patterns := Function.surjective_id
  subjects := b.surjective

def Receives (R : A → B → Prop) (a : Rows p q A) (b : Rows (f p) (f q) B) :=
  Square h p q a.position b.position ∧ ∀ i, R (a.child (pull h p i)) (b.child i)

theorem placement_iff {R : A → B → Prop} (a : Rows p q A) (b : Rows (f p) (f q) B)
    (e : Positions (f p) ≃ Positions (f q)) :
    (placement h p q e).Sends R a b ↔ e = b.position ∧ Receives h p q R a b := by
  constructor
  · intro ok
    have same : e = b.position := Equiv.ext fun i => (ok i).2.1.symm
    subst e
    exact ⟨rfl,fun i => (ok i).1,fun i => (ok i).2.2⟩
  · rintro ⟨rfl,placed,children⟩
    exact fun i => ⟨placed i,rfl,children i⟩

#print axioms shapes_iff
#print axioms placement_iff

/-- The order on the left is forced by the receiver. Enumerate
only permutations respecting the occurrence origins on both sides. -/
def readings {X Y : Stage} (map : X ⟶ Y) (a : Rows p q (Reading X))
    (names : List String) (level : ℕ) :=
  (shapes h p q a.position).flatMap fun e =>
    emit names (placement h p q e) (List.finRange _) List.mem_finRange map a level

theorem readings_iff {X Y : Stage} (map : X ⟶ Y)
    (a : Rows p q (Reading X)) (b : Rows (f p) (f q) (Reading Y))
    (names : List String) (support : ∀ i, Supported names (a.child i).ask.free) :
    (∃ r, b ∈ readings h p q map a names r) ↔ Receives h p q (Related map) a b := by
  constructor
  · rintro ⟨r,hit⟩
    obtain ⟨e,_,found⟩ := List.mem_flatMap.mp hit
    exact ((placement_iff h p q a b e).mp
      (emitted (s := placement h p q e) (us := List.finRange _) List.mem_finRange support found)).2
  · intro ok
    have sent := (placement_iff h p q a b b.position).mpr ⟨rfl,ok⟩
    obtain ⟨k,ready⟩ := (emit_iff (s := placement h p q b.position) (us := List.finRange _)
      List.mem_finRange support).mp sent
    exact ⟨k,List.mem_flatMap.mpr ⟨b.position,(shapes_iff ..).mpr ok.1,ready k le_rfl⟩⟩

#print axioms readings_iff

/-- A direct image can forget a distinction made by an intermediate
permutation. Check those intermediate addresses separately. -/
theorem next_iff {R : A → B → Prop} {S : B → C → Prop} {T : A → C → Prop}
    (k : SyntaxAction g) {a : Rows p q A} {b : Rows (f p) (f q) B}
    {c : Rows (g (f p)) (g (f q)) C}
    (first : Receives h p q R a b)
    (law : ∀ {x y}, R x y → ∀ z, S y z ↔ T x z) :
    Receives k (f p) (f q) S b c ↔
      Square k (f p) (f q) b.position c.position ∧ Receives (h.comp k) p q T a c := by
  constructor
  · rintro ⟨perm,ok⟩
    refine ⟨perm,fun i => ?_,fun i => ?_⟩
    · rw [pull_comp h k,pull_comp h k,first.1,perm]
    · rw [pull_comp h k]
      exact (law (first.2 _) _).mp (ok i)
  · rintro ⟨perm,_,ok⟩
    refine ⟨perm,fun i => (law (first.2 _) _).mpr ?_⟩
    rw [← pull_comp h k]
    exact ok i

#print axioms next_iff

namespace Events

open AuthoredStages.Interpretations (Object Evidence replayed send sent)
open AuthoredStages.Structural (Event)
open AuthoredStages.Signature (naturalAction)
variable {X Y Z : Object}

abbrev Table (X : Object) (p q : Pattern) := Rows p q (Evidence Event.program X)

/-- One checked interpretation determines both the images of the
constructor terms and the actions on the actual emitted events. -/
def list (p q : Pattern) (a : X ⟶ Y) (d : Table X p q) :
    List (Table Y (a.val.term p) (a.val.term q)) :=
  let map := naturalAction a.property
  (shapes map p q d.position).map fun perm =>
    ⟨perm,fun i => send replayed a (d.child (pull map p i))⟩

def Projects (a : X ⟶ Y) (x : Evidence Event.program X) (y : Evidence Event.program Y) :=
  a.val.event x.val = some y.val

theorem projects_iff (a : X ⟶ Y) (x : Evidence Event.program X) (y : Evidence Event.program Y) :
    Projects a x y ↔ send replayed a x = y := by
  rw [Projects,sent replayed,Option.some.injEq,Subtype.ext_iff]

theorem list_iff (a : X ⟶ Y) (d : Table X p q) (v : Table Y (a.val.term p) (a.val.term q)) :
    v ∈ list p q a d ↔ Receives (naturalAction a.property) p q (Projects a) d v := by
  constructor
  · intro hit
    obtain ⟨e,inside,rfl⟩ := List.mem_map.mp hit
    exact ⟨(shapes_iff ..).mp inside,fun i => sent replayed _ _⟩
  · rintro ⟨perm,ok⟩
    exact List.mem_map.mpr ⟨v.position,(shapes_iff ..).mpr perm,Matching.ext rfl
      (funext fun i => (projects_iff ..).mp (ok i))⟩

theorem chain (a : X ⟶ Y) (b : Y ⟶ Z) {d : Table X p q}
    {v : Table Y (a.val.term p) (a.val.term q)} (first : v ∈ list p q a d)
    (w : Table Z (b.val.term (a.val.term p)) (b.val.term (a.val.term q))) :
    w ∈ list _ _ b v ↔
      Square (naturalAction b.property) _ _ v.position w.position ∧ w ∈ list p q (a ≫ b) d := by
  refine (list_iff _ _ b v w).trans (Iff.trans ?_
    (and_congr_right (fun _ => (list_iff p q (a ≫ b) d w).symm)))
  refine next_iff (naturalAction a.property) p q (naturalAction b.property)
    (T := Projects (a ≫ b)) ((list_iff p q a d v).mp first) ?_
  intro x y h z
  change _ ↔ (a.val.event x.val).bind b.val.event = some z.val
  rw [show a.val.event x.val = some y.val from h]
  rfl

open ContextSubstitution (Assignment substitute)
open Substitution (liftBVars)
open Control.SyntaxAction.Occurrences (slot index focus selected)

def OnArguments (σ τ : Assignment) (x : Table X p q) :=
  ∀ i j k, slot (index p i).val p = some j → slot (index q (x.position i)).val q = some k →
    (x.child i).val.start = σ j ∧ (x.child i).val.finish = τ k

/-- At every position of the receiving term, reconstruct the selected
event from the source occurrence. Read its endpoints at the new
depths, which can differ between the two terms. -/
theorem instantiated (a : X ⟶ Y) {σ τ : Assignment} {x : Table X p q}
    {v : Table Y (a.val.term p) (a.val.term q)} (attached : OnArguments p q σ τ x)
    (found : v ∈ list p q a x) :
    OnArguments _ _ (a.val.term ∘ σ) (a.val.term ∘ τ) v ∧
    ∀ i, ∃ n m,
      focus (index (a.val.term p) i).val (a.val.term (substitute σ p)) =
        some (n,liftBVars 0 n (v.child i).val.start) ∧
      focus (index (a.val.term q) (v.position i)).val (a.val.term (substitute τ q)) =
        some (m,liftBVars 0 m (v.child i).val.finish) := by
  obtain ⟨perm,children⟩ := (list_iff ..).mp found
  let h := naturalAction a.property
  have access (i : Positions (a.val.term p)) :
      ∃ j k n m, slot (index _ i).val (a.val.term p) = some j ∧
        slot (index _ (v.position i)).val (a.val.term q) = some k ∧
        (v.child i).val.start = a.val.term (σ j) ∧ (v.child i).val.finish = a.val.term (τ k) ∧
        focus (index (a.val.term p) i).val (a.val.term (substitute σ p)) =
          some (n,liftBVars 0 n (a.val.term (σ j))) ∧
        focus (index (a.val.term q) (v.position i)).val (a.val.term (substitute τ q)) =
          some (m,liftBVars 0 m (a.val.term (τ k))) := by
    obtain ⟨j,_,n,l,_,readL⟩ := selected h p σ i
    obtain ⟨k,_,m,r,_,readR⟩ := selected h q τ (v.position i)
    have linked := attached _ _ _ l (by rw [perm i]; exact r)
    have moved := AuthoredStages.Interpretations.boundaries replayed a (x.child (pull h p i))
    rw [(projects_iff ..).mp (children i),linked.1,linked.2] at moved
    have old {t : Pattern} (j : Positions (a.val.term t)) {b : ℕ}
        (e : slot (index t (pull h t j)).val t = some b) :
        slot (index _ j).val (a.val.term t) = some b := by
      rw [pull,Equiv.apply_symm_apply] at e
      obtain ⟨u,before,after⟩ := Control.SyntaxAction.Occurrences.lives h
        ((Control.SyntaxAction.Occurrences.read_iff h).mp
          (Control.SyntaxAction.Occurrences.at_parent h t (index _ j)))
      exact after.trans (before.symm.trans e)
    exact ⟨j,k,n,m,old i l,old (v.position i) r,(Prod.mk.inj moved).1,(Prod.mk.inj moved).2,readL,readR⟩
  constructor
  · intro i j k l r
    obtain ⟨_,_,_,_,l',r',a,b,_⟩ := access i
    cases Option.some.inj (l.symm.trans l')
    cases Option.some.inj (r.symm.trans r')
    exact ⟨a,b⟩
  · intro i
    obtain ⟨_,_,n,m,_,_,a,b,readL,readR⟩ := access i
    exact ⟨n,m,by rw [a]; exact readL,by rw [b];exact readR⟩

#print axioms instantiated

#print axioms list_iff
#print axioms chain

open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.CategoryTheory.LaxRelFunctor.Presentation (Act)

structure Packet (X : Object) where
  pattern : Pattern
  subject : Pattern
  rows : Table X pattern subject

/-- Include the shape of the terms in the observation. -/
def choices (a : X ⟶ Y) (x : Packet X) : List (Packet Y) :=
  (list _ _ a x.rows).map fun v => ⟨a.val.term x.pattern,a.val.term x.subject,v⟩

theorem exact_at (a : X ⟶ Y) (x : Packet X)
    (v : Table Y (a.val.term x.pattern) (a.val.term x.subject)) :
    Packet.mk _ _ v ∈ choices a x ↔ v ∈ list _ _ a x.rows := by
  constructor
  · intro yes
    obtain ⟨v',h,e⟩ := List.mem_map.mp yes
    obtain rfl := eq_of_heq (Packet.mk.inj e).2.2
    exact h
  · intro h
    exact List.mem_map_of_mem h

theorem keep (x : Packet X) : x ∈ choices (𝟙 X) x := by
  apply (exact_at (𝟙 X) x x.rows).mpr
  apply (list_iff ..).mpr
  change Receives SyntaxAction.identity _ _ _ x.rows x.rows
  constructor
  · intro i
    rw [Control.SyntaxAction.Occurrences.pull_id,Control.SyntaxAction.Occurrences.pull_id]
  · intro i
    rw [Control.SyntaxAction.Occurrences.pull_id]
    rfl

theorem comp {a : X ⟶ Y} {b : Y ⟶ Z} {x : Packet X} {y : Packet Y} {z : Packet Z}
    (u : y ∈ choices a x) (v : z ∈ choices b y) : z ∈ choices (a ≫ b) x := by
  obtain ⟨t,one,rfl⟩ := List.mem_map.mp u
  obtain ⟨w,two,rfl⟩ := List.mem_map.mp v
  exact (exact_at (a ≫ b) x w).mpr (((chain _ _ a b one w).mp two).2)

def action : LaxRelFunctor.{0} Object where
  obj := Packet
  rel a x y := y ∈ choices a x
  rel_id _ x := keep x
  rel_comp := fun _ _ _ _ => comp

/-- Pulling back positions is injective when the interpretation does
not copy any ambient parameter occurrence. Two equal parameter values
at different positions still count separately. -/
def NoCopy (a : X ⟶ Y) :=
  ∀ t, Function.Injective (pull (naturalAction a.property) t)

theorem cocartesian {a : X ⟶ Y} {x : Packet X} {y : Packet Y}
    (single : Function.Injective (pull (naturalAction a.property) x.subject))
    (seen : y ∈ choices a x) : action.Cocartesian a x y := by
  intro Z b z direct
  obtain ⟨v,first,rfl⟩ := List.mem_map.mp seen
  change z ∈ choices (a ≫ b) x at direct
  obtain ⟨w,whole,rfl⟩ := List.mem_map.mp direct
  refine List.mem_map.mpr ⟨w,(chain _ _ a b first w).mpr ⟨?_,whole⟩,rfl⟩
  have one := ((list_iff ..).mp first).1
  have both := ((list_iff ..).mp whole).1
  let left := naturalAction a.property
  let right := naturalAction b.property
  change Square (left.comp right) _ _ _ _ at both
  intro i
  apply single
  have eq := both i
  rw [pull_comp left right,pull_comp left right] at eq
  exact (one _).symm.trans eq

#print axioms action
#print axioms cocartesian

/-- If every subject position has at most one copy the second
permutation, when it exists, is forced. -/
theorem deterministic {a : X ⟶ Y} {x : Packet X} {y z : Packet Y} (ok : NoCopy a)
    (left : y ∈ choices a x) (right : z ∈ choices a x) : y = z := by
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp left
  obtain ⟨w,k,rfl⟩ := List.mem_map.mp right
  have one := (list_iff ..).mp h
  have two := (list_iff ..).mp k
  have eq : v = w := by
    refine Matching.ext (Equiv.ext fun i => ok _ ((one.1 i).symm.trans (two.1 i))) ?_
    funext i
    exact Subtype.ext (Option.some.inj ((one.2 i).symm.trans (two.2 i)))
  rw [eq]

/-- Linear changes of shape can insert nested constructors and
binders. Each original occurrence appears exactly once. -/
def Linear (a : X ⟶ Y) :=
  ∀ t, Function.Bijective (pull (naturalAction a.property) t)

theorem Linear.single {a : X ⟶ Y} (h : Linear a) : NoCopy a := fun t => (h t).1

theorem Linear.identity (X : Object) : Linear (𝟙 X) := by
  intro t
  change Function.Bijective (pull SyntaxAction.identity t)
  rw [show pull SyntaxAction.identity t = id from funext (Control.SyntaxAction.Occurrences.pull_id t)]
  exact Function.bijective_id

theorem Linear.comp {a : X ⟶ Y} {b : Y ⟶ Z} (ha : Linear a) (hb : Linear b) : Linear (a ≫ b) := by
  intro t
  let h := naturalAction a.property
  let k := naturalAction b.property
  change Function.Bijective (pull (h.comp k) t)
  rw [show pull (h.comp k) t = pull h t ∘ pull k (a.val.term t) from funext (pull_comp h k t)]
  exact (ha _).comp (hb _)

theorem Linear.live {a : X ⟶ Y} (h : Linear a) (x : Packet X) :
    ∃ y, y ∈ choices a x := by
  let l := Equiv.ofBijective _ (h x.pattern)
  let r := Equiv.ofBijective _ (h x.subject)
  let e := (l.trans x.rows.position).trans r.symm
  have valid : Square (naturalAction a.property) x.pattern x.subject x.rows.position e :=
    fun i => (r.apply_symm_apply _).symm
  obtain ⟨v,got⟩ : ∃ v, v ∈ list _ _ a x.rows :=
    ⟨_,List.mem_map_of_mem ((shapes_iff ..).mpr valid)⟩
  exact ⟨_,List.mem_map_of_mem got⟩

/-- Select the unique entry in the computed list. -/
def image {a : X ⟶ Y} (h : Linear a) (x : Packet X) : Packet Y :=
  (choices a x).head (List.ne_nil_of_mem (h.live x).choose_spec)

theorem selected {a : X ⟶ Y} (h : Linear a) (x : Packet X) : image h x ∈ choices a x :=
  List.head_mem _

theorem exact_first {a : X ⟶ Y} (h : Linear a) (b : Y ⟶ Z) : action.Exact a b := by
  intro x z both
  exact ⟨image h x,selected h x,cocartesian (h.single _) (selected h x) b z both⟩

/-- A linear second leg cannot repair an earlier failed placement.
Pull its receiving permutation back along the two origin bijections.
The event in each earlier slot comes from the actual first program. -/
theorem exact_last (a : X ⟶ Y) {b : Y ⟶ Z} (h : Linear b) : action.Exact a b := by
  intro x z both
  change z ∈ choices (a ≫ b) x at both
  obtain ⟨w,whole,rfl⟩ := List.mem_map.mp both
  let left := naturalAction a.property
  let right := naturalAction b.property
  let l := Equiv.ofBijective _ (h (a.val.term x.pattern))
  let r := Equiv.ofBijective _ (h (a.val.term x.subject))
  let middle := (l.symm.trans w.position).trans r
  have last : Square right (a.val.term x.pattern) (a.val.term x.subject) middle w.position := by
    intro i
    change r (w.position (l.symm (l i))) = r (w.position i)
    rw [l.symm_apply_apply]
  have first : Square left x.pattern x.subject x.rows.position middle := by
    have old := ((list_iff ..).mp whole).1
    change Square (left.comp right) _ _ _ _ at old
    intro i
    obtain ⟨j,rfl⟩ := (h _).2 i
    have ok := old j
    rw [pull_comp left right,pull_comp left right,← last] at ok
    exact ok
  let v : Table Y (a.val.term x.pattern) (a.val.term x.subject) :=
    ⟨middle,fun i => send replayed a (x.rows.child (pull left x.pattern i))⟩
  have used : v ∈ list _ _ a x.rows :=
    List.mem_map.mpr ⟨middle,(shapes_iff ..).mpr first,rfl⟩
  exact ⟨⟨_,_,v⟩,(exact_at a x v).mpr used,
    (exact_at b ⟨_,_,v⟩ w).mpr ((chain _ _ a b used w).mpr ⟨last,whole⟩)⟩

#print axioms exact_first
#print axioms exact_last

section Filtered

variable {D E F : IndDiagram Object}

/-- The restriction is on transitions internal to the diagram.
Between diagrams a representative can copy and erase positions. -/
def LinearGrowth (D : IndDiagram Object) :=
  ∀ {i j : D.I} (u : i ⟶ j), Linear (D.F.map u)

def diagram (d : LinearGrowth D) : action.Presentation D where
  step u := image (d u)
  step_id i x := by
    apply deterministic (d (𝟙 i)).single (selected _ _)
    rw [D.F.map_id]
    exact keep x
  step_comp u v x := by
    apply deterministic (d (u ≫ v)).single (selected _ _)
    have h := comp (selected (d u) x) (selected (d v) _)
    rwa [D.F.map_comp]
  rel_step u x := selected (d u) x

theorem stable (d : LinearGrowth D) : (diagram d).Cocartesian :=
  fun u x => cocartesian ((d u).single _) (selected (d u) x)

theorem identity_iff (d : LinearGrowth D) (p q : (diagram d).Evidence) :
    Act (diagram d) (diagram d) (𝟙 D.value) p q ↔ p = q := by
  refine ((diagram d).act_id_eq_iff (stable d)).mpr ?_ p q
  intro i j u x z h
  have eq := deterministic (d u).single h (selected (d u) x)
  exact (congrArg ((diagram d).ι j) eq).trans ((diagram d).ι_step u x)

theorem at_leg (d : LinearGrowth D) (e : LinearGrowth E)
    {f : D.value ⟶ E.value} {i : D.I} {j : E.I} {a : D.F.obj i ⟶ E.F.obj j}
    (leg : Represents f i j a) (x : Packet (D.F.obj i)) (y : (diagram e).Evidence) :
    Act (diagram d) (diagram e) f ((diagram d).ι i x) y ↔
      ∃ (l : E.I) (u : j ⟶ l) (v : Packet (E.F.obj l)),
        v ∈ choices (a ≫ E.F.map u) x ∧ (diagram e).ι l v = y :=
  (diagram d).act_iff _ (stable d) leg x y

theorem ind_comp (d : LinearGrowth D) (e : LinearGrowth E) (r : LinearGrowth F)
    {f : D.value ⟶ E.value} {g : E.value ⟶ F.value}
    {x : (diagram d).Evidence} {y : (diagram e).Evidence} {z : (diagram r).Evidence}
    (left : Act (diagram d) (diagram e) f x y)
    (right : Act (diagram e) (diagram r) g y z) :
    Act (diagram d) (diagram r) (f ≫ g) x z :=
  (diagram d).act_comp (diagram e) (diagram r) (stable e) left right

#print axioms diagram
#print axioms identity_iff
#print axioms at_leg
#print axioms ind_comp

/-- For linear growth, running this one finite list on any chosen
representative gives all possible image classes. Equality with a
specified class can still require a later stage. -/
theorem list_at (d : LinearGrowth D) (e : LinearGrowth E)
    {f : D.value ⟶ E.value} {i : D.I} {j : E.I} {a : D.F.obj i ⟶ E.F.obj j}
    (leg : Represents f i j a) (x : Packet (D.F.obj i)) (y : (diagram e).Evidence) :
    Act (diagram d) (diagram e) f ((diagram d).ι i x) y ↔
      ∃ v ∈ choices a x, (diagram e).ι j v = y := by
  constructor
  · intro h
    obtain ⟨l,u,z,both,rfl⟩ := (at_leg d e leg x y).mp h
    obtain ⟨v,hv,moves⟩ := exact_last a (e u) x z both
    have eq := deterministic (e u).single moves (selected (e u) v)
    exact ⟨v,hv,((diagram e).ι_step u v).symm.trans (congrArg ((diagram e).ι l) eq.symm)⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨i,j,a,x,v,leg,rfl,rfl,hv⟩

/-- On the ind-category it suffices to find *one* pair of successive
representatives for this input with a linear leg. No condition on all
other representatives, or on all other sources, is needed. -/
theorem factor_at (d : LinearGrowth D) (e : LinearGrowth E) (r : LinearGrowth F)
    {f : D.value ⟶ E.value} {g : E.value ⟶ F.value}
    {i : D.I} {j : E.I} {k : F.I} {a : D.F.obj i ⟶ E.F.obj j} {b : E.F.obj j ⟶ F.F.obj k}
    (first : Represents f i j a) (second : Represents g j k b)
    (linear : Linear a ∨ Linear b)
    (x : Packet (D.F.obj i)) (z : (diagram r).Evidence) :
    Act (diagram d) (diagram r) (f ≫ g) ((diagram d).ι i x) z ↔
      ∃ y, Act (diagram d) (diagram e) f ((diagram d).ι i x) y ∧
        Act (diagram e) (diagram r) g y z := by
  constructor
  · intro h
    obtain ⟨w,both,rfl⟩ := (list_at d r (first.comp second) x z).mp h
    have splits : action.Exact a b := linear.elim (fun p => exact_first p b) (exact_last a)
    obtain ⟨v,lifted,continued⟩ := splits x w both
    exact ⟨(diagram e).ι j v,(list_at d e first x _).mpr ⟨v,lifted,rfl⟩,
      (list_at e r second v _).mpr ⟨w,continued,rfl⟩⟩
  · rintro ⟨_,h,k⟩
    exact ind_comp d e r h k

#print axioms list_at
#print axioms factor_at

/-- Compute the intermediate images first. This also applies when
both interpretations change the number of occurrences. -/
theorem route_at (d : LinearGrowth D) (e : LinearGrowth E) (r : LinearGrowth F)
    {f : D.value ⟶ E.value} {g : E.value ⟶ F.value}
    {i : D.I} {j : E.I} {k : F.I} {a : D.F.obj i ⟶ E.F.obj j} {b : E.F.obj j ⟶ F.F.obj k}
    (first : Represents f i j a) (second : Represents g j k b)
    (x : Packet (D.F.obj i)) (z : (diagram r).Evidence) :
    (∃ y, Act (diagram d) (diagram e) f ((diagram d).ι i x) y ∧
        Act (diagram e) (diagram r) g y z) ↔
      ∃ w ∈ (choices a x).flatMap (choices b), (diagram r).ι k w = z := by
  constructor
  · rintro ⟨y,h,t⟩
    obtain ⟨v,hv,rfl⟩ := (list_at d e first x y).mp h
    obtain ⟨w,hw,rfl⟩ := (list_at e r second v z).mp t
    exact ⟨w,List.mem_flatMap.mpr ⟨v,hv,hw⟩,rfl⟩
  · rintro ⟨w,mem,rfl⟩
    obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp mem
    exact ⟨_,(list_at d e first x _).mpr ⟨v,hv,rfl⟩,(list_at e r second v _).mpr ⟨w,hw,rfl⟩⟩

/-- At one common receiving stage the two *sets* of complete proof
records agree exactly when the two relations have the same fibre in
the colimit. A direct image outside the routed list can be reconciled
by a later identification of its whole packet. -/
theorem exact_iff (d : LinearGrowth D) (e : LinearGrowth E) (r : LinearGrowth F)
    {f : D.value ⟶ E.value} {g : E.value ⟶ F.value}
    {i : D.I} {j : E.I} {k : F.I} {a : D.F.obj i ⟶ E.F.obj j} {b : E.F.obj j ⟶ F.F.obj k}
    (first : Represents f i j a) (second : Represents g j k b) (x : Packet (D.F.obj i)) :
    (∀ z, Act (diagram d) (diagram r) (f ≫ g) ((diagram d).ι i x) z ↔
      ∃ y, Act (diagram d) (diagram e) f ((diagram d).ι i x) y ∧ Act (diagram e) (diagram r) g y z) ↔
    ∃ (l : F.I) (u : k ⟶ l),
      image (r u) '' {v | v ∈ choices (a ≫ b) x} =
      image (r u) '' {v | v ∈ (choices a x).flatMap (choices b)} := by
  let direct := {v | v ∈ choices (a ≫ b) x}
  let along := {v | v ∈ (choices a x).flatMap (choices b)}
  have agree : (∀ z, Act (diagram d) (diagram r) (f ≫ g) ((diagram d).ι i x) z ↔
      ∃ y, Act (diagram d) (diagram e) f ((diagram d).ι i x) y ∧ Act (diagram e) (diagram r) g y z) ↔
      (diagram r).ι k '' direct = (diagram r).ι k '' along := by
    rw [Set.ext_iff]
    refine forall_congr' fun z => ?_
    exact iff_congr (list_at d r (first.comp second) x z) (route_at d e r first second x z)
  refine agree.trans ⟨(diagram r).finite_sets_eventually_eq direct along
    (List.finite_toSet _) (List.finite_toSet _),?_⟩
  rintro ⟨l,u,eq⟩
  have stable (s : Set (Packet (F.F.obj k))) :
      (diagram r).ι l '' (image (r u) '' s) = (diagram r).ι k '' s := by
    erw [Set.image_image]
    exact Set.image_congr fun v _ => (diagram r).ι_step u v
  rw [← stable direct,← stable along]
  exact congrArg (Set.image ((diagram r).ι l)) eq

#print axioms exact_iff

end Filtered

open Control.SyntaxAction.Occurrences (slot read read_iff separate slot_mark at_parent mem_live
  parent index Leaf)
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapPatternList_eq_map)

private theorem slot_symbols (σ : LanguageDefSymbolMap) (r : List ℕ) (t : Pattern) :
    slot r (mapPattern σ t) = slot r t := by
  induction t using Pattern.inductionOn generalizing r with
  | hbvar | hfvar => rfl
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    match r with
    | [] | (_+1)::_ => simp [slot,mapPattern]
    | 0::p => rw [mapPattern,slot,slot,ih]
  | hsubst _ _ a b =>
    match r with
    | [] | (_+2)::_ => simp [slot,mapPattern]
    | 0::p => rw [mapPattern,slot,slot,a]
    | 1::p => rw [mapPattern,slot,slot,b]
  | happly _ xs ih | hcollection _ xs _ ih =>
    cases r with
    | nil => simp [slot,mapPattern]
    | cons i p =>
      rw [mapPattern,slot,slot,mapPatternList_eq_map,List.getElem?_map]
      cases h : xs[i]? with
      | none => rfl
      | some x => exact ih x (List.mem_of_getElem? h) p

/-- Renaming, including a noninjective symbol map, is linear at
parameter occurrences. No reflection property of the map is needed. -/
theorem linear_symbols (σ : LanguageDefSymbolMap) (t : Pattern) :
    Function.Bijective (pull (SyntaxAction.symbolic σ) t) := by
  let h := SyntaxAction.symbolic σ
  have pos (y : Leaf (mapPattern σ t)) :
      (parent h t y).val = y.val := by
    have sent := (read_iff h).mp (at_parent h t y)
    unfold Control.SyntaxAction.Occurrences.From at sent
    rw [slot_symbols,separate,slot_mark] at sent
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp sent
    exact Encodable.encode_injective eq.symm
  have bij : Function.Bijective (parent h t) := by
    constructor
    · exact fun a b e => Subtype.ext ((pos a).symm.trans ((congrArg Subtype.val e).trans (pos b)))
    · intro a
      have atY : a.val ∈ live (mapPattern σ t) := by
        rw [mem_live,slot_symbols,← mem_live]
        exact a.property
      exact ⟨⟨a.val,atY⟩,Subtype.ext (pos _)⟩
  exact (index t).symm.bijective.comp (bij.comp (index _).bijective)

theorem structural {U V : AuthoredStages.Stage} (a : U ⟶ V) :
    Linear (X := ⟨U⟩) (Y := ⟨V⟩) ⟨_,.symbols a⟩ :=
  linear_symbols a.presentation.symbols

#print axioms structural

end Events

namespace Examples

open Control.SyntaxAction.Occurrences.Examples (shared takeBoth)
/- Two occurrences of the very same parameter. The image uses the
first twice, including under a binder, and the second only once.
Pairing the two source slots with themselves leaves two possible
permutations in the receiver. Exchanging them gives incompatible
fibre sizes. -/
def placements (e : Positions shared ≃ Positions shared) :=
  shapes (SyntaxAction.templates takeBoth) shared shared e

def exchange : Positions shared ≃ Positions shared :=
  ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩

#guard (placements (Equiv.refl _)).length == 2
#guard (placements exchange).isEmpty

end Examples

end Templates
end Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Descent.Alignment
