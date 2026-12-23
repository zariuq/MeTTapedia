module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords

/-!
# Images of proof records

The ordinary action on receipts determines rule and hypothesis
occurrences. A refinement maps each typed boundary, each offered
proof, and each offer position. Chains keep their internal order.
An image is a proposal until replay has checked both full records.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Claim)
open EngineCoded.Schematic.Uniform
open AuthoredStages.Derived.Ordered (Plan)
open Paths (Mode State Link)

abbrev Line := Conversion.Claim × Conversion.Label

structure Image (m n : Mode) where
  change : Change
  step : m.Proof → n.Proof
  line : Line → Line := id
  sort : TypeExpr → TypeExpr := id
  position : Claim → Nat → Nat := fun _ => id

namespace Image

variable {m n o : Mode}

def identity : Image m m := ⟨.identity,id,id,id,fun _ => id⟩

def comp (f : Image m n) (g : Image n o) : Image m o :=
  ⟨f.change.comp g.change,g.step ∘ f.step,g.line ∘ f.line,g.sort ∘ f.sort,
    fun k => g.position k ∘ f.position k⟩

/-- Within one primitive semantics, witness movement is determined
by the operational plan. The conversion certificate moves line by
line, with the given action on conversion claims and labels. -/
def along (m : Mode) (f : Change) (line : Line → Line := id)
    (sort : TypeExpr → TypeExpr := id) (pos : Claim → Nat → Nat := fun _ => id) :
    Image m m where
  change := f
  step :=
    match m with
    | .presentation => f.image.plan.proof
    | .declared => fun e => (f.image.plan.proof e.1,e.2.map line)
    | .modulo => List.map line
  line := line
  sort := sort
  position := pos

theorem along_id (m : Mode) : along m .identity = identity := by
  have move : Change.identity.image.plan.proof = id := funext Plan.proof_id
  have lines : List.map (α := Line) id = id := funext fun _ => List.map_id _
  cases m <;> simp only [along,identity,move,lines] <;> rfl

theorem along_comp (m : Mode) (f g : Change) (l h : Line → Line)
    (s t : TypeExpr → TypeExpr) (i j : Claim → Nat → Nat) :
    (along m f l s i).comp (along m g h t j) =
      along m (f.comp g) (h ∘ l) (t ∘ s) (fun c => j c ∘ i c) := by
  have proof : (f.comp g).image.plan.proof = g.image.plan.proof ∘ f.image.plan.proof :=
    funext (Plan.proof_comp _ _)
  have lines : List.map (h ∘ l) = List.map h ∘ List.map l := by
    funext xs
    rw [Function.comp_apply,List.map_map]
  cases m <;> simp only [along,comp,proof,lines] <;> rfl

variable (f : Image m n) (g : Image n o)

def state (x : State) : State := (f.sort x.1,f.change.image.plan.term x.2)
def link (e : Link m.Proof) : Link n.Proof := (f.state e.1,f.step e.2.1,f.state e.2.2)
def request (r : Request) : Request :=
  let t := r.2.2.2
  (r.1,f.change.inference r.2.1,r.2.2.1,t.1,t.2.1,f.state t.2.2.1,f.state t.2.2.2)

def choice : Choice m → Choice n
  | .step i w => .step (f.position (.holds .step) i) (f.step w)
  | .equation i h => .equation (f.position (.holds .equation) i) (h.map f.line)
  | .path i p => .path (f.position .path i) (p.map f.link)
  | .apart => .apart

def item (x : Item m) : Item n := (f.request x.1,f.choice x.2)
def send (p : Record m) : Record n := ⟨f.change.send p.receipt,p.trace.map f.item⟩

theorem choice_id (c : Choice m) : identity.choice c = c := by
  have line : (identity (m := m)).line = id := rfl
  have link : (identity (m := m)).link = id := rfl
  cases c <;> simp only [choice,line,link,List.map_id] <;> rfl

theorem choice_comp (c : Choice m) : (f.comp g).choice c = g.choice (f.choice c) := by
  cases c <;> simp only [choice,List.map_map] <;> rfl

theorem item_id (x : Item m) : identity.item x = x := by rw [item,choice_id]; rfl

theorem item_comp (x : Item m) : (f.comp g).item x = g.item (f.item x) := by
  simp only [item,choice_comp]
  rfl

theorem send_id (p : Record m) : identity.send p = p := by
  simp only [send,show (identity (m := m)).change = Change.identity from rfl,Change.send_id,
    show (identity (m := m)).item = id from funext item_id,List.map_id]

theorem send_comp (p : Record m) : (f.comp g).send p = g.send (f.send p) := by
  simp only [send,comp,Change.send_comp,List.map_map]
  exact congrArg (Record.mk _) (List.map_congr_left (fun x _ => f.item_comp g x))

end Image

variable {A B C : Catalog} {f : Image A.mode B.mode} {g : Image B.mode C.mode} {p : Record A.mode}

def Linked (A B : Catalog) (f : Image A.mode B.mode) (p : Record A.mode) :=
  Related f.change A.family B.family p.receipt ∧
  A.audit p.receipt p.trace ∧ B.audit (f.send p).receipt (f.send p).trace

def linked (A B : Catalog) (f : Image A.mode B.mode) (p : Record A.mode) : Bool :=
  accepts f.change A.family B.family p.receipt &&
    A.audit p.receipt p.trace && B.audit (f.send p).receipt (f.send p).trace

theorem linked_iff : linked A B f p ↔ Linked A B f p := by
  simp only [linked,Linked,Bool.and_eq_true,accepts_iff,and_assoc]

theorem identity : Linked A A .identity p ↔ (A.issue p).isSome := by
  rw [Linked,Image.send_id]
  have ok : Related (Image.identity (m := A.mode)).change A.family A.family p.receipt ↔
      (A.family.check p.receipt).isSome := identity_iff
  rw [ok,Catalog.issue]
  cases A.audit p.receipt p.trace <;> simp

theorem Linked.factor (left : Linked A B f p) :
    Linked A C (f.comp g) p ↔ Linked B C g (f.send p) := by
  unfold Linked
  rw [Image.send_comp]
  exact and_congr left.1.factor
    (by rw [and_iff_right left.2.1,and_iff_right left.2.2])

theorem Linked.compose (left : Linked A B f p) (right : Linked B C g (f.send p)) :
    Linked A C (f.comp g) p := left.factor.mpr right

theorem Linked.output (h : Linked A B f p) :
    ∃ b, A.issue p = some b ∧ B.issue (f.send p) = some (f.change.answer b) := by
  obtain ⟨b,old,new⟩ := h.1.output
  exact ⟨b,(A.issue_iff ..).mpr ⟨h.2.1,old⟩,(B.issue_iff ..).mpr ⟨h.2.2,new⟩⟩

theorem Linked.at_item (h : Linked A B f p) {i : Nat} {x : Item A.mode} (seen : p.trace[i]? = some x) :
    (f.send p).trace[i]? = some (f.item x) ∧
    A.check x.1.2.2.2 x.2 ∧ B.check (f.request x.1).2.2.2 (f.choice x.2) := by
  have moved : (f.send p).trace[i]? = some (f.item x) := by
    rw [Image.send,List.getElem?_map,seen]; rfl
  exact ⟨moved,((A.audit_iff ..).mp h.2.1).2 _ (List.mem_of_getElem? seen),
    ((B.audit_iff ..).mp h.2.2).2 _ (List.mem_of_getElem? moved)⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
