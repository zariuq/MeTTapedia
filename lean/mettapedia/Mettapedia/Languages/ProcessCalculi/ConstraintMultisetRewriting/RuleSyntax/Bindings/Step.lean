module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Program

/-!
# Weighted publication of the result of an ordered rule

An occurrence of a rule consists of its code, its captured arguments and
its weight. A conclusion supplies a weakening, reads, consumes, new rows
and individually annotated equations. Only a derivation can publish it.
All the intermediate bindings are retained in a firing. The unannotated
view forgets weights, preserving both the order and multiplicity of facts.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings

open Interface (Frames Execution)
open MeTTaCalculus.OccurrenceCommits (Commit PredicateQuery Enabled fire)

universe u v
variable {Op : Type u → Type u → Type v} {Γ A B : Type u}

/-- The values at all binding sites. A symbol with proof-relevant answers
returns the witness as part of its value. -/
inductive Derivation (I : Meaning Op) :
    {G R : Type u} → Body Op G R → G → R → Type (max (u+1) v)
  | ret {G R : Type u} (x : Expr G R) (γ : G) : Derivation I (.ret x) γ (x.get γ)
  | bind {G R U V : Type u} {a : G} {b : V} {z : R} {op : Op U V}
      {x : Expr G U} {rest : Body Op (G × V) R} :
      I op (x.get a) b → Derivation I rest (a,b) z → Derivation I (.bind op x rest) a z
  | left {G R U V : Type u} {a : G} {x : U} {z : R}
      {e : Expr G (U ⊕ V)} {l : Body Op (G × U) R} {r : Body Op (G × V) R} :
      e.get a = .inl x → Derivation I l (a,x) z → Derivation I (.branch e l r) a z
  | right {G R U V : Type u} {a : G} {y : V} {z : R}
      {e : Expr G (U ⊕ V)} {l : Body Op (G × U) R} {r : Body Op (G × V) R} :
      e.get a = .inr y → Derivation I r (a,y) z → Derivation I (.branch e l r) a z

theorem derives_iff (I : Meaning Op) (p : Body Op Γ B) (γ : Γ) (z : B) :
    Nonempty (Derivation I p γ z) ↔ p.Yields I γ z := by
  induction p with
  | ret x =>
    constructor
    · rintro ⟨d⟩; cases d; rfl
    · intro h
      obtain rfl : x.get γ = z := h
      exact ⟨.ret x γ⟩
  | bind op x rest ih =>
    constructor
    · rintro ⟨d⟩
      cases d with
      | bind h r => exact ⟨_,h,(ih ..).mp ⟨r⟩⟩
    · rintro ⟨_,h,y⟩
      obtain ⟨r⟩ := (ih ..).mpr y
      exact ⟨.bind h r⟩
  | branch e l r il ir =>
    rw [Body.Yields]
    constructor
    · rintro ⟨d⟩
      cases d with
      | left h tail => rw [h]; exact (il ..).mp ⟨tail⟩
      | right h tail => rw [h]; exact (ir ..).mp ⟨tail⟩
    · cases h : e.get γ with
      | inl a =>
        intro p
        obtain ⟨d⟩ := (il ..).mpr p
        exact ⟨.left h d⟩
      | inr b =>
        intro p
        obtain ⟨d⟩ := (ir ..).mpr p
        exact ⟨.right h d⟩

/-- The same object can be sent, stored and invoked. The capture has
its own type, independent of the frame where a caller opens the rule. -/
structure Closure (Op : Type u → Type u → Type v) (A B Q : Type u) where
  context : Type u
  capture : context
  code : Body Op (context × A) B
  weight : Q

section SnapshotData
universe uO uT uH uS uQ
variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {O : Type uS} {Q : Type uQ}

structure Snapshot (Tm : Obj → Type uT) (O : Type uS) (Q : Type uQ) where
  frame : Obj
  facts : List (Equation (Tm frame) × Q)
  present : Finset O
  label : O → Tm frame

def Snapshot.erase (s : Snapshot Tm O Q) : State Tm O :=
  ⟨s.frame,s.facts.map Prod.fst,s.present,s.label⟩

structure Change (Tm : Obj → Type uT) (Hom : Obj → Obj → Type uH)
    (O : Type uS) (Q : Type uQ) (a : Obj) where
  target : Obj
  along : Hom a target
  selection : Selection O
  tell : List (Equation (Tm target) × Q)
  produce : List (Tm target)
  /-- Observations of regions in the source frame, including empty regions.
  The order of matching occurrences within a query is immaterial. -/
  queries : List (PredicateQuery O (Tm a))

variable (X : Frames Tm Hom) (s : Snapshot Tm O Q)

def Change.facts (p : Change Tm Hom O Q s.frame) :=
  s.facts.map (fun x => ((X.act p.along x.1.1, X.act p.along x.1.2), x.2)) ++ p.tell

variable [DecidableEq O]

/-- Keep the ordered selection for rule matching. For interference use
the whole commit with the observed regions, including negative reads. -/
def Change.commit {a : Obj} (p : Change Tm Hom O Q a) : Commit O (Tm a) :=
  {p.selection.commit (T := Tm a) with queries := p.queries}

/-- Admissibility of the resource edit. Logical and value dependencies
are discharged by the program derivation at the publication cut. -/
def Change.Legal (p : Change Tm Hom O Q s.frame) : Prop :=
  p.selection.taken.Nodup ∧ p.selection.made.Nodup ∧
  p.selection.made.length = p.produce.length ∧
  Enabled s.label s.present p.commit

/-- Resource erasure for the common execution interface. The erased
condition alone does not justify reuse of a prepared change. -/
theorem Change.resources {p : Change Tm Hom O Q s.frame} (ok : p.Legal s) :
    Enabled (fun _ : O => ()) s.present (p.selection.commit (T := Unit)) :=
  let e := ok.2.2.2
  ⟨e.taken_subset, e.kept_subset, e.apart, e.fresh, by simp [Selection.commit]⟩

theorem Change.legal_iff (p : Change Tm Hom O Q s.frame) :
    p.Legal s ↔ p.selection.taken.Nodup ∧ p.selection.made.Nodup ∧
      p.selection.made.length = p.produce.length ∧
      Enabled (fun _ : O => ()) s.present (p.selection.commit (T := Unit)) ∧
      ∀ q ∈ p.queries, q.Holds s.label s.present := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,resources s h,h.2.2.2.queries_hold⟩
  · rintro ⟨a,b,c,e,q⟩
    exact ⟨a,b,c,e.taken_subset,e.kept_subset,e.apart,e.fresh,q⟩

def publish (p : Change Tm Hom O Q s.frame) : Snapshot Tm O Q :=
  ⟨p.target,p.facts X s, fire s.present (p.selection.commit (T := Unit)),
    relabel (fun i => X.act p.along (s.label i)) p.selection.made p.produce⟩

theorem erase_facts (p : Change Tm Hom O Q s.frame) :
    (publish X s p).erase.knowledge =
      X.applyStore p.along s.erase.knowledge ++ p.tell.map Prod.fst := by
  simp [publish,Snapshot.erase,Change.facts,Frames.applyStore,List.map_map,Function.comp_def]

theorem grades (p : Change Tm Hom O Q s.frame) :
    (publish X s p).facts.map Prod.snd = s.facts.map Prod.snd ++ p.tell.map Prod.snd := by
  simp [publish,Change.facts,List.map_map,Function.comp_def]

end SnapshotData

variable {Obj : Type u} {Tm : Obj → Type u} {Hom : Obj → Obj → Type u}
  {O Q : Type u} (X : Frames Tm Hom) (s : Snapshot Tm O Q) [DecidableEq O]

/-- A fixed signature can be interpreted at every cut. Code itself may
be selected from live held rule occurrences. -/
structure Language (Op : Obj → Type u → Type u → Type v)
    (Tm : Obj → Type u) (Hom : Obj → Obj → Type u) (O Q A : Type u) where
  Site : Snapshot Tm O Q → Type (max (u+1) v)
  lookup : (x : Snapshot Tm O Q) → Site x → Closure (Op x.frame) A (Change Tm Hom O Q x.frame) Q
  meaning : (x : Snapshot Tm O Q) → Meaning (Op x.frame)

variable {Ops : Obj → Type u → Type u → Type v} {L : Language Ops Tm Hom O Q A}

structure Occurrence (L : Language Ops Tm Hom O Q A) (s : Snapshot Tm O Q) where
  site : L.Site s
  input : A
  change : Change Tm Hom O Q s.frame
  proof : Derivation (L.meaning s) (L.lookup s site).code ((L.lookup s site).capture,input) change

def Occurrence.weight {s : Snapshot Tm O Q} (f : Occurrence L s) := (L.lookup s f.site).weight

def Language.execution (L : Language Ops Tm Hom O Q A) :
    Execution X O (Snapshot Tm O Q) (Occurrence L) where
  frame x := x.frame
  knowledge x := x.erase.knowledge
  present x := x.present
  select f := f.change.selection
  allows {x} f := f.change.Legal x
  enabled _ h := Change.resources _ h
  result {x} f _ := publish X x f.change
  effect _ _ := rfl
  along f _ := f.change.along

theorem moves (L : Language Ops Tm Hom O Q A) (t : Snapshot Tm O Q) :
    (L.execution X).Moves s t ↔
      ∃ (i : L.Site s) (a : A) (p : Change Tm Hom O Q s.frame),
        (L.lookup s i).code.Yields (L.meaning s) ((L.lookup s i).capture,a) p ∧
        p.Legal s ∧ publish X s p = t := by
  constructor
  · rintro ⟨⟨i,a,p,d⟩,ok,rfl⟩
    exact ⟨i,a,p,(derives_iff ..).mp ⟨d⟩,ok,rfl⟩
  · rintro ⟨i,a,p,y,ok,rfl⟩
    obtain ⟨d⟩ := (derives_iff ..).mpr y
    exact ⟨⟨i,a,p,d⟩,ok,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
