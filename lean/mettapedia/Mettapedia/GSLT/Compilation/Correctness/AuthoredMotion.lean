module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedReplies
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementAgreement
public import Mettapedia.GSLT.Compilation.Correctness.DependentObjects
public import Mettapedia.GSLT.Compilation.Correctness.CollectionChoices
public import Mettapedia.GSLT.Compilation.Correctness.ApartTerms

/-!
# Computation in a dependent inference

Open every premise with the rule's substitution. A request to compute
has two dependent endpoints in the resulting telescope. Each proposed
operand must read back to that very value at its type. The patterns
sent to the operation are the ones displayed, including any bare
collection notation. A constructor choice belongs only to its occurrence.

The opened sequent supplies both the telescope and the local hypotheses
for every reply to the operation. In particular two children of one
inference can make the same observation with different hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion

open Mettapedia.OSLF.MeTTaIL Syntax
open DependentJudgments
open Motion (Endpoint Sequent Scheme)
open CollectionViews (Choice)
open JointDerivation (Goal)
open ConversionReads (Supply)

variable {n : Nat}

/-- The ordinary fragment is a sublanguage of the full list of schemes.
Its caller and request reader use the common dependent signature. -/
structure Program where
  ordinary : Language
  schemes : List (Scheme ordinary.judgments)
  notationLanguage : LanguageDef.Source

namespace Program

variable (P : Program)

abbrev Caller := Guards.Caller P.ordinary
abbrev Claim := Request P.ordinary.judgments
abbrev Child := Sequent P.ordinary.judgments
abbrev Question := Goal P.Caller P.Claim

def caller (q : P.Child) : P.Caller := ⟨_,q.context,q.assumptions⟩

abbrev Choices := List (Choice P.notationLanguage)
abbrev Attempt := Nat ⊕ Nat
abbrev Operand := Pattern × P.Choices × Attempt
abbrev Hint := Option (P.Operand × P.Operand)

/-- The dependent reader checks operations against the actual signature.
The notation reader supplies only the chosen collection constructors. -/
def spell (p : Pattern) (cs : P.Choices) : Option Pattern := do
  let (t,[]) ← ((CollectionViews.term (CollectionViews.read P.notationLanguage []) p).run cs).toOption
    | none
  return t

def shows (Γ : Context n) (x : Endpoint n) (p : Pattern) : Prop :=
  p.isGroundAt n ∧ ∃ cs t fields, P.spell p cs = some t ∧ t.isGroundAt n ∧
    Objects.read P.ordinary.entry Γ t x.type = some (x.value,fields) ∧
    Valid P.ordinary.entry (Objects.requirements Γ x.type x.value fields)

/-- A local elaboration attempt can be used in place of a listed
derivation. Both routes submit the same checks to the reader. -/
def readOperand (Γ : Context n) (p : Pattern) (a : Term n) :
    Attempt → Option (Objects.Formed P.ordinary.entry Γ p a)
  | .inl fuel => Objects.admitWith P.ordinary.entry Γ p a (propose P.ordinary.entry fuel)
  | .inr rank => Objects.search P.ordinary.entry Γ p a rank

def inspect (Γ : Context n) (x : Endpoint n) (d : P.Operand) : Bool :=
  d.1.isGroundAt n && (P.spell d.1 d.2.1).any fun t =>
    (P.readOperand Γ t x.type d.2.2).any fun z => decide (z.value = x.value)

theorem inspect_iff (Γ : Context n) (x : Endpoint n) (p : Pattern) :
    (∃ cs k, P.inspect Γ x (p,cs,k)) ↔ P.shows Γ x p := by
  simp only [inspect,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨cs,k,closed,t,term,v,_,value⟩
    refine ⟨closed,cs,t,v.fields,term,v.closed,?_,?_⟩
    · rw [← value]; exact v.located
    · rw [← value]; exact (replay_iff ..).mp ⟨_,v.checked⟩
  · rintro ⟨closed,cs,t,fields,term,scope,located,valid⟩
    obtain ⟨h,checked⟩ := (replay_iff ..).mpr valid
    let v : Objects.Formed P.ordinary.entry Γ t x.type := ⟨x.value,fields,scope,located,h,checked⟩
    obtain ⟨k,found⟩ := Objects.eventually _ _ _ _ v
    exact ⟨cs,.inr k,closed,t,term,v,found,rfl⟩

/-- Only displayed readings of the actual dependent values can be
submitted to the machine. Equation endpoints share a dependent type. -/
def compare (Γ : Context n) (x y : Endpoint n)
    (op : Pattern → Pattern → P.Question) : P.Hint → Option (List P.Question)
  | none => none
  | some (s,t) => if P.inspect Γ x s && P.inspect Γ y t then some [op s.1 t.1] else none

/-- The structural facts, under the laws that the notation declares for
its collections. A law that a replacement dropped when the notation was
made is not seen here. If no replacement does that, this is the test of
the theory itself (`Motion.Display.differ_from`). -/
def separated (q : P.Child) : Bool :=
  Motion.separatedBy (Motion.Display.differFrom P.ordinary.entry P.notationLanguage.terms) q

def port (q : P.Child) (hint : P.Hint) : Option (List P.Question) :=
  match q.goal with
  | .judgment j => if hint.isNone then some [.claim ⟨_,q.context,q.assumptions,j⟩] else none
  | .step x y => P.compare q.context x y (.step (P.caller q)) hint
  | .path x y => P.compare q.context x y (.path (P.caller q)) hint
  | .equation a x y => P.compare q.context ⟨a,x⟩ ⟨a,y⟩ (.equal (P.caller q)) hint
  | .apart .. | .absent .. => if hint.isNone && P.separated q then some [] else none

def ports : List P.Child → List P.Hint → Option (List P.Question)
  | [],[] => some []
  | q :: qs,h :: hs => return (← P.port q h) ++ (← ports qs hs)
  | _,_ => none

variable (D : P.Claim → Prop) (supply : P.Caller → Supply)

def observes (Γ : Context n) (x y : Endpoint n) (R : Pattern → Pattern → Prop) :=
  ∃ s t, P.shows Γ x s ∧ P.shows Γ y t ∧ R s t

def satisfied (q : P.Child) : Prop :=
  match q.goal with
  | .judgment j => D ⟨_,q.context,q.assumptions,j⟩
  | .step x y => P.observes q.context x y (supply (P.caller q)).step
  | .path x y => P.observes q.context x y (Relation.ReflTransGen (supply (P.caller q)).step)
  | .equation a x y => P.observes q.context ⟨a,x⟩ ⟨a,y⟩ (supply (P.caller q)).convertible
  | .apart .. | .absent .. => P.separated q

theorem compare_iff (Γ : Context n) (x y : Endpoint n)
    (op : Pattern → Pattern → P.Question) (accept : P.Question → Prop) :
    (∃ h gs, P.compare Γ x y op h = some gs ∧ ∀ g ∈ gs, accept g) ↔
      P.observes Γ x y (fun s t => accept (op s t)) := by
  constructor
  · rintro ⟨_ | ⟨⟨s,cs,k⟩,⟨t,ds,l⟩⟩,gs,read,done⟩
    · contradiction
    rw [compare] at read
    split at read
    · rename_i ok
      cases read
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨s,t,(P.inspect_iff Γ x s).mp ⟨cs,k,a⟩,(P.inspect_iff Γ y t).mp ⟨ds,l,b⟩,
        done _ (List.mem_singleton_self _)⟩
    · contradiction
  · rintro ⟨s,t,left,right,ok⟩
    obtain ⟨cs,k,h⟩ := (P.inspect_iff Γ x s).mpr left
    obtain ⟨ds,l,g⟩ := (P.inspect_iff Γ y t).mpr right
    exact ⟨some ((s,cs,k),(t,ds,l)),[op s t],by simp [compare,h,g],by simpa using ok⟩

/-- The order on the right is the source order. No set of obligations
is used to assemble the child ports. -/
theorem ports_cons (q : P.Child) (qs : List P.Child) (h : P.Hint) (hs : List P.Hint)
    (gs : List P.Question) :
    P.ports (q :: qs) (h :: hs) = some gs ↔
      ∃ head tail, P.port q h = some head ∧ P.ports qs hs = some tail ∧ head ++ tail = gs := by
  simp only [ports,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  exact ⟨fun ⟨a,h,b,k,v⟩ => ⟨a,b,h,k,v⟩,fun ⟨a,b,h,k,v⟩ => ⟨a,h,b,k,v⟩⟩

theorem repeated (q : P.Child) (h k : P.Hint) {gs hs : List P.Question}
    (left : P.port q h = some gs) (right : P.port q k = some hs) :
    P.ports [q,q] [h,k] = some (gs ++ hs) := by
  simp [ports,left,right]

end Program
end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
