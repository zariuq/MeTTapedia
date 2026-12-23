module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Locality
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Bulk

/-!
# A request with conditional referral

One rule reads a task and one expert. An expert can answer from a finite
list of recommendations or name the next expert to consult. The latter
address becomes a bound argument of a new request. An ineligible answer
never competes, even if its priority is high. Each recommendation is a
distinct offer when its identifier is retained.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult

open Interface (Frames)
open Worlds.Packages (Term extend)
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open LocalProgram (Questions Family)

structure Offer where
  id : ℕ
  eligible : Bool
  priority : ℕ
  deriving DecidableEq, Repr

inductive Row where
  | task
  | expert (answers : List Offer)
  | refer (address : ℕ)
  | posted (answer : Offer)
  deriving DecidableEq, Repr

abbrev Args := ℕ × ℕ × ℕ
abbrev Opinion := Offer × Option ℕ

inductive Service (T Out : Type) : Type → Type → Type 1
  | primary : Service T Out (Option T × Option T) (Opinion ⊕ ℕ)
  | consult : Service T Out (ℕ × Option T) Opinion
  | post : Service T Out (Args × Opinion) Out

abbrev Ops (T Out : Type) := Access.Op T ℕ ℕ (Service T Out)

/-- The term is finite. The number of responses and the address of a
second expert are determined at the cut. -/
def rule (T Out : Type) (prior : ℕ) : Closure (Ops T Out) Args Out ℕ where
  context := PUnit
  capture := PUnit.unit
  weight := prior
  code :=
    .bind .slot (.fst (.snd .here)) <|
    .bind .slot (.fst (.snd (.snd (.fst .here)))) <|
    .bind (.call .primary) (.pair (.snd (.fst .here)) (.snd .here)) <|
    .branch (.snd .here)
      (.bind (.call .post)
        (.pair (.snd (.fst (.fst (.fst (.fst .here))))) (.snd .here))
        (.ret (.snd .here)))
      (.bind .slot (.snd .here) <|
       .bind (.call .consult) (.pair (.snd (.fst .here)) (.snd .here)) <|
       .bind (.call .post)
         (.pair (.snd (.fst (.fst (.fst (.fst (.fst (.fst .here))))))) (.snd .here)) <|
       .ret (.snd .here))

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}

abbrev Data (Tm : Obj → Type) := Term Tm Row
abbrev Edit (Tm : Obj → Type) (Hom : Obj → Obj → Type) (a : Obj) :=
  Change (Data Tm) Hom ℕ ℕ a
abbrev Local (Tm : Obj → Type) (Hom : Obj → Obj → Type) (a : Obj) :=
  Service (Data Tm a) (Edit Tm Hom a)

variable (X : Frames Tm Hom) (a : Obj)

def report (arg : Args) (v : Opinion) : Edit Tm Hom a :=
  ⟨a,X.id a,⟨[arg.1],arg.2.1 :: v.2.toList,[arg.2.2]⟩,[],[.inr (.posted v.1)],[]⟩

def menu {U B : Type} : Local Tm Hom a U B → U → List B
  | .primary, (some (.inr .task), some (.inr (.expert proposals))) =>
      (proposals.filter Offer.eligible).map fun o => .inl (o,none)
  | .primary, (some (.inr .task), some (.inr (.refer j))) => [.inr j]
  | .primary, _ => []
  | .consult, (j, some (.inr (.expert proposals))) =>
      (proposals.filter Offer.eligible).map fun o => (o,some j)
  | .consult, _ => []
  | .post, (arg,v) => [report X a arg v]

def service : Meaning (Local Tm Hom a) :=
  fun op x y => y ∈ menu X a op x

def desk (prior : ℕ) : Family (Local Tm Hom) (Data Tm) Hom ℕ ℕ Args where
  Site _ := PUnit
  service := service X
  lookup _ _ := rule _ _ prior

def tariff {T Out U B : Type} : Ops T Out U B → U → B → ℕ
  | .call .post, (_,v), _ => v.1.priority
  | .slot, _, _ => 1
  | .region, _, _ => 1
  | .knowledge, _, _ => 1
  | .call .primary, _, _ => 1
  | .call .consult, _, _ => 1

def pricing (prior : ℕ) : LocalProgram.Pricing (desk X prior).compile ℕ where
  start := id
  answer _ q r := tariff q.symbol q.argument r

variable (s : Snapshot (Data Tm) ℕ ℕ)

/-- Slot reads and external calls are executable. No program in this
example needs a decider for an arbitrary constraint theory. -/
def handler : Interpretation.Handler (Ops (Data Tm s.frame) (Edit Tm Hom s.frame)) List :=
  fun op => match op with
    | .slot => fun i => [(Access.atCut s).slot i]
    | .region => fun r => [(Access.atCut s).region r]
    | .knowledge => fun _ => [s.facts]
    | .call op => menu X s.frame op

theorem implements {U B : Type} (op : Ops (Data Tm s.frame) (Edit Tm Hom s.frame) U B)
    (x : U) (v : B) :
    v ∈ handler X s op x ↔ (desk X 1).language.meaning s op x v := by
  cases op with
  | call => rfl
  | slot | region | knowledge => exact List.mem_singleton.trans eq_comm

abbrev body (T Out : Type) := (rule T Out 1).code

def results (args : Args) :=
  Interpretation.listed (handler X s) (body _ _) (PUnit.unit,args)

theorem checked (args : Args) (t : Bindings.Search.Trace
    (body (Data Tm s.frame) (Edit Tm Hom s.frame))) :
    t ∈ results X s args ↔
      Bindings.Search.Valid ((desk X 1).language.meaning s) (body _ _) (PUnit.unit,args) t :=
  Interpretation.valid _ _ (implements X s) _ _ _

def log (args : Args) (t : Bindings.Search.Trace
    (body (Data Tm s.frame) (Edit Tm Hom s.frame))) :=
  Adaptive.history (body _ _) (PUnit.unit,args) t

theorem issued {args : Args} {t} (h : t ∈ results X s args) :
    LocalProgram.issued (desk X 1).compile s PUnit.unit args (log s args t)
      (Bindings.Search.Last (body _ _) t) :=
  Adaptive.emitted _ _ _ _ ((checked X s args t).mp h)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult
