module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawReadback

/-!
# Inversion of direct application and sort premises
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar.Proofs (Assembly)
open AuthoredCompilation (Family)
open LbnfDecode (Decode)
open Judgments (Declaration Inference Call Blocks)

namespace Patterns.Fields

open Judgments.Meaning (Assign slots readCall)
open InferenceSearch (Goal Tests)

variable {g : Guards} {ds : List Declaration} {rs : List Inference}

/-- At the indicated rules the first two premises check the function
and the argument, with the latter at the domain of the former. -/
def application (r : Inference) : Bool :=
  match slots r with
  | ⟨[],_,f⟩ :: ⟨[],_,a⟩ :: _ =>
    same r.conclusion ⟨0,some 0⟩ f ⟨0,none⟩ &&
      same r.conclusion ⟨0,some 1⟩ a ⟨0,none⟩ && same f ⟨2,some 0⟩ a ⟨2,none⟩
  | _ => false

def abstraction (r : Inference) : Bool :=
  same r.conclusion ⟨0,some 0⟩ r.conclusion ⟨2,some 0⟩

def hierarchy (outer inner : String) (r : Inference) : Bool :=
  raises outer inner r.conclusion ⟨0,some 0⟩ ⟨2,none⟩

def uses (rs : List Inference) (schema : Inference → Bool) : Receipt (model g) → Bool
  | .localAt _ => false
  | .rule i _ _ _ => (rs[i]?.map schema).getD false

/-- Only the immediate producers are fixed. Their ordinals, assignments,
all deeper derivations and all test bounds remain arbitrary. -/
def direct (outer inner : String) (rs : List Inference) :
    Receipt (model g) → Bool
  | .rule i _ _ (f :: x :: _) =>
      (rs[i]?.map application).getD false && uses rs abstraction f &&
        uses rs (hierarchy outer inner) x
  | _ => false

theorem whole (xs : List Pattern) (i : Nat) : get xs ⟨i,none⟩ = xs[i]? := by
  simp [get,inside]

def domain (xs : List Pattern) :=
  (get xs ⟨0,some 0⟩).bind (inside · (some 0))

def level (xs : List Pattern) :=
  (get xs ⟨0,some 1⟩).bind (inside · (some 0))

variable [DecidableEq (model g).Val] {test : Tests (model g)}
  {q : Goal (model g) ds} {c : Receipt (model g)}
  {outer inner : String}

theorem recognized {schema : Inference → Bool}
    (seen : Replay.verify test ds rs c q) (form : uses rs schema c) :
    ∃ (r : Inference) (a : Assign Pattern), schema r ∧
      readCall (model g) ds [] a r.conclusion = some q.concl := by
  cases c with
  | localAt => contradiction
  | rule i a n cs =>
    rw [uses] at form
    cases pos : rs[i]? with
    | none => rw [pos] at form; contradiction
    | some r =>
      rw [pos] at form
      exact ⟨r,a,form,Replay.conclusion seen pos⟩

theorem index (seen : Replay.verify test ds rs c q)
    (form : uses rs (hierarchy outer inner) c) :
    get q.concl.2 ⟨2,none⟩ =
      (get q.concl.2 ⟨0,some 0⟩).map (fun x => surround outer (surround inner x)) := by
  obtain ⟨r,a,ok,read⟩ := recognized seen form
  exact raised read ok

theorem opened {r : Inference} (form : application r) :
    ∃ f x : Call, ∃ fFacts xFacts,
      (slots r)[0]? = some ⟨[],fFacts,f⟩ ∧ (slots r)[1]? = some ⟨[],xFacts,x⟩ ∧
      same r.conclusion ⟨0,some 0⟩ f ⟨0,none⟩ ∧
      same r.conclusion ⟨0,some 1⟩ x ⟨0,none⟩ ∧ same f ⟨2,some 0⟩ x ⟨2,none⟩ := by
  unfold application at form
  split at form <;> try contradiction
  rename_i facts f xFacts x later eq
  simp only [Bool.and_eq_true] at form
  rw [eq]
  exact ⟨_,_,_,_,rfl,rfl,form.1.1,form.1.2,form.2⟩

/-- A direct application of a lambda to a sort forces the lambda's
displayed domain to equal the sort's successor universe. Neither the
requested result index nor any deeper proof can change this. -/
theorem required (seen : Replay.verify test ds rs c q)
    (form : direct outer inner rs c) :
    domain q.concl.2 =
      (level q.concl.2).map (fun x => surround outer (surround inner x)) := by
  cases c with
  | localAt => contradiction
  | rule i a n cs =>
    cases cs with
    | nil => contradiction
    | cons f tail =>
      cases tail with
      | nil => contradiction
      | cons x rest =>
        rw [direct] at form
        obtain ⟨both,asSort⟩ := Bool.and_eq_true_iff.mp form
        obtain ⟨asApp,asLam⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨r,pos,valid⟩ : ∃ r, rs[i]? = some r ∧ application r := by
          cases pos : rs[i]? with
          | none => rw [pos] at asApp; contradiction
          | some r => rw [pos] at asApp; exact ⟨_,rfl,asApp⟩
        obtain ⟨u,v,_,_,fs,xs,function,arg,shared⟩ := opened valid
        obtain ⟨qf,acceptedF,first⟩ := Replay.linked (c := f) seen pos fs rfl
        obtain ⟨qx,acceptedX,second⟩ := Replay.linked (c := x) seen pos xs rfl
        obtain ⟨s,b,law,lam⟩ := recognized acceptedF asLam
        have result := Replay.conclusion seen pos
        have eqF := equal result first function
        have eqX := equal result second arg
        have common := equal first second shared
        have commonF := equal lam lam (show same _ _ _ _ from law)
        have eqT := index acceptedX asSort
        unfold domain level
        erw [eqF,eqX,whole,whole]
        exact commonF.trans (common.trans eqT)

variable {p : Program} {r : Record} {q : Goal (model g) p.declarations}
  {i n : Nat} {cs : List (Receipt (model g))} {a : Assign (model g).Val}

/-- In a canonical beta check, the left diagonal's application and the
right diagonal's universe both constrain the very same root request. -/
theorem beta {redex result : Pattern} {is : List Pattern}
    {f x : Receipt (model g)}
    (seen : Replay.verify test p.declarations p.inferences (.rule i a n cs) q)
    (included : r ∈ p.conversions) (origin : p.inferences[i]? = some r.inference)
    (args : q.concl.2 = redex :: result :: is)
    (lhs : cs[Replay.guardCount r]? = some f)
    (rhs : cs[Replay.guardCount r + 1]? = some x)
    (app : direct outer inner p.inferences f)
    (sort : uses p.inferences (hierarchy outer inner) x) :
    domain [redex] = (level [redex]).map (fun v => surround outer (surround inner v)) ∧
    is[0]? = (inside result (some 0)).map (fun v => surround outer (surround inner v)) := by
  obtain ⟨l,h,left,right,first,last⟩ :=
    Replay.exact_children seen included origin args lhs rhs
  have req := required left app
  have idx := index right sort
  rw [first] at req
  erw [last,whole] at idx
  exact ⟨req,idx⟩

#print axioms recognized
#print axioms required
#print axioms beta

end Patterns.Fields

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
