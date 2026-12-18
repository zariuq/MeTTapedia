module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementSources
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTyping
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementAgreement
public import Mettapedia.GSLT.Compilation.Correctness.DependentListings

/-!
# Listing finite proofs of dependent movement

The search includes open contexts, hypotheses, substitutions into
rule telescopes, directed equation uses and full lists of intermediate
steps. A finite address describes a candidate. Only the ordinary
typed reader determines whether that candidate is evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

namespace Listing

open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Hosting.Premises.ReturnReplay (histories)
open ModuleGrammar (Files Reader)
open DependentJudgments.Listing (terms contexts calls assignments receipts)

def endpoints (n : Nat) : Enumeration (Endpoint n) :=
  ((terms n).product (terms n)).image (fun t => ⟨t.1,t.2⟩) (fun a => ⟨(a.type,a.value),rfl⟩)

abbrev Three (n : Nat) := Term n × Term n × Term n

def triples (n : Nat) : Enumeration (Three n) :=
  (terms n).product ((terms n).product (terms n))

abbrev GoalCode (ds : Signature) (n : Nat) :=
  Call ds n ⊕ Three n ⊕ Three n ⊕
    (Endpoint n × Endpoint n) ⊕ (Endpoint n × Endpoint n) ⊕ (Endpoint n × Endpoint n)

def goal : GoalCode ds n → Goal ds n
  | .inl q => .judgment q
  | .inr (.inl (a,x,y)) => .equation a x y
  | .inr (.inr (.inl (a,x,y))) => .apart a x y
  | .inr (.inr (.inr (.inl (x,y)))) => .step x y
  | .inr (.inr (.inr (.inr (.inl (x,y))))) => .path x y
  | .inr (.inr (.inr (.inr (.inr (x,y))))) => .absent x y

def goals (ds : Signature) (n : Nat) : Enumeration (Goal ds n) :=
  let pair := (endpoints n).product (endpoints n)
  let codes := (calls ds n).sum ((triples n).sum ((triples n).sum (pair.sum (pair.sum pair))))
  codes.image goal (by
    intro g
    cases g with
    | judgment q => exact ⟨.inl q,rfl⟩
    | equation a x y => exact ⟨.inr (.inl (a,x,y)),rfl⟩
    | apart a x y => exact ⟨.inr (.inr (.inl (a,x,y))),rfl⟩
    | step x y => exact ⟨.inr (.inr (.inr (.inl (x,y)))),rfl⟩
    | path x y => exact ⟨.inr (.inr (.inr (.inr (.inl (x,y))))),rfl⟩
    | absent x y => exact ⟨.inr (.inr (.inr (.inr (.inr (x,y))))),rfl⟩)

variable (T : Theory)

def requests : Enumeration (Query T) :=
  let fields := fun n =>
    (contexts n).product ((calls T.judgments n).lists.product (goals T.judgments n))
  ((Enumeration.encodable Nat).sigma fields).image
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩)
    (fun q => ⟨⟨q.depth,q.context,q.assumptions,q.goal⟩,rfl⟩)

abbrev Chain := List (Query T × Bool)
def chains : Enumeration (Chain T) := ((requests T).product (Enumeration.encodable Bool)).lists

abbrev RuleAt (n : Nat) := Σ i : T.Index, Assignment (T.atIndex i).size n

def applications (n : Nat) : Enumeration (RuleAt T n) :=
  (Enumeration.encodable T.Index).sigma fun i => assignments (T.atIndex i).size n

abbrev Local (n : Nat) := Σ hs : List (Call T.judgments n),
  Fin hs.length ⊕ RuleAt T n ⊕ (Three n × Chain T)

def positions (n : Nat) : Enumeration (Local T n) :=
  (calls T.judgments n).lists.sigma fun hs =>
    (Enumeration.encodable (Fin hs.length)).sum
      ((applications T n).sum ((triples n).product (chains T)))

def cite : Query T ⊕ (Σ n, Context n × Local T n) → Citation T
  | .inl q => .structural q
  | .inr ⟨_,Γ,hs,.inl i⟩ => .assumption Γ hs i
  | .inr ⟨_,Γ,hs,.inr (.inl ⟨i,args⟩)⟩ => .site i Γ hs args
  | .inr ⟨_,Γ,hs,.inr (.inr ((a,x,y),links))⟩ => .conversion Γ hs a x y links

def citations : Enumeration (Citation T) :=
  let localCases := (Enumeration.encodable Nat).sigma fun n => (contexts n).product (positions T n)
  ((requests T).sum localCases).image (cite T) (by
    intro c
    cases c with
    | structural q => exact ⟨.inl q,rfl⟩
    | assumption Γ hs i => exact ⟨.inr ⟨_,Γ,hs,.inl i⟩,rfl⟩
    | site i Γ hs args => exact ⟨.inr ⟨_,Γ,hs,.inr (.inl ⟨i,args⟩)⟩,rfl⟩
    | conversion Γ hs a x y links =>
      exact ⟨.inr ⟨_,Γ,hs,.inr (.inr ((a,x,y),links))⟩,rfl⟩)

def tickets : Enumeration (Ticket T) :=
  let checks := fun c => receipts (activate T c).obligations.checks
  ((citations T).sigma checks).image (fun p => ⟨p.1,p.2⟩) (fun t => ⟨⟨t.citation,t.evidence⟩,rfl⟩)

def transports : Enumeration (PathConversion.Use (Query T)) :=
  ((chains T).product ((requests T).product (chains T))).image
    (fun t => ⟨t.1,t.2.1,t.2.2⟩) (fun u => ⟨(u.left,u.center,u.right),rfl⟩)

def records : Enumeration (Record T) :=
  let proof := (tickets T).sum ((transports T).product (tickets T))
  histories (requests T) (Enumeration.encodable Unit) (proof.sum (requests T).lists)

variable (q : Query T)

abbrev Witness := Receipts (T.declarations ++ q.requirements) × Record T

def proofs : Enumeration (Witness T q) :=
  (receipts (T.declarations ++ q.requirements)).product (records T)

def search (rank : Nat) := ((proofs T q).atRank rank).any (fun p => accept T q p.1 p.2)

theorem search_iff :
    (∃ i, search T q i) ↔ T.Formed ∧ TypedDerives T q := by
  rw [← replay_typed]
  unfold search
  rw [Enumeration.search_iff]
  exact ⟨fun ⟨p,ok⟩ => ⟨p.1,p.2,ok⟩,fun ⟨h,log,ok⟩ => ⟨(h,log),ok⟩⟩

theorem from_files (selection : Option String) (advice : Advice) (R : Reader)
    (input : Files String) :
    (∃ h p i, (p,T) ∈ R.enumerate input (load selection advice) h ∧ search T q i) ↔
      ∃ docs, R.Parses input docs ∧ Provides selection advice docs T ∧
        T.Formed ∧ TypedDerives T q := by
  simp only [exists_and_left,exists_and_right,search_iff,source_iff]
  rw [← exists_and_right]
  exact exists_congr fun _ => and_assoc

/-- A single rank addresses the parser and the entire typed witness.
Each successful result retains its exact syntax and proof, including
the choices in the event of repeated declarations. -/
structure Observation where
  parse : Reader.Parse
  theory : Theory
  request : Query theory
  proof : Witness theory request

variable (selection : Option String) (advice : Advice) (R : Reader) (input : Files String)

def observations (rank : Nat) : List Observation :=
  match (Encodable.decode rank : Option (Nat × Nat)) with
  | none => []
  | some (h,i) => (R.enumerate input (load selection advice) h).filterMap fun (parse,U) => do
    let ⟨a,t⟩ ← ((requests U).sigma (proofs U)).atRank i
    guard (accept U a t.1 t.2)
    return ⟨parse,U,a,t⟩

theorem exact_record (p : Reader.Parse) (w : Witness T q) :
    (∃ rank, Observation.mk p T q w ∈ observations selection advice R input rank) ↔
      R.interpret input (load selection advice) p = some T ∧ accept T q w.1 w.2 := by
  constructor
  · rintro ⟨rank,seen⟩
    unfold observations at seen
    split at seen
    · contradiction
    · rename_i h i encoded
      obtain ⟨⟨r,U⟩,read,valid⟩ := List.mem_filterMap.mp seen
      simp only [guard,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at valid
      obtain ⟨⟨a,t⟩,_,_,ok,same⟩ := valid
      cases same
      exact ⟨(R.enumerate_at ..).mp ⟨h,read⟩,by split at ok <;> first | assumption | contradiction⟩
  · rintro ⟨selected,ok⟩
    obtain ⟨h,read⟩ := (R.enumerate_at ..).mpr selected
    obtain ⟨i,seen⟩ := ((requests T).sigma (proofs T)).reaches ⟨q,w⟩
    refine ⟨Encodable.encode (h,i),?_⟩
    simp only [observations,Encodable.encodek]
    exact List.mem_filterMap.mpr ⟨(p,T),read,by simp [seen,ok]⟩

theorem all_answers :
    (∃ rank p w, Observation.mk p T q w ∈ observations selection advice R input rank) ↔
      ∃ docs, R.Parses input docs ∧ Provides selection advice docs T ∧
        T.Formed ∧ TypedDerives T q := by
  rw [← from_files]
  constructor
  · rintro ⟨rank,p,w,emitted⟩
    obtain ⟨read,valid⟩ := (exact_record T q selection advice R input p w).mp ⟨rank,emitted⟩
    obtain ⟨h,parsed⟩ := (R.enumerate_at ..).mpr read
    obtain ⟨i,found⟩ := (proofs T q).reaches w
    exact ⟨h,p,i,parsed,by simp [search,found,valid]⟩
  · rintro ⟨h,p,i,read,valid⟩
    obtain ⟨w,ok⟩ := ((proofs T q).search_iff (fun z => accept T q z.1 z.2)).mp ⟨i,valid⟩
    obtain ⟨rank,emitted⟩ := (exact_record T q selection advice R input p w).mpr
      ⟨(R.enumerate_at ..).mp ⟨h,read⟩,ok⟩
    exact ⟨rank,p,w,emitted⟩

end Listing

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Listing.search_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Listing.from_files
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Listing.all_answers
