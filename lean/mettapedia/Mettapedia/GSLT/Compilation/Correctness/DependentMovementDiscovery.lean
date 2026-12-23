module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTransfer
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementEnumeration

/-!
# Discovering dependent movement proofs without a type oracle

Each finite address supplies a table of type proposals, a reading
of the source files, a query and a proof. Membership in the search
is equivalent to a typed derivation from that source under some
interpretation of its omitted types.

For any particular interpretation, the stronger theorem retains
the exact parse, chosen declarations, scoped arguments, and proof.
Only the representation of the finitely many suggestions changes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

namespace Advice

open MovementTelescopes (Site Origin)
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open ParametricDecode (Hypothesis)


open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Enumeration (strings)
open DependentJudgments.Listing (terms contexts)
open ModuleGrammar (Files Reader)
open Motion.Listing (Observation Witness)

def questions : Enumeration Question :=
  let fields := fun n => (contexts n).product (terms n)
  ((Enumeration.encodable Nat).sigma fields).image
    (fun p => ⟨p.1,p.2.1,p.2.2⟩)
    (fun q => ⟨⟨q.size,q.context,q.subject⟩,rfl⟩)

def replies (x : Question) : Enumeration (Reply x) :=
  ((Enumeration.encodable Unit).sum (terms x.size)).image
    (Sum.elim (fun _ => none) some)
    (fun | none => ⟨.inl (),rfl⟩ | some t => ⟨.inr t,rfl⟩)

def origins : Enumeration MovementTelescopes.Origin :=
  let number := Enumeration.encodable Nat
  let files := (strings.product number).lists
  (files.product (number.product (strings.product (number.product (number.product number))))).image
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩)
    (fun o => ⟨(o.imports,o.instanceIndex,o.owner,o.block,o.position,o.reading),rfl⟩)

def tables : Enumeration Tables :=
  (origins.product (questions.sigma replies).lists).lists

variable (selection : Option String) (R : Reader) (input : Files String)

def observations (rank : Nat) : List (Tables × Observation) :=
  match (Encodable.decode rank : Option (Nat × Nat)) with
  | none => []
  | some (i,j) =>
    match tables.atRank i with
    | none => []
    | some ts => (Listing.observations selection (read ts) R input j).map (fun h => (ts,h))

theorem membership (ts : Tables) (out : Observation) :
    (∃ n, (ts,out) ∈ observations selection R input n) ↔
      ∃ i, out ∈ Listing.observations selection (read ts) R input i := by
  constructor
  · rintro ⟨rank,found⟩
    unfold observations at found
    split at found
    · contradiction
    · rename_i i j _
      split at found
      · contradiction
      · obtain ⟨p,seen,same⟩ := List.mem_map.mp found
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        exact ⟨j,seen⟩
  · rintro ⟨j,yes⟩
    obtain ⟨i,atIndex⟩ := tables.reaches ts
    refine ⟨Encodable.encode (i,j),?_⟩
    simp only [observations,Encodable.encodek,atIndex]
    exact List.mem_map.mpr ⟨out,yes,rfl⟩

theorem sound {rank : Nat} {ts : Tables} {out : Observation}
    (mem : (ts,out) ∈ observations selection R input rank) :
    ∃ files, R.Parses input files ∧ Provides selection (read ts) files out.theory ∧
      out.theory.Formed ∧ TypedDerives out.theory out.request := by
  obtain ⟨p,T,q,w⟩ := out
  obtain ⟨i,found⟩ := (membership selection R input ts _).mp ⟨rank,mem⟩
  exact (Listing.all_answers T q selection (read ts) R input).mp ⟨i,p,w,found⟩

variable (T : Theory) (q : Query T)

def transfer (ts : Tables) (valid : Installed T (read ts))
    (p : Reader.Parse) (w : Witness T q) : Observation :=
  ⟨p,reread T (read ts) valid,q,w.1,recordAt T (read ts) valid w.2⟩

theorem exact_proof (p : Reader.Parse) (w : Witness T q) (choice : Advice)
    (parsed : R.interpret input (load selection choice) p = some T)
    (accepted : accept T q w.1 w.2) :
    ∃ (ts : Tables) (valid : Installed T (read ts)) (n : Nat),
      (ts,transfer T q ts valid p w) ∈ observations selection R input n := by
  obtain ⟨ts,_,valid⟩ := installed T
  refine ⟨ts,valid,(membership selection R input ts _).mpr ?_⟩
  apply (Listing.exact_record (reread T (read ts) valid) q selection (read ts) R input p
    (w.1,recordAt T (read ts) valid w.2)).mpr
  obtain ⟨docs,syntaxTree,chosen⟩ := Option.bind_eq_some_iff.mp parsed
  have original := (load_iff ..).mp chosen
  refine ⟨Option.bind_eq_some_iff.mpr ⟨docs,syntaxTree,(load_iff ..).mpr ?_⟩,?_⟩
  · exact ⟨original.1,recompiled T _ valid⟩
  · exact (same_result T _ valid q w.1 w.2).trans accepted

theorem same_judgment (choice : Advice) (valid : Installed T choice) :
    TypedDerives (reread T choice valid) q ↔ TypedDerives T q := by
  let U := reread T choice valid
  erw [typed_iff (reread T choice valid) q,typed_iff T q,← check_iff (reread T choice valid) q,
    ← check_iff T q]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨log,ok⟩
    exact ⟨recordAt U T.advice T.installed log,(same_check U T.advice T.installed q log).trans ok⟩
  · rintro ⟨log,ok⟩
    exact ⟨recordAt T choice valid log,(same_check T choice valid q log).trans ok⟩

/-- A fixed typed query is found at precisely those readings of its
original source for which it has a derivation. -/
theorem discovery_iff :
    (∃ (ts : Tables) (valid : Installed T (read ts)) (n : Nat) (p : Reader.Parse), ∃ proof,
      (ts,Observation.mk p (reread T (read ts) valid) q proof) ∈ observations selection R input n) ↔
      ∃ files, R.Parses input files ∧ Provides selection T.advice files T ∧
        T.Formed ∧ TypedDerives T q := by
  constructor
  · rintro ⟨ts,valid,n,p,proof,result⟩
    obtain ⟨files,syntaxTree,source,formed,derived⟩ := sound selection R input result
    let U := reread T (read ts) valid
    exact ⟨files,syntaxTree,⟨source.1,exactly T⟩,(T.verified.mp (U.verified.mpr formed)),
      (same_judgment T q _ valid).mp derived⟩
  · intro possible
    obtain ⟨n,p,w,hit⟩ := (Listing.all_answers T q selection T.advice R input).mpr possible
    obtain ⟨parsed,accepted⟩ := (Listing.exact_record T q selection T.advice R input p w).mp ⟨n,hit⟩
    obtain ⟨ts,valid,k,found⟩ := exact_proof selection R input T q p w T.advice parsed accepted
    exact ⟨ts,valid,k,p,_,found⟩

end Advice

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Advice.exact_proof
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Advice.discovery_iff
