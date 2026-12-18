module

public import Mettapedia.GSLT.Compilation.Correctness.SortEvidence
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ExplicitSortArguments

/-!
# All formations of a family of judgment declarations

A source position can have several typed readings. Its variables range
over the declared sorts of that rule. A reading supplies a solution to
the sort equations and the reconstructed terms at that solution.
The compiler accepts a finite telescope instead of an assignment on
every possible variable. Every valid solution gives a site, and every
accepted telescope determines a valid solution.

At a use of the rule, its parameters can be instantiated afresh and
its premises can extend the caller's context. The source derivation
below states this directly. Its equivalence to the emitted sequent
firings does not require the principal solution to be ground.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations arities atSorts Components frame)
open HypotheticalJudgments (Sequent JudgmentAt HypotheticalPresentation)
open SortEvidence (bounded accepts)
open Unification (Solves rigid)
open LbnfDecode (Decode)

variable {H : Sorts} {V : Type}

/-- A solution may choose any value for an underdetermined variable.
Only the values at allocated positions are relevant. -/
def Solved (p : SortInference.Problem H V) (ts : List (Ty H V)) : Prop :=
  ts.length = p.next ∧ bounded p ∧
  ∃ σ, Solves σ p.constraints ∧ ∀ i : Fin ts.length, σ i.val = rigid (ts.get i)

theorem solved_iff [DecidableEq V] (p : SortInference.Problem H V) (ts : List (Ty H V)) :
    Solved p ts ↔ accepts p ts := by
  rw [SortEvidence.accepts_iff]
  constructor
  · rintro ⟨size,valid,σ,solved,values⟩
    refine ⟨⟨size,valid⟩,?_⟩
    have agree : ∀ i < p.next, SortInference.assignment ts i = σ i := by
      intro i hi
      have inside : i < ts.length := hi.trans_eq size.symm
      simpa [SortInference.assignment,inside] using (values ⟨i,inside⟩).symm
    intro e mem
    have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid _ mem)
    exact (SortEvidence.instantiate_bounded agree both.1).trans
      ((solved e mem).trans (SortEvidence.instantiate_bounded agree both.2).symm)
  · rintro ⟨⟨size,valid⟩,solved⟩
    refine ⟨size,valid,_,solved,?_⟩
    intro i
    simp [SortInference.assignment,i.isLt]

/-- A proposal with every unknown determined must coincide with any
checked sort assignment. A declaration with two distinct assignments
therefore cannot be read by committing to a single proposal. -/
theorem proposal_eq [DecidableEq V] {p : SortInference.Problem H V} {ts xs}
    (proposed : ParametricSource.choices p = .ok ts) (checked : Solved p xs) :
    ts = xs := by
  obtain ⟨len,_,τ,solution,fixed⟩ := checked
  unfold ParametricSource.choices at proposed
  cases answer : Unification.solve p.constraints with
  | none => rw [answer] at proposed; contradiction
  | some σ =>
    rw [answer] at proposed
    dsimp only at proposed
    cases whole : (List.range p.next).mapM (fun i => Unification.close? (σ i)) with
    | none => rw [whole] at proposed; contradiction
    | some ys =>
      rw [whole] at proposed
      have idnt : ys = ts := Except.ok.inj proposed
      subst ts
      have all := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp whole)
      refine List.ext_getElem (by simpa [len] using all.1.symm) ?_
      intro i hy hx
      have small : i < (List.range p.next).length := by simpa [←len] using hx
      have chosen := all.2 i small hy
      simp only [List.get_eq_getElem,List.getElem_range] at chosen
      have agree := (Unification.determined answer chosen solution).symm.trans (fixed ⟨i,hx⟩)
      have found := (Unification.close?_iff _ _).mpr agree
      have self := (Unification.close?_iff (rigid ys[i]) ys[i]).mpr rfl
      exact Option.some.inj (self.symm.trans found)

variable (d : Declarations H)

abbrev Position := Fin d.rules.length
abbrev Variables (i : Position d) := Parameter (d.rules.get i).names
abbrev Arguments (i : Position d) := List (Ty H (Variables d i))
abbrev Scope (i : Position d) (ts : Arguments d i) := atSorts d (d.rules.get i).body ts
abbrev Body (i : Position d) (ts : Arguments d i) := ParametricSource.RuleBody (Scope d i ts)

/-- The terms must actually form the inference at the indicated
position. In particular every explicitly written sort argument is fixed. -/
structure Formed (i : Position d) (ts : Arguments d i) (body : Body d i ts) : Prop where
  sorts : ∃ p, SortInference.constraints d (d.rules.get i).body = .ok p ∧ Solved p ts
  terms : ParametricSource.reconstruct d (d.rules.get i).body ts = .ok body

def validate (i : Position d) (ts : Arguments d i) : Decode (Body d i ts) := do
  let p ← SortInference.constraints d (d.rules.get i).body
  unless accepts p ts do throw "the assigned sorts do not satisfy the source equations"
  ParametricSource.reconstruct d (d.rules.get i).body ts

theorem validate_iff (i : Position d) (ts : Arguments d i) (body : Body d i ts) :
    validate d i ts = .ok body ↔ Formed d i ts body := by
  constructor
  · intro h
    unfold validate at h
    cases hp : SortInference.constraints d (d.rules.get i).body with
    | error msg => rw [hp] at h; contradiction
    | ok p =>
      rw [hp] at h
      simp only [bind,Except.bind] at h
      split at h
      · rename_i accepted
        exact ⟨⟨p,hp,(solved_iff _ _).mpr accepted⟩,h⟩
      · contradiction
  · rintro ⟨⟨p,hp,solved⟩,typed⟩
    simp only [validate,hp,(solved_iff _ _).mp solved,bind,Except.bind,typed,ite_true]

theorem Formed.explicit {i : Position d} {ts : Arguments d i} {body : Body d i ts}
    (h : Formed d i ts body) {p}
    (found : SortInference.constraints d (d.rules.get i).body = .ok p) :
    ∀ a ∈ (d.rules.get i).body.instances, SortInference.Respects (SortInference.assignment ts) p a := by
  obtain ⟨q,hq,s⟩ := h.sorts
  obtain rfl := Except.ok.inj (hq.symm.trans found)
  exact SortInference.explicit_sorts hq ((SortEvidence.accepts_iff _ _).mp ((solved_iff _ _).mp s)).2

theorem unique_if_admitted (ok : ParametricSource.admitted d)
    {i : Position d} {ts us : Arguments d i} {x : Body d i ts} {y : Body d i us}
    (a : Formed d i ts x) (b : Formed d i us y) : ts = us := by
  have known := List.all_eq_true.mp ok _ (List.get_mem d.rules i)
  obtain ⟨p,hp,left⟩ := a.sorts
  obtain ⟨q,hq,right⟩ := b.sorts
  obtain rfl := Except.ok.inj (hp.symm.trans hq)
  unfold ParametricSource.site at known
  cases h : ParametricSource.elaborate d (d.rules.get i).body with
  | error msg => rw [h] at known; contradiction
  | ok body =>
    unfold ParametricSource.elaborate at h
    rw [hp] at h
    simp only [bind,Except.bind] at h
    cases proposal : ParametricSource.choices p with
    | error msg => rw [proposal] at h; contradiction
    | ok args => exact (proposal_eq proposal left).symm.trans (proposal_eq proposal right)

structure Site where
  position : Position d
  arguments : Arguments d position
  body : Body d position arguments
  checked : validate d position arguments = .ok body

/-- All source rules have at least one well-formed reading. -/
def Admissible : Prop := ∀ i : Position d, ∃ ts body, Formed d i ts body

theorem admissible_iff : Admissible d ↔ Function.Surjective (Site.position (d := d)) := by
  constructor
  · intro all i
    obtain ⟨ts,b,ok⟩ := all i
    exact ⟨⟨i,ts,b,(validate_iff d i ts b).mpr ok⟩,rfl⟩
  · intro onto i
    obtain ⟨⟨j,ts,b,checked⟩,rfl⟩ := onto i
    exact ⟨ts,b,(validate_iff d j ts b).mp checked⟩

/-! The restriction to ordinary sequents. The general formation
remains the source of every allowed site. -/

namespace Sequents

abbrev Body (i : Position d) (ts : Arguments d i) := Components (Scope d i ts)

structure Site where
  position : Position d
  arguments : Arguments d position
  body : Body d position arguments
  checked : validate d position arguments =
    .ok (ParametricSource.claims (Scope d position arguments) body)

def Site.origin (s : Site d) : FamilyFormation.Site d :=
  ⟨s.position,s.arguments,ParametricSource.claims (Scope d s.position s.arguments) s.body,s.checked⟩

def restrict (s : FamilyFormation.Site d) : Option (Site d) :=
  match h : s.body.1.mapM ParametricSource.Condition.sequent with
  | none => none
  | some qs => some ⟨s.position,s.arguments,(qs,s.body.2),by
      rw [s.checked]
      exact congrArg Except.ok (Prod.ext ((ParametricSource.project _).mp h) rfl)⟩

theorem restrict_origin (s : Site d) : restrict d s.origin = some s := by
  obtain ⟨i,ts,⟨qs,j⟩,ok⟩ := s
  unfold restrict
  have found : (qs.map ParametricSource.Condition.claim).mapM ParametricSource.Condition.sequent = some qs :=
    (ParametricSource.project _).mpr rfl
  split <;> rename_i h
  · cases h.symm.trans found
  · cases h.symm.trans found
    rfl

def program : SortInstantiation.HypotheticalFamily (constructors d) (relations d) where
  Site := Site d
  Parameters s := Variables d s.position
  rule s := ParametricSource.inference (Scope d s.position s.arguments) s.body

variable {d} (B : Frame (objects d V))

/-- The source rules, before translation. A use chooses a valid
formation, its parameter substitution and one contextual assignment.
Each child sees its own weakened copy of the caller's context. -/
inductive Derives (d : Declarations H) (B : Frame (objects d V)) :
    Sequent (arities d V) B → Prop where
  | hypothesis {Γ : List (Ty H V)}
      {hs : List (JudgmentAt (arities d V) B Γ)}
      {j : JudgmentAt (arities d V) B Γ}
      (member : j ∈ hs) : Derives d B ⟨Γ,hs,j⟩
  | rule (i : Position d) (ts : Arguments d i) (body : Body d i ts)
      (formed : Formed d i ts (ParametricSource.claims (Scope d i ts) body))
      (σ : Variables d i → Ty H V)
      (θ : Assignment
        ((SortInstantiation.change (constructors d) (relations d) σ).frame
          (frame (Scope d i ts))).arity B.arity)
      (hs : List (JudgmentAt (arities d V) B []))
      (children : ∀ p ∈ body.1, Derives d B ((SortInstantiation.under σ p).sequent θ hs)) :
      Derives d B ⟨[],hs,(SortInstantiation.atContext σ body.2).instantiate θ⟩

theorem instances_iff {s : Sequent (arities d V) B} :
    ((program d).instances V).Derives s ↔ Derives d B s := by
  constructor
  · intro h
    induction h with
    | hypothesis member => exact .hypothesis member
    | rule site θ hs _ ih =>
      obtain ⟨⟨i,ts,body,ok⟩,σ⟩ := site
      exact .rule i ts body ((validate_iff d i ts (ParametricSource.claims (Scope d i ts) body)).mp ok) σ θ hs
        (fun p member => ih _ (List.mem_map_of_mem member))
  · intro h
    induction h with
    | hypothesis member => exact .hypothesis member
    | rule i ts body formed σ θ hs _ ih =>
      let site : Site d := ⟨i,ts,body,(validate_iff d i ts (ParametricSource.claims _ body)).mpr formed⟩
      refine HypotheticalPresentation.Derives.rule (G := (program d).instances V)
        ⟨site,σ⟩ θ hs ?_
      intro premise member
      change premise ∈ body.1.map (SortInstantiation.under σ) at member
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
      exact ih p hp

/-- At every ambient frame, the compiled rules with all accepted
formations give exactly the sequents derivable from the declaration
family. No choice of a principal reading enters either quantifier. -/
theorem transform_iff (s : Sequent (arities d V) B) :
    (((program d).instances V).sequents.firings (fun q (_ : Unit) => Sequent.encode q)).calls.leastModel
        s () ↔ Derives d B s :=
  ((program d).transform_iff s).trans (instances_iff B)

end Sequents

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.unique_if_admitted
#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Formed.explicit
#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.validate_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Sequents.transform_iff
