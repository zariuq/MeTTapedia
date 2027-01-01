module

public import Mettapedia.Languages.Lean.Spec.SourceAdmission
public import Mettapedia.Languages.Lean.Spec.Versions.MarkedSearch
public import Mettapedia.Languages.Lean.Spec.Versions.Publication

/-!
# Admitting named definitions in a revision

The old declaration judgment checks the domains in the prior library,
then checks every body in the extended library. Hiding theorem proofs
commutes with adding a block of definitions. Thus the two phases give
the corresponding revision judgments with the same universe parameters,
the same order and the actual terms supplied in the source.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source

open _root_.Lean (Name Declaration DefinitionSafety)
open Lean4Lean (VLevel)
open Check Revision

variable {p : AxiomPolicy} {t : Theory} {eqL : List Equation} {fuel U : Nat}
    {s : DefinitionSafety} {ms : List Member}

theorem visible_missing (t : Theory) (n : Name) :
    (t.visible.lookup n).isNone = (t.env.lookup n).isNone := by
  unfold Theory.visible
  cases t.revision with
  | v436 => rfl
  | v438 =>
    simp only [Revision.visible,Env.hideProofs]
    cases t.env.lookup n <;> rfl

theorem visible_block (t : Theory) (U : Nat) (s : DefinitionSafety) (ms : List Member) :
    (t.append (mutualRecords U s ms)).visible =
      (mutualRecords U s ms).foldl Env.extend t.visible := by
  have hide (E : Env) (ci : ConstInfo) (same : ci.hideProof = ci) :
      (E.extend ci).hideProofs = E.hideProofs.extend ci := by
    cases E
    simp only [Env.extend,Env.hideProofs]
    congr 1
    funext n
    by_cases h : n = ci.name <;> simp [h,same]
  unfold Theory.visible Theory.append
  cases t.revision with
  | v436 => rfl
  | v438 =>
    suffices h : ∀ (cs : List Member) (E : Env),
        ((mutualRecords U s cs).foldl Env.extend E).hideProofs =
          (mutualRecords U s cs).foldl Env.extend E.hideProofs from h ms t.env
    intro cs
    induction cs with
    | nil => exact fun _ => rfl
    | cons d cs ih =>
      intro E
      simp only [mutualRecords,List.map_cons,List.foldl_cons] at ih ⊢
      rw [ih,hide _ _ rfl]

private theorem domains (rules : ∀ df ∈ eqL, t.equations df)
    (yes : ∀ d ∈ ms,
      (sortChecked false t.guard t.visible eqL [] U s fuel d.2.1).isSome = true) :
    ∃ ds, mutualInfos U s ds = mutualRecords U s ms ∧
      ∀ d ∈ ds, (d.name,d.type,d.value) ∈ ms ∧
        Derives t U s [] d.type d.type (.sort d.level) := by
  induction ms with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons m ms ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp yes
    obtain ⟨l,found⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨ds,records,typed⟩ := ih rest
    refine ⟨⟨m.1,m.2.1,m.2.2,l⟩ :: ds,?_,List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · exact congrArg (.defnInfo m.1 U m.2.1 m.2.2 s :: ·) records
    · exact ⟨List.mem_cons_self ..,
        Core.lift (sortChecked_sound (arithL := []) rules (fun _ no => nomatch no) found)⟩
    · intro d h
      exact ⟨List.mem_cons_of_mem _ (typed d h).1,(typed d h).2⟩

/-- The rule used by a source submission cannot always be recovered
from the constants that it adds. -/
def grouped : Decl → Bool
  | .defnDecl _ _ _ _ s => decide (s = .unsafe)
  | .mutualDecl .. => true
  | _ => false

/-- The actual check, the choice of rule and the resulting records.
The levels inferred for the members of a block remain available. -/
def Issued (p : AxiomPolicy) (t : Theory) (group : Bool) (cs : List ConstInfo) : Prop :=
  ∃ b : Publication, b.simultaneous = group ∧ b.records = cs ∧ Publication.Checked p t b

theorem Issued.step {g : Bool} {cs : List ConstInfo} (done : Issued p t g cs) :
    Step p t (t.append cs) := by
  obtain ⟨_, _, rfl, checked⟩ := done
  exact checked.step

/-- Only the markings that matter to the submitted bodies are needed. -/
theorem simultaneous_issued (rules : ∀ df ∈ eqL, t.equations df)
    (permission : ∀ d ∈ ms, t.permitted d.2.2 = true)
    (yes : checkDecl false t.guard p t.visible eqL [] fuel (.mutualDecl U s ms) = true) :
    Issued p t true (mutualRecords U s ms) := by
  simp only [checkDecl,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    visible_missing,Option.isNone_iff_eq_none,extendN_eq] at yes
  obtain ⟨⟨⟨⟨⟨nonempty,mode⟩,safety⟩,headers⟩,keys⟩,bodies⟩ := yes
  obtain ⟨ds,records,typed⟩ := domains rules (fun d m => (headers d m).2)
  have names : (mutualInfos U s ds).map ConstInfo.name = ms.map Prod.fst := by
    rw [records,mutualRecords,List.map_map]
    rfl
  have distinct := nodup_of_namesNodupB keys
  have fresh (ci : ConstInfo) (mem : ci ∈ mutualInfos U s ds) :
      isQuotFamily ci.name = false ∧ t.env.lookup ci.name = none := by
    have same := List.mem_map_of_mem (f := ConstInfo.name) mem
    rw [names] at same
    obtain ⟨d,h,key⟩ := List.mem_map.mp same
    rw [← key,isQuotFamily_eq]
    exact (headers d h).1.1.1.1
  have unique := names.symm ▸ distinct
  have grows := Theory.grows_append (fun ci m => (fresh ci m).2) unique
  refine ⟨.block U s ds, rfl, records, ?_⟩
  refine ⟨?_,mode,(safetyAllowed_of_B safety).1,(safetyAllowed_of_B safety).2,
    fun ci h => (fresh ci h).1,fun ci h => (fresh ci h).2,unique,?_,
    fun d h => (typed d h).2,?_⟩
  · intro empty
    subst ds
    cases ms <;> contradiction
  · intro d h
    have present := (typed d h).1
    have fields := (headers _ present).1
    exact ⟨levelWF_of_B fields.1.1.2,levelWF_of_B fields.1.2,fields.2,permission _ present⟩
  · intro d h
    apply Marked.checked (fuel := fuel) (fun df mem => grows.laws (rules df mem))
    rw [records,visible_block]
    exact bodies _ (typed d h).1

theorem simultaneous_step (rules : ∀ df ∈ eqL, t.equations df)
    (permission : ∀ d ∈ ms, t.permitted d.2.2 = true)
    (yes : checkDecl false t.guard p t.visible eqL [] fuel (.mutualDecl U s ms) = true) :
    Step p t (t.append (mutualRecords U s ms)) :=
  (simultaneous_issued rules permission yes).step

/-- The extra information used by a revision. The quotient axiom can
have an edition-specific statement. For recursive code the checked
values need the projection permissions of the originating theory. -/
def permissions (p : AxiomPolicy) (t : Theory) : Decl → Bool
  | .axiomDecl n U A _ => p.allowedAxioms.isNone || Core.canonicalB t.revision t.env n U A
  | .defnDecl _ _ _ v .unsafe => t.permitted v
  | .mutualDecl _ _ members => members.all fun d => t.permitted d.2.2
  | _ => true

private theorem ordinary_step {ci : ConstInfo} (rules : ∀ df ∈ eqL, t.equations df)
    (fresh : (t.visible.lookup ci.name).isNone = true)
    (available : (!quotNameB ci.name) = true)
    (checked : Core.ordinary p t eqL fuel ci = true) :
    Issued p t false [ci] := by
  rw [visible_missing, Option.isNone_iff_eq_none] at fresh
  rw [Bool.not_eq_true', ← isQuotFamily_eq] at available
  exact ⟨.one ci, rfl, rfl, fresh, available, Core.ordinary_sound rules checked⟩

private theorem recursive_definition {n : Name} {A v : Expr}
    (rules : ∀ df ∈ eqL, t.equations df) (allowed : t.permitted v = true)
    (yes : checkDecl false t.guard p t.visible eqL [] fuel (.defnDecl n U A v .unsafe) = true) :
    Issued p t true [.defnInfo n U A v .unsafe] := by
  apply simultaneous_issued (U := U) (s := .unsafe) (ms := [(n,A,v)]) (fuel := fuel) rules
  · exact List.forall_mem_singleton.mpr allowed
  · simp only [checkDecl,ite_true,Bool.and_eq_true] at yes
    obtain ⟨⟨⟨⟨⟨fresh,reserved⟩,safety⟩,a⟩,b⟩,⟨closed,ty⟩,value⟩ := yes
    simp [checkDecl,mutualRecords,fresh,reserved,safety,a,b,closed,ty,value,namesNodupB]

/-- Every named value declaration that passed the common fragment
extends the stronger theory under the additional permissions. No new
body is inferred for an opaque declaration. -/
theorem revision_issued {d : Decl} {raw : Declaration} (rules : ∀ df ∈ eqL, t.equations df)
    (allowed : permissions p t d = true)
    (yes : submit false t.guard p t.visible eqL [] fuel raw = .admitted d) :
    Issued p t (grouped d) d.infos := by
  obtain ⟨reading,test⟩ := admitted_iff.mp yes
  cases reading with
  | assumption distinct ty =>
    simp only [checkDecl,Bool.and_eq_true] at test
    obtain ⟨⟨⟨⟨fresh,policy⟩,_⟩,levels⟩,sorted⟩ := test
    have name := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp policy).1).1
    refine ordinary_step (fuel := fuel) rules ?_ ?_ ?_
    · exact fresh
    · exact name
    simp only [Core.ordinary,Bool.and_eq_true]
    exact ⟨⟨⟨policy,allowed⟩,levels⟩,sorted⟩
  | @definition defn A v _ _ _ =>
    by_cases h : defn.safety = .unsafe
    · rw [h] at test allowed ⊢
      exact recursive_definition rules allowed test
    · simp only [grouped, h, decide_false]
      simp only [checkDecl,h,ite_false,Bool.and_eq_true] at test
      obtain ⟨⟨⟨⟨⟨fresh,name⟩,safety⟩,a⟩,b⟩,ty,value⟩ := test
      refine ordinary_step (fuel := fuel) rules ?_ ?_ ?_
      · exact fresh
      · exact name
      simp only [Core.ordinary,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨safety,h⟩,a⟩,b⟩,ty⟩,value⟩
  | proof distinct ty val =>
    simp only [checkDecl,Bool.and_eq_true] at test
    obtain ⟨⟨⟨⟨⟨fresh,name⟩,a⟩,b⟩,dom⟩,value⟩ := test
    refine ordinary_step (fuel := fuel) rules ?_ ?_ ?_
    · exact fresh
    · exact name
    simp only [Core.ordinary,Bool.and_eq_true]
    refine ⟨⟨⟨a,b⟩,?_⟩,value⟩
    split at dom
    · rename_i l eq
      rw [eq]
      exact dom
    · contradiction
  | opaqueValue distinct ty val =>
    simp only [checkDecl,Bool.and_eq_true] at test
    obtain ⟨⟨⟨⟨⟨fresh,name⟩,safety⟩,a⟩,dom⟩,value⟩ := test
    refine ordinary_step (fuel := fuel) rules ?_ ?_ ?_
    · exact fresh
    · exact name
    simp only [Core.ordinary,Bool.and_eq_true]
    exact ⟨⟨⟨⟨safety,a⟩,decide_eq_true (in_scope val).2⟩,dom⟩,value⟩
  | simultaneous distinct mode fresh agreement members =>
    exact simultaneous_issued rules (List.all_eq_true.mp allowed) test

theorem revision_step {d : Decl} {raw : Declaration} (rules : ∀ df ∈ eqL, t.equations df)
    (allowed : permissions p t d = true)
    (yes : submit false t.guard p t.visible eqL [] fuel raw = .admitted d) :
    Step p t (t.append d.infos) :=
  (revision_issued rules allowed yes).step

theorem revision_history {d : Decl} {raw : Declaration} (prior : History p t)
    (rules : ∀ df ∈ eqL, t.equations df) (allowed : permissions p t d = true)
    (yes : submit false t.guard p t.visible eqL [] fuel raw = .admitted d) :
    History p (t.append d.infos) ∧ Theory.Valid (t.append d.infos) := by
  have next := prior.transport (.single (revision_step rules allowed yes))
  exact ⟨next.1,next.1.valid⟩

end Mettapedia.Languages.Lean.Spec.Source
