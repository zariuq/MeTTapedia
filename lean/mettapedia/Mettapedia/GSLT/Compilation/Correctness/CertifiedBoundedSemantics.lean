module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedBoundedProgram
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNumericEnumeration
public import Mettapedia.GSLT.Compilation.Correctness.SchematicEnumeration

/-!
# The hidden assignment in a checked inference

The installed rewrite tests one tuple and has a unique primitive
witness on success. A derivation of the judgment can additionally
choose the third argument of the tuple.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded

open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EngineCoded.Schematic.Uniform
open ScopedSearch.Parameter (accept proof)
open FormationLaws.Patterns (use ren ren_id)
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)

variable (test : Pattern → Bool)

private def singleton := LanguageDef.Source.ofRows "Ask" [] [] [] [rule]

theorem checked (x : Pattern) (w : Witness) :
    checkStep (accept test) stage.definition x w =
      checkStep (accept test) ScopedSearch.Parameter.language x w := by
  rw [checkStep_language (L' := singleton) _ selected_rules]
  cases w with
  | rule i b ws =>
    cases i with
    | zero =>
      cases ws with
      | nil => rfl
      | cons w ws => cases w <;> cases ws <;> rfl
    | succ i => rfl
  | _ => rfl

theorem primitive (x y : Pattern) (w : Witness) :
    StepValid (accept test) stage.definition x w y ↔
      test x ∧ y = yes ∧ w = proof x := by
  rw [← checkStep_eq_some_iff,checked,checkStep_eq_some_iff]
  exact ScopedSearch.Parameter.controls test x y w

theorem lookup (x : Pattern) :
    Step (accept test) stage.definition x yes ↔ test x := by
  constructor
  · rintro ⟨w,ok⟩
    exact ((primitive test _ _ _).mp ok).1
  · intro h
    exact ⟨proof x,(primitive test _ _ _).mpr ⟨h,rfl,rfl⟩⟩

abbrev system := problem (accept test)
abbrev base := (system test).atBound 0

def question (x y : Pattern) : (system test).system.Judgment :=
  (base test).root (⟨1,by change 1 < 2; decide⟩,[x,y])

def values (x y t : Pattern) : Values := [("x",0,x),("y",0,y),("t",0,t)]

def receipt (x y t : Pattern) : Receipt := .rule 0 (values x y t) []

theorem closed (x y t : Pattern) : (triple x y t).isWellScopedAt 0 ↔
    x.isWellScopedAt 0 ∧ y.isWellScopedAt 0 ∧ t.isWellScopedAt 0 := by
  simp [triple,Pattern.isWellScopedAt,Pattern.isWellScopedListAt]

def Valid (x y t : Pattern) : Prop :=
  (triple x y t).isWellScopedAt 0 ∧ test (triple x y t)

theorem read_x (x y t : Pattern) : use 0 (Family.assign (values x y t)) "x" = some x :=
  congrArg some (ren_id x)

theorem read_y (x y t : Pattern) : use 0 (Family.assign (values x y t)) "y" = some y :=
  congrArg some (ren_id y)

theorem read_t (x y t : Pattern) : use 0 (Family.assign (values x y t)) "t" = some t :=
  congrArg some (ren_id t)

def conclusion (a : Assign Pattern) : Option (base test).J :=
  (use 0 a "x").bind fun u => (use 0 a "y").bind fun v =>
    some (⟨1,by change 1 < 2; decide⟩,[u,v])

theorem conclusion_eq (a : Assign Pattern) :
    readCall (base test).object headers [] a row.conclusion = conclusion test a := by
  change ((use 0 a "x").bind fun u =>
    ((use 0 a "y").bind fun v => some [v]).map (u :: ·)).map
    (fun xs => ((⟨1,by decide⟩ : Fin 2),xs)) = _
  unfold conclusion
  cases use 0 a "x" <;> cases use 0 a "y" <;> rfl

def source (a : Assign Pattern) :=
  (use 0 a "x").bind fun x => (use 0 a "y").bind fun y =>
    (use 0 a "t").map fun t => triple x y t

theorem source_eq (a : Assign Pattern) :
    (base test).object.read T [] a (triple (.fvar "x") (.fvar "y") (.fvar "t")) =
      source a := by
  change (((use 0 a "x").bind fun u => ((use 0 a "y").bind fun v =>
    ((use 0 a "t").bind fun w => some [w]).map (v :: ·)).map (u :: ·)).bind
    (FormationLaws.Patterns.build "Triple")) = _
  unfold source
  cases use 0 a "x" <;> cases use 0 a "y" <;> cases use 0 a "t" <;> rfl

abbrev InstanceAt (x y : Pattern) :=
  Instance (base test).object headers row (question test x y).concl

def instanceAt {x y t : Pattern} (ok : Valid test x y t) : InstanceAt test x y where
  assign := Family.assign (values x y t)
  concl := by
    rw [conclusion_eq,conclusion,read_x,read_y]
    rfl
  premises := fun _ h => (List.not_mem_nil h).elim
  facts := fun _ h => (List.not_mem_nil h).elim
  conditions := by
    intro c seen
    change c ∈ [Condition.mk [] (.holds .step) T T
      (triple (.fvar "x") (.fvar "y") (.fvar "t")) yes] at seen
    obtain rfl := List.mem_singleton.mp seen
    refine ⟨triple x y t,yes,?_,rfl,ok.1,rfl,(lookup test _).mpr ok.2⟩
    exact (source_eq test _).trans (by rw [source,read_x,read_y,read_t]; rfl)

theorem inversion (x y : Pattern) (d : InstanceAt test x y) :
    ∃ t, Valid test x y t := by
  have check := d.concl
  erw [conclusion_eq test d.assign,conclusion] at check
  obtain ⟨u,hx,rest⟩ := Option.bind_eq_some_iff.mp check
  obtain ⟨v,hy,eq⟩ := Option.bind_eq_some_iff.mp rest
  have same : [u,v] = [x,y] := (Prod.mk.inj (Option.some.inj eq)).2
  simp only [List.cons.injEq] at same
  obtain ⟨rfl,rfl,_⟩ := same
  obtain ⟨a,b,left,right,ok⟩ := d.conditions
    ⟨[],.holds .step,T,T,triple (.fvar "x") (.fvar "y") (.fvar "t"),yes⟩ List.mem_cons_self
  have src : source d.assign = some a := (source_eq test d.assign).symm.trans left
  change some yes = some b at right
  obtain rfl := Option.some.inj right
  unfold source at src
  erw [hx,hy,Option.bind_some,Option.bind_some] at src
  obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp src
  exact ⟨t,ok.1,(lookup test _).mp ok.2.2⟩

def evidence {x y t : Pattern} (ok : Valid test x y t) :
    Derivation (system test).system (question test x y) :=
  .node (.inr ⟨⟨0,by change 0 < 1; decide⟩,instanceAt test ok⟩) (fun i => Fin.elim0 i)

theorem proper {x y t : Pattern} (ok : Valid test x y t) :
    (system test).Representable (evidence test ok) := by
  refine ⟨⟨Family.domain (values x y t),?_⟩,fun i => Fin.elim0 i⟩
  apply Family.scoped_of_values (depth := 0) (xs := values x y t)
  obtain ⟨hx,hy,ht⟩ := (closed ..).mp ok.1
  exact List.forall_mem_cons.mpr ⟨hx,List.forall_mem_cons.mpr
    ⟨hy,List.forall_mem_singleton.mpr ht⟩⟩

theorem provable_iff (x y : Pattern) :
    Numeric.Provable (system test) (question test x y) ↔ ∃ t, Valid test x y t := by
  constructor
  · rintro ⟨⟨r,_⟩,_⟩
    cases r with
    | inl v => cases v
    | inr p =>
      obtain ⟨i,d⟩ := p
      change Fin 1 at i
      have eq : i = ⟨0,by decide⟩ := Subsingleton.elim _ _
      subst i
      exact inversion test x y d
  · rintro ⟨t,ok⟩
    exact ⟨_,proper test ok⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded
