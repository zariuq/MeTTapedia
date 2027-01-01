module

public import Mettapedia.Languages.Lean.Spec.Versions.MarkedCounterexample
public import Mettapedia.Languages.Lean.Spec.Admission

/-!
# A marked legacy declaration cannot introduce a missing name

For every fresh definition installed by a single declaration, all
direct constant reads in its body are available in the resulting
library at its mark. An ordinary definition uses the old safe names,
while a simultaneous one can also read its peers. This holds for
arbitrary projection policies and both extension modes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Marked.Legacy

open Source.Permission (names lookup_iff rank bound_iff)
open _root_.Lean (DefinitionSafety Name)
open MarkedCounterexample (owner missing absent dead policy sortOne row)
open Check

variable {E F : Env} {p : AxiomPolicy} {ext : Bool} {pg : ProjGuardPolicy}
    {eqs laws : Equation → Prop} {x A : Expr} {n a : Name} {U : Nat}
    {s : DefinitionSafety}

theorem visible (source : NameSources (NameAvailable E .safe) E eqs .safe)
    (step : TypedDeclStep ext pg p (E,eqs) (F,laws))
    (fresh : E.lookup n = none) (placed : F.lookup n = some (.defnInfo n U A x s))
    (reads : a ∈ names x) : NameAvailable F s a := by
  cases step with
  | addAxiom | addThm | addOpaque =>
    rw [Env.lookup_extend,fresh] at placed
    split at placed <;> cases placed
  | addDef _ _ _ _ _ _ free _ _ _ _ _ _ typed =>
    rw [Env.lookup_extend,fresh] at placed
    split at placed
    · cases placed
      have mentioned := (typed.namesIn source trivial).1
      have safe := bound_iff.mp (Source.Permission.enough mentioned) _ reads
      have accessible : NameAvailable E s a :=
        lookup_iff.mp (Nat.le_trans safe (Nat.zero_le _))
      exact accessible.more (Env.LE.extend free).lookup
    · contradiction
  | addMutual _ _ ds _ _ _ _ _ _ _ _ _ _ value =>
    rcases Env.lookup_foldl_extend placed with ⟨entry,_⟩|old
    · obtain ⟨⟨nm,ty,v,u⟩,member,eq⟩ := List.mem_map.mp entry
      cases eq
      exact lookup_iff.mp (bound_iff.mp (direct (value _ member)) _ reads)
    · rw [fresh] at old
      contradiction
  | addQuot =>
    rcases Env.addQuot_lookup_cases placed with ⟨mem,_⟩|old
    · simp [quotInfos] at mem
    · rw [fresh] at old
      contradiction
  | addInductive =>
    rcases Env.lookup_foldl_extend placed with ⟨mem,_⟩|old
    · have impossible := Block.blockInfos_noDelta _ _ _ mem
      cases impossible
    · rw [fresh] at old
      contradiction

private theorem counterpart {us : List Name} {ds : List _root_.Lean.DefinitionVal}
    {ms : List Source.Member} {d : _root_.Lean.DefinitionVal}
    (pairs : List.Forall₂ (Source.Aligned us) ds ms) (hit : d ∈ ds) :
    ∃ m ∈ ms, Source.Aligned us d m := by
  induction pairs with
  | nil => cases hit
  | cons current _ ih =>
    rcases List.mem_cons.mp hit with rfl|later
    · exact ⟨_,List.mem_cons_self,current⟩
    · obtain ⟨m,member,h⟩ := ih later
      exact ⟨m,List.mem_cons_of_mem _ member,h⟩

/-- All raw named headers use the prior branch. Raw bodies may use
the entire group at the common safety. This follows directly from
the source checker without any hypothesis about the provenance of
the earlier constant table. -/
theorem submitted {ds : List _root_.Lean.DefinitionVal} {ms : List Source.Member}
    {fuel : Nat} {eqL : List Equation} {ops : List NatLitArith.NatOp}
    (known : ∀ law ∈ eqL, eqs law)
    (arith : ∀ op ∈ ops, op.Family ext pg E eqs U s)
    (yes : Source.submit ext pg p E eqL ops fuel (.mutualDefnDecl ds) =
      .admitted (.mutualDecl U s ms)) :
    ∀ d ∈ ds, d.safety = s ∧ d.levelParams.length = U ∧
      Source.Permission.raw E d.type ≤ rank s ∧
      Source.Permission.raw ((mutualRecords U s ms).foldl Env.extend E) d.value ≤ rank s := by
  obtain ⟨reading,test⟩ := Source.admitted_iff.mp yes
  simp only [checkDecl,Bool.and_eq_true,List.all_eq_true,Option.isNone_iff_eq_none,
    extendN_eq] at test
  obtain ⟨⟨⟨_,headers⟩,distinct⟩,bodies⟩ := test
  have fresh : ∀ ci ∈ mutualRecords U s ms, E.lookup ci.name = none := by
    intro ci mem
    obtain ⟨m,member,rfl⟩ := List.mem_map.mp mem
    exact (headers m member).1.1.1.1.2
  have unique : ((mutualRecords U s ms).map ConstInfo.name).Nodup := by
    rw [mutualRecords,List.map_map]
    exact nodup_of_namesNodupB distinct
  have more := Env.LE.foldl_extend fresh unique
  cases reading with
  | @simultaneous first rest _ _ _ _ agree pairs =>
    intro d hit
    obtain ⟨m,member,_,domain,value⟩ := counterpart pairs hit
    have same : d.safety = first.safety ∧ d.levelParams = first.levelParams := by
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨rfl,rfl⟩
      · exact agree d later
    obtain ⟨_,checked⟩ := Option.isSome_iff_exists.mp (headers m member).2
    unfold sortChecked sortRes at checked
    obtain ⟨_,start,_⟩ := Res.bind_eq_ok (Res.toOption_eq_some checked)
    have formed := BodySearch.introduce known arith start
    have introduced := BodySearch.checked known
      (fun op mem Γ a b => (arith op mem Γ a b).envMono more.lookup (fun _ x => x))
      (bodies m member)
    refine ⟨same.1,congrArg List.length same.2,?_,?_⟩
    · rw [Source.Permission.read_bound domain]
      exact direct formed
    · rw [Source.Permission.read_bound value]
      exact direct introduced

def installed (s : DefinitionSafety) (x : Expr) :=
  (mutualInfos 0 s [row x]).foldl Env.extend Env.empty

theorem excluded {s : DefinitionSafety} {x : Expr} (hit : missing ∈ names x) :
    ¬ TypedDeclStep ext pg p (Env.empty,fun _ => False) (installed s x,laws) := by
  intro step
  have empty : NameSources (NameAvailable Env.empty .safe) Env.empty (fun _ => False) .safe :=
    ⟨nofun,nofun,nofun⟩
  have placed : (installed s x).lookup owner = some (.defnInfo owner 0 sortOne x s) :=
    Env.lookup_foldl_extend_of_mem (by simp) List.mem_cons_self
  obtain ⟨ci,read,_⟩ := visible empty step rfl placed hit
  have no : (installed s x).lookup missing = none := by
    have diff : missing ≠ owner := by
      intro eq
      have := nameEqB_iff.mpr eq
      contradiction
    simp [installed,mutualInfos,row,Env.extend,ConstInfo.name,diff,Env.empty]
  rw [no] at read
  cases read

theorem absent_impossible (ext : Bool) (pg : ProjGuardPolicy) (s : DefinitionSafety) :
    ¬ TypedDeclStep ext pg policy (Env.empty,fun _ => False)
        (installed s absent,fun _ => False) :=
  excluded List.mem_cons_self

theorem discarded_impossible (ext : Bool) (pg : ProjGuardPolicy) (s : DefinitionSafety) :
    ¬ TypedDeclStep ext pg policy (Env.empty,fun _ => False)
        (installed s dead,fun _ => False) :=
  excluded List.mem_cons_self

theorem peer_alias (ext : Bool) (pg : ProjGuardPolicy)
    (s : DefinitionSafety) (marked : s ≠ .safe) :
    let ds : List (Name × Expr × Expr) := MarkedCounterexample.pair.map fun d =>
      (d.name,d.type,d.value)
    TypedDeclStep ext pg policy (Env.empty,fun _ => False)
      ((mutualRecords 0 s ds).foldl Env.extend Env.empty,fun _ => False) := by
  intro ds
  apply checkDecl_sound (d := .mutualDecl 0 s ds) (eqL := []) (arithL := []) (fuel := 24)
    (fun _ m => nomatch m) (fun _ _ _ m => nomatch m) _ rfl
  cases s <;> cases pg <;> cases ext <;> first | contradiction | decide +kernel

end Mettapedia.Languages.Lean.Spec.Revision.Marked.Legacy
