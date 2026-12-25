module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictChecks

/-!
# The identity passes the strict test

On a formed theory the identity sends every rule to itself, and a premise
form supplies itself. So the identity passes the finite test for strict
interpretations at every rank that is large enough (`identity_strict`).

The test also asks that different values stay different. It compares the
declarations of the constants, so it finds this only if the constants of all
laws are declared and have their standard types (`valuesSent_identity`).
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstantExpansion (constantNames)
open ConstructorNames (collOf? collOf?_eq_some collNilName collConsName)

variable {T : Theory}

/-- The constant that adds a member asks for three arguments, and the last one
is a collection. -/
private theorem asked_third (typed : typedLaws T) {c : DeclName} (inside : c ∈ declaredNames T.entry)
    (cons : (collOf? collConsName c).isSome) : third (asked (needs T.entry) c) := by
  obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp cons
  have eq := collOf?_eq_some found
  have cells := List.all_eq_true.mp (Bool.and_eq_true_iff.mp typed).1 k (by cases k <;> simp)
  have type := (Bool.and_eq_true_iff.mp cells).2
  have three : needs T.entry c = 3 := by
    unfold needs
    cases declared : (rules T.entry).constantType c with
    | none =>
      change (DependentFormation.extend Tower.rules T.entry.registration.profiles).constantType c = none
        at declared
      unfold DependentFormation.extend at declared
      obtain ⟨p,mem,rfl⟩ := List.mem_map.mp inside
      cases h : T.entry.registration.profiles.lookup p.1 with
      | none => exact False.elim (by simpa using List.lookup_eq_none_iff.mp h p mem)
      | some q => simp [h] at declared
    | some A =>
      rw [hasType,← eq,declared,Option.all_some] at type
      rw [of_decide_eq_true type]
      rfl
  simp only [asked,three,cons]
  rfl

/-- Suppose that the constants of all laws are declared and have their
standard types. Then the identity keeps different values apart. -/
theorem valuesSent_identity (values : hasValues T) (typed : typedLaws T)
    (known : ∀ o ∈ laws T, ∀ c ∈ o.carrier :: (constantNames o.element ++ o.unit.toList),
      c ∈ knownNames T.entry) :
    valuesSent (fun c => .const c) T T := by
  have own (c : DeclName) : unshared (fun c => .const c) T.entry c :=
    List.all_eq_true.mpr fun d _ => decide_eq_true fun h => Tm.const.inj h
  have all : (knownNames T.entry).all (unshared (fun c => .const c) T.entry) :=
    List.all_eq_true.mpr fun c _ => own c
  have law (o : CollectionLaw) : o.sent (fun c => .const c) o := by
    simp only [CollectionLaw.sent,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨⟨trivial,ConstantExpansion.expand_identity _⟩,trivial⟩,?_⟩,?_⟩
    · cases o.flatten <;> rfl
    · cases o.unit <;> simp
  have sent : lawsSent (fun c => .const c) T T := by
    refine List.all_eq_true.mpr fun r source => ?_
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (hasValues.parts values).1 r source) with none | some
    · exact Bool.or_eq_true_iff.mpr (.inl none)
    · obtain ⟨o,read⟩ := Option.isSome_iff_exists.mp some
      refine Bool.or_eq_true_iff.mpr (.inr ((Option.any_eq_true _ _).mpr ⟨o,read,?_⟩))
      exact List.any_eq_true.mpr ⟨r,source,(Option.any_eq_true _ _).mpr ⟨o,read,law o⟩⟩
  have full : keepsArguments (fun c => .const c) T T := by
    refine List.all_eq_true.mpr fun c inside => ?_
    simp only [filled,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by simp [asked],?_⟩
    cases cons : collOf? collConsName c with
    | none => rfl
    | some k => exact asked_third typed inside (by rw [cons]; rfl)
  have same (c : DeclName) :
      (lawAt (laws T) c).map (.mapConst (sentTo fun c => .const c)) = lawAt (laws T) c := by
    cases lawAt (laws T) c with
    | none => rfl
    | some o =>
      change some (⟨o.kind,o.element.mapConst fun c => c,o.carrier,o.flatten,o.unit.map fun c => c⟩ :
        CollectionLaw) = some o
      rw [Tm.mapConst_id,Option.map_id']
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨?_,typed⟩,?_⟩,?_⟩,all⟩
  · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨values,typed⟩,sent⟩,full⟩
  · refine List.all_eq_true.mpr fun o mem => Bool.and_eq_true_iff.mpr
      ⟨List.all_eq_true.mpr fun c inside => ?_,Bool.or_eq_true_iff.mpr (.inr all)⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (known o mem c inside),rfl⟩,own c⟩
  · refine List.all_eq_true.mpr fun c _ => Bool.and_eq_true_iff.mpr
      ⟨?_,List.all_eq_true.mpr fun d _ => rfl⟩
    simp only [keepsFields,constant?,same,decide_true,Bool.and_self]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

variable {ds : Signature} {m : Nat}

theorem OpenAction.identity_goal (g : Motion.Goal ds m) : (identity ds).goal g = g := by
  cases g <;> simp only [goal,identity_call] <;> simp [endpoint,identity]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.PremiseForm

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {ds : Signature} {m : Nat}

/-- A form supplies every form whose parts it has. -/
theorem supplies_parts {p q : PremiseForm ds m} (all : ∀ r ∈ q.parts, r ∈ p.parts) :
    p.supplies q := by
  induction q with
  | empty => rw [supplies]
  | both q r left right =>
    rw [supplies,Bool.and_eq_true]
    exact ⟨left fun s h => all s (List.mem_append_left _ h),
      right fun s h => all s (List.mem_append_right _ h)⟩
  | goal g =>
    rw [supplies,List.any_eq_true]
    exact ⟨_,all _ List.mem_cons_self,decide_eq_true rfl⟩
  | fresh a q ih =>
    rw [supplies,List.any_eq_true]
    exact ⟨_,all _ List.mem_cons_self,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ih fun _ h => h⟩⟩
  | assuming h q ih =>
    rw [supplies,List.any_eq_true]
    exact ⟨_,all _ List.mem_cons_self,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ih fun _ h => h⟩⟩
  | each k a xs q ih =>
    rw [supplies,List.any_eq_true]
    exact ⟨_,all _ List.mem_cons_self,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl,rfl,rfl⟩,ih fun _ h => h⟩⟩
  | entry a ys q ih =>
    rw [supplies,List.any_eq_true]
    exact ⟨_,all _ List.mem_cons_self,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl,rfl⟩,ih fun _ h => h⟩⟩

theorem every_of {P : {k : Nat} → Goal ds k → Bool} (all : ∀ {k} (g : Goal ds k), P g)
    (p : PremiseForm ds m) : p.every P := by
  induction p with
  | empty => rfl
  | both _ _ left right => exact Bool.and_eq_true_iff.mpr ⟨left,right⟩
  | goal g => exact all g
  | fresh _ _ ih | assuming _ _ ih | each _ _ _ _ ih | entry _ _ _ ih => exact ih

theorem goal_ids (g : Goal ds m) : g.atSub ids = g := by
  cases g <;> simp [Goal.atSub,Endpoint.atSub,Call.atSub]

theorem atSub_ids (p : PremiseForm ds m) : p.atSub ids = p := by
  induction p with
  | empty => rfl
  | both p q left right => rw [atSub,left,right]
  | goal g => rw [atSub,goal_ids]
  | fresh a p ih => rw [atSub,liftSub_ids,subst_ids,ih]
  | assuming h p ih => rw [atSub,ih]; simp [Call.atSub]
  | each k a xs p ih => rw [atSub,liftSub_ids,subst_ids,subst_ids,ih]
  | entry a ys p ih => rw [atSub,liftSub_ids,subst_ids,subst_ids,ih]

theorem map_identity (p : PremiseForm ds m) : p.map (OpenAction.identity ds) = p := by
  have fixed {n : Nat} (t : Term n) :
      ConstantExpansion.expand (OpenAction.identity ds).symbols t = t :=
    ConstantExpansion.expand_identity t
  induction p with
  | empty => rfl
  | both p q left right => rw [map,left,right]
  | goal g => rw [map,OpenAction.identity_goal]
  | fresh a p ih => rw [map,fixed,ih]
  | assuming h p ih => rw [map,OpenAction.identity_call,ih]
  | each k a xs p ih => rw [map,fixed,fixed,ih]
  | entry a ys p ih => rw [map,fixed,fixed,ih]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.PremiseForm

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments IndCompiler.Contextual
open ConstantExpansion (constantNames)
open Motion (PremiseForm rootForm rootForm_isSome)
open Motion.Display (hasValues typedLaws laws knownNames valuesSent_identity)

variable {A : Program} {a : ActionOf A A} {h : Hop}

/-- The identity keeps different values apart in a language whose laws speak of
declared constants with their standard types. -/
theorem identity_keepsValues (same : a.val = OpenAction.identity A.root.judgments)
    (typed : typedLaws A.root)
    (known : ∀ o ∈ laws A.root, ∀ c ∈ o.carrier :: (constantNames o.element ++ o.unit.toList),
      c ∈ knownNames A.root.entry) : keepsValues a := by
  unfold keepsValues
  cases values : hasValues A.root with
  | false => rfl
  | true =>
    rw [same]
    exact valuesSent_identity values typed known

/-- The identity on a formed theory passes the strict test at all large ranks,
if it passes the part about values. -/
theorem identity_strict (same : a.val = OpenAction.identity A.root.judgments)
    (formed : A.root.Formed) (written : rewritePairs A h = .ok []) (values : keepsValues a) :
    ∃ k, ∀ n ≥ k, strictRoots a h n := by
  have fixed (c : DeclName) : a.val.symbols c = .const c := by rw [same]; rfl
  have renamed : renames a := List.all_eq_true.mpr fun p _ => by rw [fixed]
  refine strictRoots_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨values,?_⟩,[],written,fun i => ?_⟩
  · refine List.all_eq_true.mpr fun c _ => ?_
    rw [Distinct.sameWords,fixed]
    simp [Motion.words]
  · obtain ⟨p,source⟩ := Option.isSome_iff_exists.mp (rootForm_isSome A.root i)
    have typed : Valid A.root.entry (slots (A.root.atIndex i).telescope
        (ConstantExpansion.expandCtx a.val.symbols (A.root.atIndex i).telescope) ids) := by
      rw [same]
      change Valid _ (slots _ (ConstantExpansion.expandCtx (fun c => .const c) _) _)
      rw [OpenAction.identity_ctx]
      exact (List.forall_mem_append.mp (List.forall_mem_append.mp (formed.sites i)).1).1
    obtain ⟨k,found⟩ := (resolves_iff _ _).mp typed
    refine ⟨⟨i,ids⟩,k,Bool.and_eq_true_iff.mpr ⟨?_,
      Option.isSome_iff_exists.mpr (found k le_rfl)⟩⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
    · unfold allowed
      cases rewriteName (A.root.original i) <;> rfl
    · refine decide_eq_true ?_
      rw [same,OpenAction.identity_goal]
      exact (PremiseForm.goal_ids _).symm
    · refine (Option.any_eq_true _ _).mpr ⟨p,source,(Option.any_eq_true _ _).mpr ⟨p,source,?_⟩⟩
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
      · exact PremiseForm.every_of (fun g => Bool.or_eq_true_iff.mpr (.inr renamed)) p
      · exact Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mpr fun _ _ => rfl))
      · rw [same,PremiseForm.map_identity]
        change p.supplies (p.atSub ids)
        rw [PremiseForm.atSub_ids]
        exact PremiseForm.supplies_parts fun _ h => h

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
