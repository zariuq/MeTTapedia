module

public import Mettapedia.GSLT.Compilation.Correctness.InferenceVisits
public import Mettapedia.GSLT.Compilation.Correctness.GuardedReplay

/-!
# Repeated calls to one authored inference

The same declaration can be entered several times in one proof with
different well-formed readings. Collect the alternatives as adjacent
clauses of a single program. A physical clause is never an actor name.
Each checked citation goes back to its original declaration and its
exact typed body, including all arguments and scoped hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.InferenceVisits

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open ModuleGrammar.Proofs (Assembly)
open ParametricDecode (Declarations Rule)
open FamilyFormation (Site)

variable (s : Assembly)

def expanded : Declarations (ParametricDecode.heads s.typed.context.families) :=
  {base s with rules := (table s).map (·.2.scheme)}

abbrev Slot := FamilyFormation.Position (expanded s)

def source (k : Slot s) : Choice s :=
  (table s).get ⟨k.val,by simpa [expanded] using k.isLt⟩

theorem declared (k : Slot s) :
    (expanded s).rules.get k = (source s k).2.scheme := by
  rw [List.get_eq_getElem]
  simp [expanded,source]

theorem present (e : Choice s) : ∃ k, source s k = e := by
  obtain ⟨i,r⟩ := e
  have found : Sigma.mk i r ∈ table s :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨r,listed_row s i r,rfl⟩⟩
  obtain ⟨j,h⟩ := List.mem_iff_get.mp found
  exact ⟨⟨j.val,by simp [expanded]⟩,h⟩

/-- Only the constructors and judgments are in scope while a rule is
formed. Changing its neighbours leaves the actual checks untouched. -/
def reindexSite {H : Sorts} {d : Declarations H} (x : Site d)
    (rs : List (Scheme H Rule)) (j : Fin rs.length) (same : rs.get j = d.rules.get x.position) :
    {y : Site {d with rules := rs} // y.position = j ∧
      HEq y.arguments x.arguments ∧ HEq y.body x.body ∧
      SortEvidence.replayRule {d with rules := rs} (rs.get y.position) y.arguments =
        SortEvidence.replayRule d (d.rules.get x.position) x.arguments} := by
  let change (r : Scheme H Rule) (eq : rs.get j = r)
      (ts : List (Ty H (Parameter r.names)))
      (b : ParametricSource.RuleBody (ParametricSource.atSorts d r.body ts))
      (checked : FamilyFormation.validate {d with rules := [r]} ⟨0,by simp⟩ ts = .ok b) :
      {y : Site {d with rules := rs} // y.position = j ∧
        HEq y.arguments ts ∧ HEq y.body b ∧
        SortEvidence.replayRule {d with rules := rs} (rs.get y.position) y.arguments =
          SortEvidence.replayRule d r ts} := by
    subst r
    exact ⟨⟨j,ts,b,checked⟩,rfl,HEq.rfl,HEq.rfl,rfl⟩
  exact change _ same x.arguments x.body x.checked

abbrev Occurrence := Σ i, Visit s i

def localize (t : Site (expanded s)) : Visit s (source s t.position).1 :=
  let e := source s t.position
  let r := reindexSite t (install s e.1 e.2).rules (position s e.1 e.2)
    ((same_slot s e.1 e.2).trans (declared s t.position).symm)
  Visit.mk e.2 r.val r.property.1

def occurrence (t : Site (expanded s)) : Occurrence s :=
  ⟨(source s t.position).1,localize s t⟩

theorem retained (t : Site (expanded s)) :
    HEq (localize s t).site.arguments t.arguments ∧ HEq (localize s t).site.body t.body ∧
    (localize s t).replay =
      SortEvidence.replayRule (expanded s) ((expanded s).rules.get t.position) t.arguments :=
  (reindexSite t _ (position s _ (source s t.position).2)
    ((same_slot s _ _).trans (declared s t.position).symm)).property.2

theorem linked (t : Site (expanded s)) {docs : ModuleGrammar.Files ModuleGrammar.Proofs.Authored}
    (selected : ModuleGrammar.Proofs.Selected docs s) :
    let v := localize s t
    let i := (source s t.position).1
    v.site.position.val = i.val ∧
      ((expanded s).rules.get t.position).body.label = ((base s).rules.get i).body.label ∧
      ((expanded s).rules.get t.position).body.label = v.origin.inference.name := by
  obtain ⟨index,name,original⟩ := (localize s t).ordinal selected
  have eq : (expanded s).rules.get t.position = (localize s t).rule :=
    (declared s _).trans (localize s t).actual.symm
  exact ⟨index,(congrArg (·.body.label) eq).trans name,
    (congrArg (·.body.label) eq).trans original⟩

private theorem unique {x y : Occurrence s}
    (same : (⟨x.1,x.2.row⟩ : Choice s) = ⟨y.1,y.2.row⟩)
    (args : HEq x.2.site.arguments y.2.site.arguments) : x = y := by
  obtain ⟨i,r,⟨j,ts,b,h⟩,atJ⟩ := x
  obtain ⟨k,r',⟨l,us,c,g⟩,atL⟩ := y
  change (⟨i,r⟩ : Choice s) = ⟨k,r'⟩ at same
  cases same
  change j = position s i r at atJ
  change l = position s i r at atL
  subst j l
  obtain rfl : ts = us := eq_of_heq args
  obtain rfl := Except.ok.inj (h.symm.trans g)
  rfl

/-- No commitment at another call, even a call at the same ordinal,
is necessary to take a particular typed alternative. -/
theorem onto : Function.Surjective (occurrence s) := by
  rintro ⟨i,v⟩
  obtain ⟨k,orig⟩ := present s ⟨i,v.row⟩
  have same : (expanded s).rules.get k = v.rule :=
    (declared s _).trans ((congrArg (fun e => e.2.scheme) orig).trans v.actual.symm)
  obtain ⟨t,slot,args,_,_⟩ := reindexSite v.site (expanded s).rules k same
  refine ⟨t,unique s ?_ ((retained s t).1.trans args)⟩
  change source s t.position = _
  rw [slot]
  exact orig

open SortEnumeration (sites choices sorts)

private theorem local_level {i : Position s} (v : Visit s i) (n : Nat) :
    v ∈ atLevel s i n ↔
      v.site ∈ sites s.typed.context.families (install s i v.row) v.site.position n := by
  constructor
  · intro h
    obtain ⟨r,_,found⟩ := List.mem_flatMap.mp h
    obtain ⟨t,here,accepted⟩ := List.mem_filterMap.mp found
    unfold accept at accepted
    split at accepted
    · rename_i eq
      obtain rfl := Option.some.inj accepted
      change t ∈ sites s.typed.context.families (install s i r) t.position n
      rwa [eq]
    · contradiction
  · intro here
    rw [v.index] at here
    refine List.mem_flatMap.mpr ⟨_,listed_row s i v.row,
      List.mem_filterMap.mpr ⟨v.site,here,?_⟩⟩
    rw [accept,dite_eq_left v.index]

private theorem at_level {fs : List ParametricDecode.Family}
    (d : Declarations (ParametricDecode.heads fs)) (x : Site d) (n : Nat) :
    x ∈ sites fs d x.position n ↔
      ∃ p, SortInference.constraints d (d.rules.get x.position).body = .ok p ∧
        x.arguments ∈ choices p (sorts fs (d.rules.get x.position).names n) := by
  obtain ⟨j,ts,b,checked⟩ := x
  obtain ⟨p,hp,_⟩ := ((FamilyFormation.validate_iff ..).mp checked).sorts
  simp only [sites,hp,Except.ok.injEq,exists_eq_left']
  constructor
  · intro h
    obtain ⟨xs,seen,read⟩ := List.mem_filterMap.mp h
    unfold SortEnumeration.accept at read
    split at read
    · cases Option.some.inj read
      exact seen
    · contradiction
  · intro seen
    refine List.mem_filterMap.mpr ⟨ts,seen,?_⟩
    unfold SortEnumeration.accept
    split <;> rename_i eq
    · obtain rfl := Except.ok.inj (checked.symm.trans eq)
      rfl
    · rw [checked] at eq
      contradiction

/-- The expanded table gives exactly the local formations even at a
fixed finite observation level. -/
theorem level (t : Site (expanded s)) (n : Nat) :
    localize s t ∈ atLevel s (source s t.position).1 n ↔
      t ∈ sites s.typed.context.families (expanded s) t.position n := by
  rw [local_level,at_level,at_level]
  let P (r : Declaration s) (ts : List (Ty _ (Parameter r.names))) :=
    ∃ p, SortInference.constraints (base s) r.body = .ok p ∧
      ts ∈ choices p (sorts s.typed.context.families r.names n)
  change P (localize s t).rule (localize s t).site.arguments ↔
    P ((expanded s).rules.get t.position) t.arguments
  have same : (localize s t).rule = (expanded s).rules.get t.position :=
    (localize s t).actual.trans (declared s _).symm
  have congruent : ∀ {r r' : Declaration s} {ts us}, r = r' → HEq ts us → (P r ts ↔ P r' us) := by
    rintro r _ ts us rfl eq
    rw [eq_of_heq eq]
  exact congruent same (retained s t).1

theorem atLevel_iff {i : Position s} (v : Visit s i) (n : Nat) :
    v ∈ atLevel s i n ↔
      ∃ t : Site (expanded s), t ∈ sites s.typed.context.families (expanded s) t.position n ∧
        occurrence s t = ⟨i,v⟩ := by
  have membership : ∀ (t : Site (expanded s)) (e : Occurrence s), occurrence s t = e →
      (t ∈ sites s.typed.context.families (expanded s) t.position n ↔
        e.2 ∈ atLevel s e.1 n) := by
    rintro t _ rfl
    exact (level s t n).symm
  constructor
  · intro h
    obtain ⟨t,same⟩ := onto s ⟨i,v⟩
    exact ⟨t,(membership t _ same).mpr h,same⟩
  · rintro ⟨t,h,same⟩
    exact (membership t _ same).mp h

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Hosting.Premises
open FamilyFormation (Request program)
open FamilyFormation.Replay (Instruction Event Ticket record check)
open CallReturn (Step Walk Evaluation)
open ReturnReplay (step replay)

section Recording

variable {H : Sorts} {V : Type} (d : Declarations H) (B : Frame (ParametricSource.objects d V))
  [DecidableEq V] [DecidableEq B.Names] (C : GuardedPremises.Interpretation B)

local instance requestEq : DecidableEq (Request d B) := PremiseValues.sourceRequestEq d B

open FamilyFormation.Replay (reader follow receive_iff record_walk)

/-- The reader has an empty result book. Every accepted instruction
therefore denotes one event, and the original ticket can be recovered. -/
private theorem recovered {before after op}
    (ok : step (reader d B C (fun _ _ => True)) #[] before op = some after) :
    ∃ e, Step (program d B C) before e after ∧ record d B e = some op := by
  obtain ⟨focus,stack⟩ := before
  cases focus with
  | call q =>
    cases op with
    | enter ticket =>
      simp only [step,reader,bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
      obtain ⟨_,⟨id,got,b,body,rfl⟩,out⟩ := ok
      cases Option.some.inj out
      exact ⟨_,.enter ((FamilyFormation.Replay.body_iff ..).mp body),
        by rw [record,(receive_iff ..).mp got]⟩
    | _ => simp [step] at ok
  | run code =>
    cases code with
    | refuse | fresh => cases op <;> simp [step] at ok
    | check g b =>
      cases op <;> simp [step,reader] at ok
      cases h : g.decide <;> simp [h] at ok
      subst after
      exact ⟨_,.check ((GuardedPremises.Test.decide_iff _).mp h),rfl⟩
    | invoke q next =>
      cases op <;> simp [step,reader] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨_,.push,rfl⟩
    | yield v =>
      cases op <;> simp [step] at ok
      subst after
      exact ⟨_,.yield,rfl⟩
  | returned v =>
    cases stack with
    | nil => cases op <;> simp [step] at ok
    | cons resume stack =>
      cases op <;> simp [step] at ok
      subst after
      exact ⟨_,.pop,rfl⟩

private theorem recorded {before after cost ops}
    (ok : follow d B C (fun _ _ => True) ops before = some (after,cost)) :
    ∃ log, Walk (program d B C) before log after ∧ log.mapM (record d B) = some ops := by
  unfold follow at ok
  induction ops generalizing before cost with
  | nil =>
    simp [replay] at ok
    exact ⟨[],ok.1 ▸ .refl _,rfl⟩
  | cons op ops ih =>
    rw [replay] at ok
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨last,_⟩,done,out⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj out)
    obtain ⟨e,edge,first⟩ := recovered d B C one
    obtain ⟨log,walk,others⟩ := ih done
    exact ⟨_,.step edge walk,by simp [List.mapM_cons,first,others]⟩

/-- Exact, ordered replay at the supplied certificate. -/
theorem recorded_iff (q : Request d B) (ops : List (Instruction d B)) :
    check d B C q ops ↔ ∃ log, Evaluation (program d B C) (.call q) () log ∧
      log.mapM (record d B) = some ops := by
  constructor
  · intro ok
    unfold check FamilyFormation.Replay.verify at ok
    split at ok
    · rename_i _ result
      obtain ⟨log,walk,seen⟩ := recorded d B C result
      exact ⟨log,(CallReturn.walk_iff _).mp walk,seen⟩
    · contradiction
  · rintro ⟨log,execution,written⟩
    obtain ⟨ops',seen,ready⟩ := record_walk d B C (fun _ _ => True)
      ((CallReturn.walk_iff _).mpr execution)
    obtain rfl := Option.some.inj (seen.symm.trans written)
    simp [check,FamilyFormation.Replay.verify,ready]

end Recording

/-- Assumption indices are local to the current sequent. Rule entries
carry the full visit including the original actor, not a clause number. -/
inductive Actor where
  | hypothesis (index : Nat)
  | declaration (use : Occurrence s)

variable {V : Type} (B : Frame (ParametricSource.objects (expanded s) V))

def actor : Instruction (expanded s) B → Option (Actor s)
  | .enter (.hypothesis i) => some (.hypothesis i)
  | .enter (.rule site ..) => some (.declaration (occurrence s site))
  | _ => none

def entered : Event (expanded s) B → Option (Actor s)
  | .enter (.hypothesis i) => some (.hypothesis i)
  | .enter (.rule site ..) => some (.declaration (occurrence s site))
  | _ => none

theorem ordered {log : List (Event (expanded s) B)} {ops}
    (exactRecord : log.mapM (record (expanded s) B) = some ops) :
    log.filterMap (entered s B) = ops.filterMap (actor s B) := by
  have relation := List.mapM_eq_some_iff_forall₂.mp exactRecord
  clear exactRecord
  induction relation with
  | nil => rfl
  | @cons e op _ _ step _ ih =>
    have same : entered s B e = actor s B op := by
      cases e with
      | enter id => cases id <;> cases step <;> rfl
      | fresh => cases step
      | _ => cases step; rfl
    simp only [List.filterMap_cons,same,ih]

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)

def stage (n : Nat) :=
  FamilyFormation.selected (expanded s) B C fun t _ =>
    localize s t ∈ atLevel s (source s t.position).1 n

theorem stage_iff {q log} :
    Evaluation (program (expanded s) B C) (.call q) () log ↔
      ∃ k, ∀ n ≥ k, Evaluation (stage s B C n) (.call q) () log := by
  have same (n : Nat) : stage s B C n =
      FamilyFormation.atStage s.typed.context.families (expanded s) B C n := by
    unfold stage FamilyFormation.atStage
    apply congrArg (FamilyFormation.selected (expanded s) B C)
    funext t _
    exact propext (level s t n)
  simp only [same]
  exact FamilyFormation.trace_iff ..

/-- One successful replay gives a single ordered run at every large
enough level, with the original actors, scoped returns and exact chosen
bodies. The level is common to all calls, including repeated uses. -/
theorem replay_iff [DecidableEq B.Names] (q : Request (expanded s) B)
    (ops : List (Instruction (expanded s) B)) :
    check (expanded s) B C q ops ↔
      ∃ log, log.mapM (record (expanded s) B) = some ops ∧
        log.filterMap (entered s B) = ops.filterMap (actor s B) ∧
        ∃ k, ∀ n ≥ k, Evaluation (stage s B C n) (.call q) () log := by
  rw [recorded_iff]
  constructor
  · rintro ⟨log,run,written⟩
    exact ⟨log,written,ordered s B written,(stage_iff s B C).mp run⟩
  · rintro ⟨log,written,_,run⟩
    exact ⟨log,(stage_iff s B C).mpr run,written⟩

#print axioms linked
#print axioms retained
#print axioms atLevel_iff
#print axioms replay_iff

end Mettapedia.GSLT.Compilation.Correctness.InferenceVisits
