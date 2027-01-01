module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementGuardsAt

/-!
# Freshness of a rule image under substitution

A schematic name can denote a compound term. A freshness hypothesis on
its left operand establishes that the operand denotes an atom, even if the
requested subject is closed. On the right, a hypothesis covers its entire
subject. Outside these subterms, every occurrence must avoid the atom
independently. A collection rest can contribute the support of a splice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SchematicFreshness

open Mettapedia.OSLF.MeTTaIL Syntax Match Substitution ReferenceStep
open ReplacementInterpretations (implicitFrame)

abbrev Hypotheses := List FreshnessCondition

/-- Only the listed parameters may be substituted. Values may share names. -/
def Within (parameters : List String) (bs : Bindings) : Prop :=
  ∀ x, x ∉ parameters → bs.lookup x = none

def Satisfies (bs : Bindings) (hs : Hypotheses) : Prop :=
  ∀ h ∈ hs, bs ∈ Guard.fresh none bs h

variable (parameters : List String) (hs : Hypotheses) (x : String) (pinned : Bool)

mutual
/-- A pinned name denotes its own spelling, even if a parameter of the
same spelling occurs in the subject. Hypotheses here all use the same
interpretation of the tested operand. -/
def covers (t : Pattern) : Bool :=
  decide (FreshnessCondition.mk x t ∈ hs) ||
  match t with
  | .bvar _ => true
  | .fvar y => decide (pinned = true ∧ y ∉ parameters ∧ x ≠ y)
  | .apply _ ts => fields ts
  | .lambda _ b | .multiLambda _ _ b => covers b
  | .subst b v => covers b && covers v
  | .collection _ ts rest =>
    fields ts && rest.all fun r => decide (r ∈ parameters → FreshnessCondition.mk x (.fvar r) ∈ hs)

def fields : List Pattern → Bool
  | [] => true
  | t :: ts => covers t && fields ts
end

def licensed (c : FreshnessCondition) : Bool :=
  (decide (c.varName ∉ parameters) || hs.any (·.varName == c.varName)) &&
  covers parameters hs c.varName (decide (c.varName ∉ parameters)) c.term

theorem fields_iff (ts : List Pattern) :
    fields parameters hs x pinned ts ↔ ∀ t ∈ ts, covers parameters hs x pinned t := by
  induction ts with
  | nil => simp [fields]
  | cons t ts ih => simp [fields,ih]

variable {parameters hs x pinned} {bs : Bindings} {a : String}

theorem guard_iff (bs : Bindings) (c : FreshnessCondition) :
    bs ∈ Guard.fresh none bs c ↔
      ∃ a, Engine.resolveFreshVarName bs c.varName = some a ∧
        a ∉ freeVars (applyBindings bs c.term) := by
  simp only [Guard.fresh,Guard.subject,Guard.nameAt]
  cases Engine.resolveFreshVarName bs c.varName <;>
    simp [Guard.independent,checkFreshness,isFresh]

/-- Support seen by the nominal guard excludes an unfilled rest slot. -/
theorem lift_freeVars (p : Pattern) (cutoff shift : Nat) :
    freeVars (liftBVars cutoff shift p) = freeVars p := by
  induction p using Pattern.inductionOn generalizing cutoff with
  | hbvar => simp only [liftBVars]; split <;> simp only [freeVars]
  | hfvar => rfl
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simp only [liftBVars,freeVars,ih]
  | hsubst _ _ h g => simp only [liftBVars,freeVars,h,g]
  | happly _ ts ih | hcollection _ ts _ ih =>
    simp only [liftBVars,liftBVarsList_eq_map,freeVars,List.flatMap_map]
    exact List.flatMap_congr fun t ht => ih t ht cutoff

/-- Eliminating a binder may discard its argument. Only containment is needed. -/
theorem instantiate_support (b v : Pattern) (d : Nat) :
    freeVars (instantiateBVarAt d v b) ⊆ freeVars b ++ freeVars v := by
  induction b using Pattern.inductionOn generalizing d with
  | hbvar =>
    simp only [instantiateBVarAt]
    split_ifs <;> simp [freeVars,lift_freeVars]
  | hfvar => simp [instantiateBVarAt,freeVars]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [instantiateBVarAt,freeVars]
    exact ih _
  | hsubst _ _ h g =>
    intro y hy
    simp only [instantiateBVarAt,freeVars,List.mem_append] at hy ⊢
    rcases hy with hy | hy
    · exact (List.mem_append.mp (h (d+1) hy)).imp_left Or.inl
    · exact (List.mem_append.mp (g d hy)).imp_left Or.inr
  | happly _ ts ih | hcollection _ ts _ ih =>
    intro y hy
    simp only [instantiateBVarAt,freeVars,List.flatMap_map,List.mem_flatMap] at hy
    rw [freeVars]
    obtain ⟨t,ht,member⟩ := hy
    exact List.mem_append.mpr ((List.mem_append.mp (ih t ht d member)).imp_left
      fun atTerm => List.mem_flatMap.mpr ⟨t,ht,atTerm⟩)

private theorem Within.missing (bound : Within parameters bs) {y : String} (fixed : y ∉ parameters) :
    bs.find? (·.1 == y) = none := by
  simpa [Bindings.lookup] using bound y fixed

private theorem outside (supplied : Satisfies bs hs)
    (name : Engine.resolveFreshVarName bs x = some a)
    (p : Pattern) (given : FreshnessCondition.mk x p ∈ hs) :
    a ∉ freeVars (applyBindings bs p) := by
  obtain ⟨b,hb,out⟩ := (guard_iff bs _).mp (supplied _ given)
  have : a = b := Option.some.inj (name.symm.trans hb)
  exact this.symm ▸ out

private theorem outside_fields {ts : List Pattern}
    (ih : ∀ p ∈ ts, covers parameters hs x pinned p → a ∉ freeVars (applyBindings bs p))
    (ok : fields parameters hs x pinned ts) :
    a ∉ (ts.map (applyBindings bs)).flatMap freeVars := by
  intro member
  obtain ⟨_,hit,found⟩ := List.mem_flatMap.mp member
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
  exact ih p hp ((fields_iff _ _ _ _ _).mp ok p hp) found

/-- Every checked subtree either uses an actual hypothesis or is
independent for structural reasons. A spliced remainder is observed
through its own binding, exactly as in the application of the rule. -/
private theorem outside_instance (bound : Within parameters bs)
    (supplied : ∀ t, FreshnessCondition.mk x t ∈ hs → a ∉ freeVars (applyBindings bs t))
    (pinnedName : pinned = true → x = a) (p : Pattern)
    (ok : covers parameters hs x pinned p) : a ∉ freeVars (applyBindings bs p) := by
  induction p using Pattern.inductionOn <;>
    rw [covers,Bool.or_eq_true,decide_eq_true_eq] at ok <;> rcases ok with given | checked
  all_goals try exact supplied _ given
  case hbvar => simp [applyBindings,freeVars]
  case hfvar y =>
    obtain ⟨hx,hy,different⟩ := of_decide_eq_true checked
    have same : x = a := pinnedName hx
    subst a
    simp [applyBindings,bound.missing hy,freeVars,different]
  case happly _ ts ih =>
    rw [applyBindings,freeVars]
    exact outside_fields ih checked
  case hlambda _ _ ih =>
    rw [applyBindings,freeVars]
    exact ih checked
  case hmultiLambda _ _ _ ih =>
    rw [applyBindings,freeVars]
    exact ih checked
  case hsubst _ _ left right =>
    obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp checked
    rw [applyBindings,instantiateBVar]
    intro hit
    exact (List.mem_append.mp (instantiate_support _ _ _ hit)).elim (left h) (right g)
  case hcollection k ts rest ih =>
    obtain ⟨front,tail⟩ := Bool.and_eq_true_iff.mp checked
    rw [applyBindings.eq_def,freeVars,List.flatMap_append]
    intro hit
    rcases List.mem_append.mp hit with hit | hit
    · exact outside_fields ih front hit
    cases rest with
    | none => simp at hit
    | some r =>
      by_cases param : r ∈ parameters
      · have given : FreshnessCondition.mk x (.fvar r) ∈ hs := by simpa [param] using tail
        have apart := supplied _ given
        cases read : bs.find? (·.1 == r) with
        | none => simp [read] at hit
        | some pair =>
          obtain ⟨y,t⟩ := pair
          cases t <;> simp only [read,List.flatMap_nil,List.not_mem_nil] at hit
          case collection c xs suffix =>
            cases suffix <;> simp only [List.flatMap_nil,List.not_mem_nil] at hit
            split at hit
            · exact apart (by simpa only [applyBindings,read,freeVars] using hit)
            · simp at hit
      · simp [bound.missing param] at hit

/-- The left operand must denote an atom. A prior test on any subject
suffices, since the same simultaneous substitution acts at every use. -/
theorem sound (bound : Within parameters bs) (supplied : Satisfies bs hs)
    {c : FreshnessCondition} (h : licensed parameters hs c) :
    bs ∈ Guard.fresh none bs c := by
  obtain ⟨anchor,checked⟩ := Bool.and_eq_true_iff.mp h
  have named : ∃ a, Engine.resolveFreshVarName bs c.varName = some a := by
    rcases Bool.or_eq_true_iff.mp anchor with fixed | prior
    · exact ⟨c.varName,by simp [Engine.resolveFreshVarName,bound _ (of_decide_eq_true fixed)]⟩
    · obtain ⟨q,hq,same⟩ := List.any_eq_true.mp prior
      obtain ⟨a,name,_⟩ := (guard_iff bs _).mp (supplied _ hq)
      exact ⟨a,by rwa [← beq_iff_eq.mp same]⟩
  obtain ⟨a,name⟩ := named
  refine (guard_iff bs c).mpr ⟨a,name,outside_instance bound (outside supplied name) ?_ c.term checked⟩
  intro fixed
  simpa [Engine.resolveFreshVarName,bound _ (of_decide_eq_true fixed)] using name

theorem literal_sound (bound : Within parameters bs)
    (supplied : ∀ h ∈ hs, Guard.independent (applyBindings bs h.term) (.fvar h.varName))
    {p : Pattern} (ok : covers parameters hs x true p) :
    Guard.independent (applyBindings bs p) (.fvar x) := by
  simp [Guard.independent,checkFreshness,isFresh] at supplied ⊢
  exact outside_instance bound (fun t h => supplied ⟨x,t⟩ h) (fun _ => rfl) p ok

theorem premise (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (bound : Within parameters bs) (supplied : Satisfies bs hs)
    {c : FreshnessCondition} (h : licensed parameters hs c) :
    bs ∈ Engine.premiseStepWithEnv env lang bs (.freshness c) := by
  change bs ∈ Guard.observe none env lang bs (.freshness c)
  rw [Guard.read_fresh]
  exact sound bound supplied h

private theorem single (param : x ∈ parameters) (value : Pattern) :
    Within parameters [(x,value)] := by
  intro y fixed
  have different : x ≠ y := by rintro rfl; exact fixed param
  simp [Bindings.lookup,different]

private theorem forced_fields {ts : List Pattern} (ordinary : allNoExplicitSubst ts)
    (ih : ∀ t ∈ ts, noExplicitSubst t →
      (∀ bs, Within parameters bs → x ∉ freeVars (applyBindings bs t)) → covers parameters [] x true t)
    (all : ∀ bs, Within parameters bs → x ∉ (ts.map (applyBindings bs)).flatMap freeVars) :
    fields parameters [] x true ts := by
  apply (fields_iff _ _ _ _ _).mpr
  intro t ht
  apply ih t ht (allNoExplicitSubst_mem ordinary ht)
  intro bs bound hit
  exact all bs bound (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem ht,hit⟩)

private theorem forced (p : Pattern) (ordinary : noExplicitSubst p)
    (all : ∀ bs, Within parameters bs → x ∉ freeVars (applyBindings bs p)) :
    covers parameters [] x true p := by
  induction p using Pattern.inductionOn with
  | hbvar => simp [covers]
  | hfvar y =>
    have neq : x ≠ y := by
      simpa [applyBindings,freeVars] using all [] (by simp [Within,Bindings.lookup])
    have rigid : y ∉ parameters := by
      intro param
      have fail := all _ (single param (.fvar x))
      simp [applyBindings,freeVars] at fail
    simp [covers,neq,rigid]
  | happly op ts ih =>
    rw [covers]
    apply Bool.or_eq_true_iff.mpr
    right
    apply forced_fields ordinary ih
    intro bs bound
    simpa only [applyBindings,freeVars] using all bs bound
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [covers]
    apply Bool.or_eq_true_iff.mpr
    right
    apply ih ordinary
    intro bs bound
    simpa only [applyBindings,freeVars] using all bs bound
  | hsubst => cases ordinary
  | hcollection k ts rest ih =>
    rw [covers]
    apply Bool.or_eq_true_iff.mpr
    right
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply forced_fields ordinary ih
      intro bs bound hit
      have miss := all bs bound
      rw [applyBindings.eq_def,freeVars,List.flatMap_append] at miss
      exact miss (List.mem_append_left _ hit)
    · cases rest with
      | none => rfl
      | some r =>
        have fixedRest : r ∉ parameters := by
          intro param
          have fail := all _ (single param (.collection k [.fvar x] none))
          simp [applyBindings,freeVars] at fail
        simp [fixedRest]

theorem literal_universal_iff (parameters : List String) (x : String)
    (p : Pattern) (ordinary : noExplicitSubst p) :
    covers parameters [] x true p ↔
      ∀ bs, Within parameters bs → Guard.independent (applyBindings bs p) (.fvar x) := by
  refine ⟨fun ok _ h => literal_sound h (by simp) ok,fun all => ?_⟩
  apply forced _ ordinary
  simpa [Guard.independent,checkFreshness,isFresh] using all

/-- Without hypotheses or explicit binder elimination the test is exact
for all raw assignments. A single binding can witness failure at a name,
an ordinary field or a collection rest. -/
theorem universal_iff (parameters : List String) (c : FreshnessCondition)
    (ordinary : noExplicitSubst c.term) :
    licensed parameters [] c ↔
      ∀ bs, Within parameters bs → bs ∈ Guard.fresh none bs c := by
  refine ⟨fun ok _ h => sound h (by simp [Satisfies]) ok,fun all => ?_⟩
  have fixed : c.varName ∉ parameters := by
    intro param
    have fail := (guard_iff _ _).mp (all _ (single param (.apply "K" [])))
    simp [Engine.resolveFreshVarName,Bindings.lookup] at fail
  refine Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (.inl (decide_eq_true fixed)),?_⟩
  rw [decide_eq_true fixed]
  apply forced _ ordinary
  intro bs bound
  obtain ⟨a,name,miss⟩ := (guard_iff _ _).mp (all bs bound)
  have same : c.varName = a := by
    simpa [Engine.resolveFreshVarName,bound _ fixed] using name
  exact same.symm ▸ miss

section Scope

open CaptureBindingSpec (spineOccurrences spineOccurrencesList)

mutual
private theorem depth_bound (path : List Nat) (d : Nat) :
    ∀ p, ∀ e ∈ spineOccurrences (fun _ => 0) .right path d p, d ≤ e.depth
  | .bvar _, _, h => by cases h
  | .fvar _, _, h => by simp only [spineOccurrences,List.mem_singleton] at h; subst h; exact le_rfl
  | .apply _ ts, e, h => depths_bound path d 0 ts e h
  | .lambda _ t, e, h | .multiLambda _ _ t, e, h => by
    rw [spineOccurrences] at h
    exact le_trans (Nat.le_add_right _ _) (depth_bound _ _ t e h)
  | .subst t v, e, h => by
    rw [spineOccurrences,List.mem_append] at h
    exact h.elim (fun h => le_trans (Nat.le_succ _) (depth_bound _ _ t e h))
      (depth_bound _ _ v e)
  | .collection _ ts _, e, h => by
    rw [spineOccurrences,List.mem_append] at h
    rcases h with h | h
    · exact depths_bound path d 0 ts e h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact le_rfl

private theorem depths_bound (path : List Nat) (d i : Nat) :
    ∀ ts, ∀ e ∈ spineOccurrencesList (fun _ => 0) .right path d i ts, d ≤ e.depth
  | [], _, h => by cases h
  | t :: ts, e, h => by
    rw [spineOccurrencesList,List.mem_append] at h
    exact h.elim (depth_bound _ _ t e) (depths_bound _ _ _ ts e)
end

variable (sites : Pattern) (bs : Bindings)

private theorem moves (p : Pattern) (d : Nat) (room : Guard.Support.capture sites p.freeFvarNames ≤ d) :
    applyBindingsMoved? sites bs d p = some (applyBindingsScoped sites bs d p) := by
  apply applyBindingsMoved?_of_keeps []
  intro e he
  have member := DeclaredInstantiation.mem_freeFvarNames_of_mem_spineOccurrences _ _ _ _ _ e he
  have le := le_trans (Guard.Support.capture_le.mp room _ member) (depth_bound [] d p e he)
  cases h : captureDepth e.occurrence.name 0 sites <;> simp_all only [Option.all_none,
    Option.all_some,decide_eq_true_eq,Option.getD_some]

private theorem scoped_support (p : Pattern) (ordinary : noExplicitSubst p) (d k ext : Nat) :
    freeVars (applyBindingsScoped sites bs d (liftBVars k ext p)) =
      freeVars (applyBindings bs p) := by
  induction p using Pattern.inductionOn generalizing d k with
  | hbvar i =>
    simp only [liftBVars]
    split <;> simp only [applyBindingsScoped,applyBindings,freeVars]
  | hfvar y =>
    rw [liftBVars,applyBindingsScoped,applyBindings]
    cases bs.find? (·.1 == y) with
    | none => rfl
    | some pair =>
      obtain ⟨_,t⟩ := pair
      cases captureDepth y 0 sites <;> simp [lift_freeVars]
  | happly op ts ih =>
    simp only [liftBVars,applyBindingsScoped,applyBindings,freeVars,
      liftBVarsList_eq_map,applyBindingsScopedList_eq_map,List.flatMap_map]
    exact List.flatMap_congr fun t ht => ih t ht (allNoExplicitSubst_mem ordinary ht) d k
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [liftBVars,applyBindingsScoped,applyBindings,freeVars,freeVars]
    exact ih ordinary _ _
  | hsubst => cases ordinary
  | hcollection c ts r ih =>
    rw [liftBVars,applyBindingsScoped,applyBindings.eq_def,freeVars,freeVars,
      List.flatMap_append,List.flatMap_append]
    congr 1
    · simp only [liftBVarsList_eq_map,applyBindingsScopedList_eq_map,List.flatMap_map]
      exact List.flatMap_congr fun t ht => ih t ht (allNoExplicitSubst_mem ordinary ht) d k
    cases r with
    | none => rfl
    | some y =>
      simp only [restSplice]
      cases bs.find? (·.1 == y) with
      | none => rfl
      | some pair =>
        obtain ⟨_,t⟩ := pair
        cases t <;> try rfl
        case collection kind xs rest =>
          cases rest <;> try rfl
          by_cases same : kind == c
          · cases captureDepth y 0 sites <;> simp [same,List.flatMap_map,lift_freeVars]
          · simp [same]

/-- The capture convention opens as many extra slots as the subject
requires. The opening and all shifts preserve its free-name support. -/
theorem subject_support (d : Nat) (p : Pattern) (ordinary : noExplicitSubst p) :
    ∃ t, Guard.subject (some (implicitFrame sites d)) bs p = some t ∧
      freeVars t = freeVars (applyBindings bs p) := by
  change ∃ t, Guard.Support.read (implicitFrame sites d) bs p
    (Guard.Support.capture sites p.freeFvarNames - d) = some t ∧ _
  cases extra : Guard.Support.capture sites p.freeFvarNames - d with
  | zero =>
    rw [Guard.Support.read,ReplacementInterpretations.ByCapture.instantiate]
    refine ⟨_,moves sites bs p d (by omega),?_⟩
    simpa only [liftBVars_zero] using scoped_support sites bs p ordinary d 0 0
  | succ k =>
    have moved := moves sites bs (liftBVars 0 (k+1) p) (d + (k+1))
      (by rw [lift_free_names]; omega)
    rw [Guard.Support.read,ReplacementInterpretations.ByCapture.instantiate]
    refine ⟨_,congrArg (Option.map (Pattern.multiLambda (k+1) [])) moved,?_⟩
    rw [freeVars]
    exact scoped_support sites bs p ordinary _ _ _

private theorem reads_name (scope : Frame) (named : Engine.resolveFreshVarName bs x = some a) :
    Guard.nameAt (some scope) bs x = some (.fvar a) := by
  rw [Guard.nameAt]
  unfold Engine.resolveFreshVarName at named
  cases hit : bs.lookup x with
  | none => simp [hit] at named; rw [named]
  | some p =>
    cases p <;> simp [hit] at named
    subst a
    simp [moveBVars,liftBVars,lowerBVars?]

/-- This comparison concerns actual free atoms. The scoped reader can
also test a bound variable by weakening. -/
theorem capture_agrees (d : Nat) (c : FreshnessCondition)
    (ordinary : noExplicitSubst c.term) (atom : Engine.resolveFreshVarName bs c.varName = some a) :
    Guard.fresh (some (implicitFrame sites d)) bs c = Guard.fresh none bs c := by
  obtain ⟨t,read,support⟩ := subject_support sites bs d c.term ordinary
  rw [Guard.fresh,read,reads_name bs _ atom,Guard.fresh]
  simp only [Guard.subject,Guard.nameAt,atom,
    Option.map_some,Guard.independent,checkFreshness,isFresh,support]
  rfl

/-- Implicit capture sites and nested binders may have arbitrary depth.
The assignment may contain loose indices, including in collection members. -/
theorem capture_sound (d : Nat) (bound : Within parameters bs) (supplied : Satisfies bs hs)
    {c : FreshnessCondition} (ordinary : noExplicitSubst c.term)
    (ok : licensed parameters hs c) :
    bs ∈ Guard.fresh (some (implicitFrame sites d)) bs c := by
  have hit := sound bound supplied ok
  obtain ⟨_,atom,_⟩ := (guard_iff _ _).mp hit
  rw [capture_agrees sites bs d c ordinary atom]
  exact hit

end Scope

section Controls

theorem under_binder (sites : Pattern) (d : Nat) (bound : Within ["a","p"] bs)
    (given : bs ∈ Guard.fresh none bs ⟨"a",.fvar "p"⟩) :
    bs ∈ Guard.fresh (some (implicitFrame sites d)) bs
      ⟨"a",.lambda (some "a") (.apply "Pair" [.bvar 0,.fvar "p"])⟩ := by
  apply capture_sound sites bs d bound (hs := [⟨"a",.fvar "p"⟩])
  · simpa [Satisfies] using given
  · rfl
  · decide

theorem collision :
    [] ∈ Guard.fresh none [] ⟨"a",.fvar "p"⟩ ∧
    let σ : Bindings := [("a",.fvar "z"),("p",.apply "Var" [.fvar "z"])]
    σ ∉ Guard.fresh none σ ⟨"a",.fvar "p"⟩ := by
  simp [guard_iff,Engine.resolveFreshVarName,Bindings.lookup,applyBindings,freeVars]

theorem unanchored :
    let σ : Bindings := [("a",.apply "Zero" [])]
    σ ∉ Guard.fresh none σ ⟨"a",.apply "Ok" []⟩ := by
  simp [guard_iff,Engine.resolveFreshVarName,Bindings.lookup]

theorem same_spelling :
    let σ : Bindings := [("a",.fvar "seen")]
    Guard.independent (applyBindings σ (.fvar "seen")) (.fvar "a") ∧
      σ ∉ Guard.fresh none σ ⟨"a",.fvar "seen"⟩ := by
  simp [guard_iff,Guard.independent,checkFreshness,isFresh,
    Engine.resolveFreshVarName,Bindings.lookup,applyBindings,freeVars]

/-- Binder elimination can erase an offending occurrence. -/
theorem discarded :
    let c : FreshnessCondition := ⟨"a",.subst (.apply "K" []) (.fvar "a")⟩
    licensed [] [] c = false ∧ ∀ bs : Bindings, Within [] bs → bs ∈ Guard.fresh none bs c := by
  refine ⟨by decide,?_⟩
  intro bs bound
  simp [guard_iff,Engine.resolveFreshVarName,bound "a" (by simp),applyBindings,
    instantiateBVar,instantiateBVarAt,freeVars]

end Controls

#print axioms sound
#print axioms literal_sound
#print axioms literal_universal_iff
#print axioms premise
#print axioms universal_iff
#print axioms capture_agrees
#print axioms capture_sound
#print axioms under_binder
#print axioms discarded

end Mettapedia.GSLT.Compilation.Correctness.SchematicFreshness
