module

public import Mettapedia.GSLT.Compilation.Correctness.CallConversion

/-!
# The relation answers used by a scoped reduction

An execution has an ordered list of relation reads. A read includes
the request before matching and the tuple before conversion. Keeping
these reads suffices to replay that execution with a different service.
Repeated uses are retained. The other answers of either service do
not matter.

A caller can supply a finite list of derived facts in addition to
the ambient relations. The reference step at such an extension is
equivalent to a run in which every actual read has a justification.
This also gives a meaning to a recursively enumerable supply of answers
without asking for a finite enumeration of the whole supply.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RelationReads

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv builtinRelationTuples)
open ScopedPremiseCorrespondence
open Hosting.Premises.CallReturn
open CallConversion (Read Evidence RequestAt entries calls)
open CallFirings (Entry)

structure Use where
  relation : String
  request : List Pattern
  result : List Pattern
  deriving DecidableEq

def extend (env : RelationEnv) (uses : List Use) : RelationEnv where
  tuples n xs := env.tuples n xs ++ uses.filterMap fun u =>
    if u.relation = n ∧ u.request = xs then some u.result else none

def Available (l : LanguageDef.Source) (env : RelationEnv) (u : Use) : Prop :=
  u.result ∈ builtinRelationTuples l u.relation u.request ++ env.tuples u.relation u.request

variable {l : LanguageDef.Source} {env dst : RelationEnv} {T : Setoid Pattern}

theorem extend_iff (uses : List Use) (u : Use) :
    Available l (extend env uses) u ↔ Available l env u ∨ u ∈ uses := by
  rcases u with ⟨n,xs,ys⟩
  simp only [Available,extend,List.mem_append,List.mem_filterMap,ite_eq_iff,
    Option.some.injEq,reduceCtorEq,and_false,or_false,or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨⟨_,_,_⟩,m,⟨⟨rfl,rfl⟩,rfl⟩⟩
    exact m
  · exact fun m => ⟨_,m,⟨rfl,rfl⟩,rfl⟩

abbrev image (env : RelationEnv) (l : LanguageDef.Source) := RequestInputs.translate .schematic env l
abbrev EventAt (T : Setoid Pattern) (env : RelationEnv) (l : LanguageDef.Source) :=
  Event RequestAt Response Empty (Evidence T (image env l))

def uses : Evidence T (image env l) → List Use
  | .read (.relation name known args tuple ..) => [⟨name,(args.offer known).getD [],tuple⟩]
  | _ => []

def reads : List (EventAt T env l) → List Use
  | [] => []
  | .enter label :: events => uses label ++ reads events
  | _ :: events => reads events

theorem reads_append (left right : List (EventAt T env l)) :
    reads (left ++ right) = reads left ++ reads right := by
  induction left with
  | nil => rfl
  | cons head _ ih => cases head <;> simp only [List.cons_append,reads,ih,List.append_assoc]

theorem allowed (label : Evidence T (image env l)) : ∀ u ∈ uses label, Available l env u := by
  cases label with
  | select | change => simp [uses]
  | read op =>
    cases op with
    | fresh | supply | capture => simp [uses]
    | relation name bs args tuple shown found same extra final matched merged =>
      simp only [uses,List.mem_singleton,forall_eq]
      rw [ScopedPatterns.Columns.read] at found
      cases h : args.offer bs with
      | none => rw [h] at found; contradiction
      | some request =>
        rw [h] at found
        exact found

theorem replace_read (op : Read T (image env l))
    (ok : ∀ u ∈ uses (.read op), Available l dst u) :
    ∃ d : Read T (image dst l), d.question = op.question ∧ d.response = op.response ∧
        uses (.read d) = uses (.read op) := by
  cases op with
  | fresh bs x term result test => exact ⟨.fresh bs x term result test,rfl,rfl,rfl⟩
  | supply bs names known entered => exact ⟨.supply bs names known entered,rfl,rfl,rfl⟩
  | capture out raw shown same matched found => exact ⟨.capture out raw shown same matched found,rfl,rfl,rfl⟩
  | relation name bs args tuple shown found same extra final matched merged =>
    have accept : tuple ∈ args.read ((image dst l).query name) bs := by
      have given := ok _ (List.mem_singleton_self _)
      rw [ScopedPatterns.Columns.read] at found ⊢
      cases h : args.offer bs with
      | none => rw [h] at found; contradiction
      | some request =>
        rw [h] at given
        exact given
    exact ⟨.relation name bs args tuple shown accept same extra final matched merged,rfl,rfl,rfl⟩

theorem replace_entry {q label b} (step : (calls T (image env l)).entry q label b)
    (ok : ∀ u ∈ uses label, Available l dst u) :
    ∃ label', (calls T (image dst l)).entry q label' b ∧ uses label' = uses label := by
  obtain ⟨site,a,rfl,rfl,rfl⟩ := step
  cases site with
  | root i =>
    exact ⟨_,⟨.root i,a,rfl,rfl,rfl⟩,rfl⟩
  | child =>
    exact ⟨_,⟨.child,a,rfl,rfl,rfl⟩,rfl⟩
  | read =>
    obtain ⟨d,q,r,view⟩ := replace_read a ok
    exact ⟨_,⟨.read,d,congrArg Sum.inr q,rfl,congrArg Body.yield r⟩,view⟩

/-- Replay preserves the order of the reads, including repeated uses of
one answer. No extra reads are introduced by changing the service. -/
theorem reuse {focus v trace} (run : Evaluation (calls T (image env l)) focus v trace)
    (ok : ∀ u ∈ reads trace, Available l dst u) :
    (∀ u ∈ reads trace, Available l env u) ∧
    ∃ trace', Evaluation (calls T (image dst l)) focus v trace' ∧ reads trace' = reads trace := by
  induction run with
  | @enter q label b v trace rule _ ih =>
    simp only [reads,List.forall_mem_append] at ok
    obtain ⟨index,issue,same⟩ := replace_entry rule ok.1
    obtain ⟨good,tail,rest,eq⟩ := ih ok.2
    exact ⟨by simpa only [reads,List.forall_mem_append] using And.intro (allowed label) good,
      _,.enter issue rest,by rw [reads,reads,same,eq]⟩
  | check _ _ _ => contradiction
  | @invoke q k r v one rest _ _ left right =>
    simp only [reads,reads_append,List.forall_mem_append] at ok
    obtain ⟨first,x,hx,ex⟩ := left ok.1
    obtain ⟨last,y,hy,ey⟩ := right ok.2
    exact ⟨by simpa only [reads,reads_append,List.forall_mem_append] using And.intro first last,
      _,.invoke hx hy,by simp only [reads,reads_append,ex,ey]⟩
  | fresh openNames => cases openNames
  | yield v => exact ⟨by simp [reads],_,.yield v,rfl⟩
  | returned v => exact ⟨by simp [reads],_,.returned v,rfl⟩

abbrev Executes (T : Setoid Pattern) (l : LanguageDef.Source) (env : RelationEnv)
    (s : Pattern) (w : Witness) (t : Pattern) (trace : List (EventAt T env l)) :=
  Evaluation (calls T (image env l)) (.call (.inl s)) (answer (w,t)) trace

variable {s t : Pattern} {w : Witness}

theorem executes_iff :
    (∃ trace, Executes T l env s w t trace) ↔ StepValid env l s w t (.equational T) := by
  rw [StepValid,← CallConversion.returns_iff_valid_at,CallConversion.compile,Entry.returns_iff]
  rfl

theorem used {trace} (run : Executes T l env s w t trace) :
    ∀ u ∈ reads trace, Available l env u := by
  have every : ∀ u ∈ reads trace, Available l (extend .empty (reads trace)) u :=
    fun u m => (extend_iff _ _).mpr (.inr m)
  exact (reuse run every).1

theorem restrict {trace} (run : Executes T l env s w t trace) :
    ∃ other, Executes T l (extend .empty (reads trace)) s w t other ∧ reads other = reads trace :=
  (reuse run (fun _ m => (extend_iff _ _).mpr (.inr m))).2

/-- Only the supplied facts, not their closure under the desired
conclusion, may be used to discharge a premise. -/
def Supplied (env : RelationEnv) (permit : Use → Prop) (l : LanguageDef.Source)
    (T : Setoid Pattern) (s : Pattern) (w : Witness) (t : Pattern) : Prop :=
  ∃ support : List Use, (∀ u ∈ support, permit u) ∧
    StepValid (extend env support) l s w t (.equational T)

theorem supplied_iff {permit : Use → Prop} :
    Supplied env permit l T s w t ↔
      ∃ (service : RelationEnv) (trace : List (EventAt T service l)), Executes T l service s w t trace ∧
        ∀ u ∈ reads trace, Available l env u ∨ permit u := by
  constructor
  · rintro ⟨support,allowedHere,valid⟩
    obtain ⟨trace,run⟩ := executes_iff.mpr valid
    exact ⟨_,trace,run,fun u m => ((extend_iff _ _).mp (used run u m)).imp_right (allowedHere u)⟩
  · classical
    rintro ⟨service,trace,run,good⟩
    let subset := (reads trace).filter fun u => decide (permit u)
    have allow : ∀ u ∈ reads trace, Available l (extend env subset) u := by
      intro u m
      refine (extend_iff _ _).mpr ((good u m).imp_right fun yes => ?_)
      exact List.mem_filter.mpr ⟨m,decide_eq_true yes⟩
    obtain ⟨other,done,_⟩ := (reuse run allow).2
    exact ⟨subset,fun _ m => of_decide_eq_true (List.mem_filter.mp m).2,executes_iff.mp ⟨other,done⟩⟩

/-- The order on the machine's history is newest first. -/
theorem firings_iff (trace : List (EventAt T env l)) :
    Relation.ReflTransGen (CallFirings.Move (CallConversion.compile T (image env l)))
        (⟨.call (.inl s),[]⟩,[]) (⟨.returned (answer (w,t)),[]⟩,trace.reverse) ↔
      Executes T l env s w t trace :=
  (Entry.run_iff_walk (clauses := entries T (image env l))).trans (walk_iff _)

/-- If no extra premise can be established, the ordinary step is
recovered for exactly the original witness. -/
theorem no_extra {permit : Use → Prop} (denied : ∀ u, ¬permit u) :
    Supplied env permit l T s w t ↔ StepValid env l s w t (.equational T) := by
  rw [supplied_iff,← executes_iff]
  constructor
  · rintro ⟨service,trace,run,good⟩
    obtain ⟨next,ok,_⟩ := (reuse run fun u m => (good u m).resolve_right (denied u)).2
    exact ⟨next,ok⟩
  · rintro ⟨trace,run⟩
    exact ⟨_,_,run,fun u m => Or.inl (used run u m)⟩

#print axioms firings_iff
#print axioms no_extra
#print axioms reuse
#print axioms restrict
#print axioms supplied_iff

end Mettapedia.GSLT.Compilation.Correctness.RelationReads
