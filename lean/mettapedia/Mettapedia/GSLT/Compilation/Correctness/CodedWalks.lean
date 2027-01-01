module

public import Mettapedia.GSLT.Compilation.Correctness.SchematicEnumeration
public import Mettapedia.GSLT.Control.ResumableSearch.Ranked

/-!
# Effective searches retaining every witnessed step of a finite walk

The work bound controls both path length and the finite supply of steps.
The state keeps the stage index, the current object and the ordered log
of proofs with their results. Equality of endpoints never merges logs.

For an arbitrary diagram, enumeration on codes of all local histories
is equivalent to uniform enumeration of witnessed contractions and
allowed changes of representative. Each change records the resulting
term. The log does not distinguish two equation derivations with the
same endpoints. Effective preparation of cofinal probes then suffices
for enumeration of the compiled reduction between the original inputs.

A sequence of growing finite tables with a single rule realizes every
recursively enumerable predicate. Without the uniformity hypothesis
the same construction can exceed recursive enumerability.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedWalks

open Mettapedia.Computability CodeComputable
open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)
open Control.ResumableSearch (Walk)
open EnumerableSteps (cumulative cumulative_exact cumulative_computable endpoints_computable)

variable {I X E : Type}

abbrev State (I X E : Type) := I × X × List (E × X)

section Histories

variable (R : I → X → E → X → Prop) (next : ℕ → I × X → List (E × X))

inductive Move : State I X E → State I X E → Prop
  | push {i : I} {x y : X} {w : E} {log : List (E × X)} (ok : R i x w y) :
    Move (i,x,log) (i,y,log ++ [(w,y)])

theorem readback {s t : State I X E} (path : Relation.ReflTransGen (Move R) s t) :
    ∃ log, t.1 = s.1 ∧ t.2.2 = s.2.2 ++ log ∧ Walk (R s.1) s.2.1 log t.2.1 := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],rfl,(List.append_nil _).symm,rfl⟩
  | head first _ ih =>
    obtain ⟨tail,id,steps,valid⟩ := ih
    cases first with
    | @push i x y w earlier ok =>
      refine ⟨(w,y)::tail,id,?_,ok,valid⟩
      simpa only [List.append_assoc,List.singleton_append] using steps

theorem perform {i : I} {x y : X} {path : List (E × X)} (valid : Walk (R i) x path y)
    (log : List (E × X)) :
    Relation.ReflTransGen (Move R) (i,x,log) (i,y,log ++ path) := by
  induction path generalizing log x with
  | nil =>
    change x = y at valid
    simp only [valid,List.append_nil]
    exact .refl
  | cons step tail ih =>
    obtain ⟨w,z⟩ := step
    refine .head (.push valid.1) ?_
    simpa only [List.append_assoc,List.singleton_append] using
      ih valid.2 (log ++ [(w,z)])

def advance (n : ℕ) (s : State I X E) :=
  (next n (s.1,s.2.1)).map fun p => (s.1,p.2,s.2.2 ++ [p])

variable {R next}

theorem advance_exact
    (lists : ∀ i x w y, R i x w y ↔ ∃ n, (w,y) ∈ next n (i,x))
    (s t : State I X E) : Move R s t ↔ ∃ n, t ∈ advance next n s := by
  constructor
  · intro step
    cases step with
    | push r =>
      obtain ⟨n,h⟩ := (lists _ _ _ _).mp r
      exact ⟨n,List.mem_map.mpr ⟨_,h,rfl⟩⟩
  · rintro ⟨n,entry⟩
    obtain ⟨⟨w,z⟩,h,rfl⟩ := List.mem_map.mp entry
    exact .push ((lists _ _ _ _).mpr ⟨n,h⟩)

def logs (next : ℕ → I × X → List (E × X)) (n : ℕ) (s : I × X) :=
  (boundedEndpoints (cumulative (advance next)) n (s.1,s.2,[])).map Prod.snd

theorem logs_exact (lists : ∀ i x w y, R i x w y ↔ ∃ n, (w,y) ∈ next n (i,x))
    (s : I × X) :
    Enumerates (fun n => logs next n s) (fun p => Walk (R s.1) s.2 p.2 p.1) := by
  have reached := endpoints_enumerate (cumulative_exact (advance_exact lists)) (s.1,s.2,[])
  constructor
  · intro n p mem
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨log,_,eq,valid⟩ := readback R (reached.sound n q h)
    change q.2.2 = [] ++ log at eq
    simpa only [List.nil_append] using eq ▸ valid
  · intro p valid
    obtain ⟨k,seen⟩ := reached.complete _ (perform R valid [])
    exact ⟨k,fun n le => List.mem_map.mpr ⟨_,seen n le,rfl⟩⟩

variable [Coded I] [Coded X] [Coded E]

theorem logs_computable (steps : CodeComputable₂ next) :
    CodeComputable₂ (logs next) := by
  have move : CodeComputable₂ (advance next) :=
    list_map (image := fun z p => (z.2.1,p.2,z.2.2.2 ++ [p]))
      (steps.comp (pair fst (pair (fst.comp snd) (fst.comp (snd.comp snd)))))
      (pair (fst.comp (snd.comp fst))
        (pair (snd.comp snd) (list_append (snd.comp (snd.comp (snd.comp fst))) (list_cons snd list_nil))))
  have reached := endpoints_computable (cumulative_computable move)
  exact list_map (image := fun _ p => p.2)
    (reached.comp (pair fst (pair (fst.comp snd) (pair (snd.comp snd) list_nil)))) (snd.comp snd)

end Histories

section Public

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep PatternCode
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (tableOr_computable)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (TuplesComputable list_code_injective)
open ScopedPremiseCorrespondence
open SchematicEnumeration (listing listing_computable stepValid_iff_listed witnessTarget_injective)

variable (env : I → RelationEnv) (lang : I → LanguageDef.Source)

/-- One actual return of the schematic Transform program when internal
calls use the written endpoints. -/
def Returns (i : I) (x : Pattern) (w : Witness) (y : Pattern) :=
  CallFirings.Returns (CallConversion.compile ⊥
    (RequestInputs.translate .schematic (env i) (lang i))) (.inl x) (answer (w,y))

def offers (n : ℕ) (s : I × Pattern) :=
  listing env (lang s.1) s.1 n s.2

theorem returns_iff (i : I) (x : Pattern) (w : Witness) (y : Pattern) :
    Returns env lang i x w y ↔ ∃ n, (w,y) ∈ offers env lang n (i,x) := by
  rw [Returns, CallConversion.returns_iff_checked, Inputs.checkStep_eq_some_iff]
  exact stepValid_iff_listed env (lang i) i x w y

abbrev Record := Pattern × List (Witness × Pattern)

def executions (n : ℕ) (s : I × Pattern) : List Record := logs (offers env lang) n s

theorem execution_exact (s : I × Pattern) :
    Enumerates (fun n => executions env lang n s)
      (fun p => Walk (Returns env lang s.1) s.2 p.2 p.1) :=
  logs_exact (returns_iff env lang) s

private theorem pair_injective {α β : Type} [Coded α] [Coded β]
    (ha : Function.Injective (code : α → ℕ)) (hb : Function.Injective (code : β → ℕ)) :
    Function.Injective (code : α × β → ℕ) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  obtain ⟨l,r⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (ha l) (hb r)

theorem record_injective : Function.Injective (code : Record → ℕ) :=
  pair_injective patternCode_injective' (list_code_injective witnessTarget_injective)

variable [Coded I]

/-- A computable index into a catalogue permits different signatures,
providers and rule bodies at different stages, including an infinite
index of stages. Each catalogue entry is an ordinary public language. -/
theorem catalogue (relations : TuplesComputable env)
    (base : LanguageDef.Source) (languages : List LanguageDef.Source)
    {select : I → ℕ} (choice : CodeComputable select)
    (atStage : ∀ i, lang i = languages.getD (select i) base) :
    CodeComputable₂ (offers env lang) := by
  let reader (L : LanguageDef.Source) (x : ℕ × I × Pattern) := listing env L x.2.1 x.1 x.2.2
  have one (L) : CodeComputable (reader L) :=
    (listing_computable env L relations).comp
      (pair (fst.comp snd) (pair fst (snd.comp snd)))
  have table := tableOr_computable (one base) (languages.map reader) (by
    intro f m
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
    exact one l)
  refine (table.comp (pair (choice.comp (fst.comp snd)) CodeComputable.id)).of_eq ?_
  rintro ⟨bound,i,x⟩
  change (languages.map reader).getD (select i) (reader base) (bound,i,x) =
    reader (lang i) (bound,i,x)
  rw [atStage,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases languages[select i]? <;> rfl

theorem enumerable (effective : CodeComputable₂ (offers env lang)) :
    EnumerableOnCodes (fun (s : I × Pattern) (p : Record) =>
      Walk (Returns env lang s.1) s.2 p.2 p.1) := by
  refine enumerableOnCodes_of_bounded record_injective (logs_computable effective) ?_
  intro s p
  have spec := execution_exact env lang s
  constructor
  · intro valid
    obtain ⟨n,h⟩ := spec.complete p valid
    exact ⟨n,h n le_rfl⟩
  · rintro ⟨n,h⟩
    exact spec.sound n p h

theorem fixed_language (relations : TuplesComputable env) (L : LanguageDef.Source) :
    EnumerableOnCodes (fun (s : I × Pattern) (p : Record) =>
      Walk (Returns env (fun _ => L) s.1) s.2 p.2 p.1) :=
  enumerable env _ (catalogue env _ relations L [] (const 0) (fun _ => rfl))

#print axioms execution_exact
#print axioms catalogue
#print axioms fixed_language

end Public

section Diagrams

open _root_.CategoryTheory
open IndexedOperational.OperationalColimits (Reduction)
open Control.FilteredEvaluationSearch (Probe Cofinal)
open IndExecution (programs runAt)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep PatternCode
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (option_code_injective list_code_injective)
open FilteredExecution (Stage)

variable {J : Type} [SmallCategory J] (D : FilteredExecution.Diagram J)

abbrev Trace := List (Option Witness × Pattern)

/-- A silent entry records a change of equation representative.
A contraction entry retains the full public witness. -/
def Edge (k : J) (x : Pattern) : Option Witness → Pattern → Prop
  | none, y => Equivalent (D.stage k).provider (D.stage k).language x y
  | some w, y => StepValid (D.stage k).provider (D.stage k).language x w y (D.stage k).policy

theorem walk_iff_run (k : J) (select : ℕ → Bool) (x y : Pattern) :
    (∃ path, Walk (Edge D k) x path y) ↔ (D.stage k).Run select x y := by
  rw [Control.ResumableSearch.walk_iff, (D.stage k).run_iff]
  apply ScopedContexts.paths_iff_at
  intro s t
  constructor
  · rintro ⟨(_|w),step⟩
    · exact .inr step
    · exact .inl ⟨w,step⟩
  · rintro (⟨w,h⟩|h)
    · exact ⟨some w,h⟩
    · exact ⟨none,h⟩

variable {i j : J} (probes : ℕ → Option (Probe i j))

/-- The data required of a prepared request are just the name of the
receiving stage and the two terms in its syntax. -/
def request (r : ℕ) (q : Pattern × Pattern) : Option (J × Pattern × Pattern) :=
  (probes r).map fun c =>
    (c.stage,(D.arrow c.first).mapTerm q.1,(D.arrow c.second).mapTerm q.2)

/-- A trace names its probe. Its endpoints are recovered from the
original question and the declared diagram. -/
def Valid (q : Pattern × Pattern) (p : ℕ × Trace) : Prop :=
  ∃ k x y, request D probes p.1 q = some (k,x,y) ∧ Walk (Edge D k) x p.2 y

variable (next : ℕ → J × Pattern → List (Option Witness × Pattern))

def issue (n : ℕ) (s : J × Pattern × Pattern) : List Trace :=
  ((logs next n (s.1,s.2.1)).filter fun p => decide (p.1 = s.2.2)).map Prod.snd

def turn (n : ℕ) (q : Pattern × Pattern) : List (ℕ × Trace) :=
  (List.range (n+1)).flatMap fun r =>
    ((request D probes r q).toList.flatMap (issue next n)).map fun path => (r,path)

variable {next}

/-- The scheduler does not have to decide when no new probes will
appear. All indices at most the turn receive another work allowance. -/
theorem turns (lists : ∀ k x w y, Edge D k x w y ↔ ∃ n, (w,y) ∈ next n (k,x))
    (q : Pattern × Pattern) :
    Enumerates (fun n => turn D probes next n q) (Valid D probes q) := by
  constructor
  · rintro n ⟨r,path⟩ hit
    obtain ⟨rank,_,found⟩ := List.mem_flatMap.mp hit
    obtain ⟨w,sent,eq⟩ := List.mem_map.mp found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨⟨k,x,y⟩,atStage,seen⟩ := List.mem_flatMap.mp sent
    obtain ⟨⟨target,trace⟩,present,rfl⟩ := List.mem_map.mp seen
    obtain ⟨mem,same⟩ := List.mem_filter.mp present
    change decide (target = y) = true at same
    obtain rfl := of_decide_eq_true same
    exact ⟨k,x,_,Option.mem_toList.mp atStage,(logs_exact lists (k,x)).sound n _ mem⟩
  · rintro ⟨r,path⟩ ⟨k,x,y,atStage,valid⟩
    obtain ⟨m,ready⟩ := (logs_exact lists (k,x)).complete (y,path) valid
    refine ⟨max r m, fun n le => List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨path,List.mem_flatMap.mpr ⟨(k,x,y),Option.mem_toList.mpr atStage,?_⟩,rfl⟩⟩⟩
    exact List.mem_map.mpr ⟨(y,path),List.mem_filter.mpr ⟨ready n (by omega),decide_eq_true rfl⟩,rfl⟩

theorem realized [IsFiltered J] (select : J → ℕ → Bool) (covers : Cofinal probes) (x y : Pattern) :
    Reduction (programs D select).F (runAt D select i x) (runAt D select j y) ↔
      ∃ p, Valid D probes (x,y) p := by
  rw [IndExecution.probes_iff]
  constructor
  · rintro ⟨k,a,b,run⟩
    obtain ⟨rank,c,found,u,first,second⟩ := covers ⟨k,a,b⟩
    have later := FilteredExecution.Stage.transport (D.arrow u) (select c.stage) run
    change a ≫ u = c.first at first
    change b ≫ u = c.second at second
    rw [← D.compose,← D.compose,first,second] at later
    obtain ⟨p,h⟩ := (walk_iff_run D _ _ _ _).mpr later
    exact ⟨(rank,p),c.stage,_,_,by simp [request,found],h⟩
  · rintro ⟨⟨rank,p⟩,k,s,t,prepared,valid⟩
    obtain ⟨c,_,same⟩ := Option.map_eq_some_iff.mp prepared
    obtain ⟨rfl,rfl,rfl⟩ := (show c.stage = k ∧ (D.arrow c.first).mapTerm x = s ∧
        (D.arrow c.second).mapTerm y = t by simpa using same)
    exact ⟨_,c.first,c.second,(walk_iff_run D _ _ _ _).mp ⟨p,valid⟩⟩

#print axioms turns
#print axioms realized

variable [Coded J]

theorem turn_computable (prepare : CodeComputable₂ (request D probes))
    (steps : CodeComputable₂ next) :
    CodeComputable₂ (turn D probes next) := by
  have issued : CodeComputable₂ (issue next) :=
    list_map (image := fun _ p => p.2)
      (list_filter (test := fun z p => decide (p.1 = z.2.2.2))
        ((logs_computable steps).comp (pair fst (pair (fst.comp snd) (fst.comp (snd.comp snd)))))
        ((beq_of_injective patternCode_injective').comp
          (pair (fst.comp snd) (snd.comp (snd.comp (snd.comp fst)))))) (snd.comp snd)
  have byRank : CodeComputable fun z : (ℕ × Pattern × Pattern) × ℕ =>
      (request D probes z.2 z.1.2).toList.flatMap (issue next z.1.1) := by
    refine (option_casesOn (onNone := fun _ => ([] : List Trace))
      (onSome := fun z s => issue next z.1.1 s)
      (prepare.comp (pair snd (snd.comp fst))) list_nil
      (issued.comp (pair (fst.comp (fst.comp fst)) snd))).of_eq ?_
    intro z
    cases request D probes z.2 z.1.2 <;> simp
  exact list_flatMap (list_range (nat_add fst (const 1)))
    (list_map (image := fun z p => (z.2,p)) byRank (pair (snd.comp fst) snd))

omit [Coded J] in
theorem trace_injective : Function.Injective (code : ℕ × Trace → ℕ) :=
  pair_injective (fun _ _ h => h) (list_code_injective
    (pair_injective (option_code_injective EnumerableSteps.witness_injective) patternCode_injective'))

theorem evidence (prepare : CodeComputable₂ (request D probes))
    (steps : CodeComputable₂ next)
    (lists : ∀ k x w y, Edge D k x w y ↔ ∃ n, (w,y) ∈ next n (k,x)) :
    EnumerableOnCodes (Valid D probes) := by
  apply enumerableOnCodes_of_bounded trace_injective (turn_computable D probes prepare steps)
  intro q p
  have spec := turns D probes lists q
  constructor
  · intro valid
    obtain ⟨n,h⟩ := spec.complete p valid
    exact ⟨n,h n le_rfl⟩
  · rintro ⟨n,h⟩
    exact spec.sound n p h

/-- A uniform numerical search for the reduction of the compiled
ind-object. Inputs remain at their original stages. -/
theorem reductions [IsFiltered J] (select : J → ℕ → Bool) (covers : Cofinal probes)
    (prepare : CodeComputable₂ (request D probes)) (steps : CodeComputable₂ next)
    (lists : ∀ k x w y, Edge D k x w y ↔ ∃ n, (w,y) ∈ next n (k,x)) :
    EnumerableOnCodes fun x y =>
      Reduction (programs D select).F (runAt D select i x) (runAt D select j y) := by
  have sizes := list_length (turn_computable D probes prepare steps)
  obtain ⟨count,computed,agrees⟩ := sizes
  have test : Computable fun t : (ℕ × ℕ) × ℕ =>
      decide (0 < count (Nat.pair t.2 (Nat.pair t.1.1 t.1.2))) :=
    Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) (computed.comp
      (Primrec₂.natPair.to_comp.comp Computable.snd
        (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
          (Computable.snd.comp Computable.fst))))
  have search : Partrec fun p : ℕ × ℕ => Nat.rfind fun n =>
      (decide (0 < count (Nat.pair n (Nat.pair p.1 p.2))) : Part Bool) :=
    Partrec.rfind test.partrec
  refine ⟨fun p => ∃ n, 0 < count (Nat.pair n (Nat.pair p.1 p.2)),
    (Partrec.dom_re search).of_eq (fun p => Nat.rfind_dom.trans (by simp)), fun x y => ?_⟩
  have size (n : ℕ) : count (Nat.pair n (Nat.pair (code x) (code y))) =
      (turn D probes next n (x,y)).length := agrees (n,x,y)
  simp only [size,realized D probes select covers]
  constructor
  · rintro ⟨n,pos⟩
    obtain ⟨p,h⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
    exact ⟨p,(turns D probes lists _).sound n p h⟩
  · rintro ⟨p,valid⟩
    obtain ⟨n,h⟩ := (turns D probes lists _).complete p valid
    exact ⟨n,List.length_pos_of_mem (h n le_rfl)⟩

#print axioms turn_computable
#print axioms evidence
#print axioms reductions

/-- In an equation-free stage the only conversion entry is reflexive.
The same list works for either choice of the internal policy. -/
def plain (n : ℕ) (s : J × Pattern) : List (Option Witness × Pattern) :=
  (none,s.2) :: (offers (fun k => (D.stage k).provider) (fun k => (D.stage k).language) n s).map
    (fun p => (some p.1,p.2))

omit [Coded J] in
theorem plain_iff (free : ∀ k, (D.stage k).language.isEquationFree = true)
    (k : J) (x : Pattern) (w : Option Witness) (y : Pattern) :
    Edge D k x w y ↔ ∃ n, (w,y) ∈ plain D n (k,x) := by
  cases w with
  | none =>
    have nil := Mettapedia.GSLT.LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree (free k)
    rw [Edge,Equivalent,equivalentSetoid_structural _ _ nil]
    change OnePass.Equivalent _ _ x y ↔ _
    rw [equivalent_iff_eq_of_isEquationFree (free k)]
    simp [plain,eq_comm]
  | some w =>
    have policy : StepValid (D.stage k).provider (D.stage k).language x w y (D.stage k).policy ↔
        StepValid (D.stage k).provider (D.stage k).language x w y := by
      unfold FilteredExecution.Stage.policy ScopedContexts.policy
      cases (D.stage k).reading with
      | presentation => exact Iff.rfl
      | equational => exact stepValid_declared_iff_of_isEquationFree (free k) w
    rw [Edge,policy,SchematicEnumeration.stepValid_iff_listed
      (fun k => (D.stage k).provider) (D.stage k).language k]
    simp [plain,offers]

open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (TuplesComputable)

theorem plain_computable
    (relations : TuplesComputable (fun k => (D.stage k).provider))
    (base : LanguageDef.Source) (languages : List LanguageDef.Source)
    {select : J → ℕ} (choice : CodeComputable select)
    (atStage : ∀ k, (D.stage k).language = languages.getD (select k) base) :
    CodeComputable₂ (plain D) := by
  have tracked := catalogue (fun k => (D.stage k).provider) (fun k => (D.stage k).language)
    relations base languages choice atStage
  exact list_cons (pair option_none (snd.comp snd))
    (list_map (image := fun _ p => (some p.1,p.2)) tracked (pair (option_some (fst.comp snd)) (snd.comp snd)))

/-- A concrete class of varying presentations. No numerical tracker for
matching, substitution, guards, scoped checking or execution is an input.
The route program and tuple providers must be uniform in the stage. -/
theorem catalogue_iff [IsFiltered J] (focus : J → ℕ → Bool) (covers : Cofinal probes)
    (prepare : CodeComputable₂ (request D probes))
    (relations : TuplesComputable (fun k => (D.stage k).provider))
    (base : LanguageDef.Source) (languages : List LanguageDef.Source)
    {select : J → ℕ} (choice : CodeComputable select)
    (atStage : ∀ k, (D.stage k).language = languages.getD (select k) base)
    (free : ∀ k, (D.stage k).language.isEquationFree = true) :
    EnumerableOnCodes (Valid D probes) ∧
    EnumerableOnCodes (fun x y =>
      Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y)) ∧
    ∀ x y, Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y) ↔
      ∃ bound p, ∀ b ≥ bound, p ∈ turn D probes (plain D) b (x,y) := by
  have list := plain_iff D free
  have step := plain_computable D relations base languages choice atStage
  refine ⟨evidence D probes prepare step list, reductions D probes focus covers prepare step list, ?_⟩
  intro x y
  rw [realized D probes focus covers]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨n,seen⟩ := (turns D probes list _).complete p h
    exact ⟨n,p,seen⟩
  · rintro ⟨n,p,hit⟩
    exact ⟨p,(turns D probes list _).sound n p (hit n le_rfl)⟩

#print axioms plain_iff
#print axioms catalogue_iff

section Uniform

open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (Decoder pattern witness)
open Nat.Partrec (Code)

/-- Enumerate positive answers by running one recognizer on a growing
finite supply. Each candidate is an actual term or proof. -/
theorem supply {α β : Type} [Coded α] [Coded β] (decoder : Decoder β)
    {R : α → β → Prop} (re : EnumerableOnCodes R) :
    ∃ read : ℕ → α → List β, CodeComputable₂ read ∧
      ∀ a b, R a b ↔ ∃ n, b ∈ read n a := by
  obtain ⟨pred_,positive,agrees⟩ := re
  obtain ⟨c,runs⟩ := RelationalHosting.Effective.implement positive
  let test (n : ℕ) (u : ℕ) := (c.evaln n u).isSome
  have check : CodeComputable₂ test :=
    of_computable_test₂ ((Primrec.option_isSome.comp
      (Code.primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair Primrec.snd))).to_comp)
  let accept (z : ℕ × α) (b : β) :=
    test z.1 (Encodable.encode (code z.2,code b))
  have ok : CodeComputable₂ accept := by
    have enc : CodeComputable₂ (fun x y : ℕ => Encodable.encode (x,y)) :=
      of_computable₂ Computable.encode
    exact check.comp (pair (fst.comp fst)
      (enc.comp (pair (code'.comp (snd.comp fst)) (code'.comp snd))))
  refine ⟨fun n a => (decoder.upTo n).filter (accept (n,a)),
    list_filter (decoder.upTo_computable.comp fst) ok,fun a b => ?_⟩
  have h := (agrees a b).symm.trans ((runs (code a, code b)).trans
    (RelationalHosting.Effective.available c _))
  rw [h]
  constructor
  · intro yes
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp yes
    obtain ⟨n,done⟩ := Code.evaln_complete.mp hv
    let k := max n (code b + 1)
    exact ⟨k,List.mem_filter.mpr ⟨decoder.mem_upTo b (by unfold k; omega),
      Option.isSome_iff_exists.mpr ⟨v,Code.evaln_mono (le_max_left n _) done⟩⟩⟩
  · rintro ⟨n,mem⟩
    obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp mem).2
    exact (Code.evaln_sound (x := v) hit).1

private theorem pull {α β γ : Type} [Coded α] [Coded β] [Coded γ]
    {R : α → β → Prop} {S : α → γ → Prop} {g : γ → β}
    (h : EnumerableOnCodes R) (f : CodeComputable g)
    (agrees : ∀ a z, R a (g z) ↔ S a z) : EnumerableOnCodes S := by
  obtain ⟨p,hp,eq⟩ := h
  obtain ⟨t,ht,tracks⟩ := f
  exact ⟨fun v => p (v.1,t v.2), Partrec.comp hp (Computable.fst.pair (ht.comp Computable.snd)),
    fun a z => by
      change p (code a,t (code z)) ↔ S a z
      rw [tracks,eq,agrees]⟩

def Contraction (s : J × Pattern) (p : Witness × Pattern) :=
  Edge D s.1 s.2 (some p.1) p.2

def Conversion (s : J × Pattern) (y : Pattern) := Edge D s.1 s.2 none y

def History (s : J × Pattern) (record : Pattern × Trace) :=
  Walk (Edge D s.1) s.2 record.2 record.1

theorem primitive_supply (fire : EnumerableOnCodes (Contraction D))
    (eqv : EnumerableOnCodes (Conversion D)) :
    ∃ next : ℕ → J × Pattern → List (Option Witness × Pattern), CodeComputable₂ next ∧
      ∀ k x w y, Edge D k x w y ↔ ∃ n, (w,y) ∈ next n (k,x) := by
  obtain ⟨steps,cs,law⟩ := supply (witness.pair pattern) fire
  obtain ⟨changes,ce,equations⟩ := supply pattern eqv
  let list (n : ℕ) (z : J × Pattern) :=
    ((steps n z).map (fun p => (some p.1,p.2))) ++ ((changes n z).map fun y => (none,y))
  refine ⟨list,list_append (list_map (image := fun _ p => (some p.1,p.2)) cs
    (pair (option_some (fst.comp snd)) (snd.comp snd)))
    (list_map (image := fun _ y => (none,y)) ce (pair option_none snd)),?_⟩
  intro k x w y
  cases w with
  | none => simpa [list,Conversion] using equations (k,x) y
  | some w => simpa [list,Contraction] using law (k,x) (w,y)

/-- Uniform enumeration of *all* logs is equivalent to uniform
enumeration of contractions with their witnesses and of conversions.
The converse tests just singleton logs. -/
theorem histories_iff :
    EnumerableOnCodes (History D) ↔
      EnumerableOnCodes (Contraction D) ∧ EnumerableOnCodes (Conversion D) := by
  constructor
  · intro h
    constructor
    · exact pull (g := fun p : Witness × Pattern => (p.2,[(some p.1,p.2)])) h
        (pair snd (list_cons (pair (option_some fst) snd) list_nil))
        (fun s p => by simp [History,Walk,Contraction])
    · exact pull (g := fun y : Pattern => (y,[(none,y)])) h
        (pair CodeComputable.id (list_cons (pair option_none CodeComputable.id) list_nil))
        (fun s y => by simp [History,Walk,Conversion])
  · rintro ⟨fire,eqv⟩
    obtain ⟨move,computes,law⟩ := primitive_supply D fire eqv
    have inj : Function.Injective (code : Pattern × Trace → ℕ) :=
      pair_injective patternCode_injective' (list_code_injective
        (pair_injective (option_code_injective EnumerableSteps.witness_injective) patternCode_injective'))
    apply enumerableOnCodes_of_bounded inj (logs_computable computes)
    intro s p
    have exactAt := logs_exact law s
    constructor
    · intro valid
      obtain ⟨n,h⟩ := exactAt.complete p valid
      exact ⟨n,h n le_rfl⟩
    · rintro ⟨n,mem⟩
      exact exactAt.sound n p mem

/-- The diagram may change language, signature and equation policy at
every stage. The input programs list positive facts only. -/
theorem uniform [IsFiltered J] (focus : J → ℕ → Bool) (covers : Cofinal probes)
    (prepare : CodeComputable₂ (request D probes))
    (fire : EnumerableOnCodes (Contraction D)) (eqv : EnumerableOnCodes (Conversion D)) :
    EnumerableOnCodes (Valid D probes) ∧
    EnumerableOnCodes (fun x y =>
      Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y)) := by
  obtain ⟨move,computes,law⟩ := primitive_supply D fire eqv
  exact ⟨evidence D probes prepare computes law, reductions D probes focus covers prepare computes law⟩

#print axioms supply
#print axioms histories_iff
#print axioms uniform

/-- With public schematic calls at the written arguments, the full
contraction tracker follows from the tuple program and the catalogue.
There may be equations on either side of every contraction. -/
theorem catalogue_contractions
    (relations : TuplesComputable (fun k => (D.stage k).provider))
    (base : LanguageDef.Source) (languages : List LanguageDef.Source)
    {select : J → ℕ} (choice : CodeComputable select)
    (atStage : ∀ k, (D.stage k).language = languages.getD (select k) base)
    (written : ∀ k, (D.stage k).reading = .presentation ∨
      (D.stage k).language.isEquationFree = true) :
    EnumerableOnCodes (Contraction D) := by
  apply enumerableOnCodes_of_bounded SchematicEnumeration.witnessTarget_injective
    (catalogue (fun k => (D.stage k).provider) (fun k => (D.stage k).language)
      relations base languages choice atStage)
  rintro ⟨k,x⟩ ⟨w,y⟩
  refine Iff.trans ?_ (SchematicEnumeration.stepValid_iff_listed
    (fun k => (D.stage k).provider) (D.stage k).language k x w y)
  change StepValid (D.stage k).provider (D.stage k).language x w y (D.stage k).policy ↔ _
  unfold Stage.policy ScopedContexts.policy
  cases h : (D.stage k).reading with
  | presentation => exact Iff.rfl
  | equational =>
    exact stepValid_declared_iff_of_isEquationFree
      ((written k).resolve_left (by simp [h])) w

/-- For this family a uniform list of equations between representatives
is necessary and sufficient for an effective listing of all local logs.
No normalization algorithm for the equations is required. -/
theorem catalogue_histories
    (relations : TuplesComputable (fun k => (D.stage k).provider))
    (base : LanguageDef.Source) (languages : List LanguageDef.Source)
    {select : J → ℕ} (choice : CodeComputable select)
    (atStage : ∀ k, (D.stage k).language = languages.getD (select k) base)
    (written : ∀ k, (D.stage k).reading = .presentation ∨
      (D.stage k).language.isEquationFree = true) :
    EnumerableOnCodes (History D) ↔ EnumerableOnCodes (Conversion D) := by
  rw [histories_iff]
  exact and_iff_right (catalogue_contractions D relations base languages choice atStage written)

#print axioms catalogue_histories

end Uniform

section Chain

open Control.ListedStageRoutes (sequenceProbes sequenceProbes_cofinal)

variable (A : FilteredExecution.Diagram ℕ)

def hop (p : ℕ × Pattern) : ℕ × Pattern :=
  (p.1 + 1,(A.arrow (homOfLE (Nat.le_succ p.1))).mapTerm p.2)

theorem hop_iterates (i n : ℕ) (x : Pattern) :
    (hop A)^[n] (i,x) =
      (i+n, (A.arrow (homOfLE (Nat.le_add_right i n))).mapTerm x) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply]
    have same : homOfLE (Nat.le_add_right i 0) = 𝟙 i := Subsingleton.elim _ _
    rw [same,A.identity]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [hop]
    rw [← A.compose]
    rfl

/-- On a sequence of languages only the adjacent maps need numerical
implementations. Iteration prepares every longer pair of routes. -/
theorem prepare_sequence (adjacent : CodeComputable (hop A)) (i j : ℕ) :
    CodeComputable₂ (request A (sequenceProbes i j)) := by
  let height (n : ℕ) := max i j + n
  let side (a : ℕ) (p : ℕ × Pattern) := ((hop A)^[height p.1 - a] (a,p.2)).2
  have computed (a : ℕ) : CodeComputable (side a) :=
    snd.comp (CodeComputable.iterate (step := fun _ => hop A)
      (nat_sub (nat_add (const (max i j)) fst) (const a)) (pair (const a) snd) (adjacent.comp snd))
  have side_eq (a n : ℕ) (p : Pattern) (h : a ≤ height n) :
      side a (n,p) = (A.arrow (homOfLE h)).mapTerm p := by
    have e : ∀ b : ℕ, a + b = height n →
        ((hop A)^[b] (a,p)).2 = (A.arrow (homOfLE h)).mapTerm p := by
      intro b t
      rw [hop_iterates]
      have r : homOfLE (Nat.le_add_right a b) ≫ eqToHom t = homOfLE h := Subsingleton.elim _ _
      rw [← r, A.compose]
      have pass {u v : ℕ} (same : u = v) (q : Pattern) :
          (A.arrow (eqToHom same)).mapTerm q = q := by
        subst v
        exact A.identity _ _
      exact (pass t _).symm
    exact e _ (Nat.add_sub_of_le h)
  refine (option_some (pair (nat_add (const (max i j)) fst)
    (pair ((computed i).comp (pair fst (fst.comp snd)))
          ((computed j).comp (pair fst (snd.comp snd)))))).of_eq ?_
  rintro ⟨n,x,y⟩
  have hi : i ≤ height n := by unfold height; omega
  have hj : j ≤ height n := by unfold height; omega
  change some (height n,side i (n,x),side j (n,y)) = _
  rw [side_eq _ _ _ hi,side_eq _ _ _ hj]
  unfold request sequenceProbes Control.FilteredEvaluationSearch.naturalStages
  rw [dite_eq_left ⟨hi,hj⟩]
  rfl

#print axioms prepare_sequence

theorem chain (focus : ℕ → ℕ → Bool) (i j : ℕ) (adjacent : CodeComputable (hop A))
    (fire : EnumerableOnCodes (Contraction A)) (eqv : EnumerableOnCodes (Conversion A)) :
    EnumerableOnCodes (Valid A (sequenceProbes i j)) ∧
    EnumerableOnCodes (fun x y =>
      Reduction (programs A focus).F (runAt A focus i x) (runAt A focus j y)) :=
  uniform A _ focus (sequenceProbes_cofinal i j) (prepare_sequence A adjacent i j) fire eqv

#print axioms chain

namespace Facts

open ScopedSearch.Parameter (accept language answer packet oracle packet_computable)

/-- A finite table at each stage. The current contents determine
the answers, and previously listed facts remain available. -/
structure Tables where
  rows : ℕ → List Pattern
  extendsAt : ∀ {i j : ℕ}, i ≤ j → rows i ⊆ rows j

variable (T : Tables)

def table (n : ℕ) := accept (fun x => (T.rows n).contains x)

def stage (n : ℕ) : Stage := ⟨language,table T n,.presentation⟩

theorem eq {n : ℕ} {a b : Pattern} : (stage T n).source.Equiv a b ↔ a = b := by
  change (equivalentSetoid (table T n) language).r a b ↔ _
  rw [equivalentSetoid_structural _ _ rfl]
  exact equivalent_iff_eq_of_isEquationFree (language := language) rfl

theorem edge {n : ℕ} {a b : Pattern} :
    (stage T n).source.Step a b ↔ a ∈ T.rows n ∧ b = answer := by
  constructor
  · rintro ⟨x,y,before,step,after⟩
    obtain rfl := (eq T (n := n)).mp before
    obtain rfl := (eq T (n := n)).mp after
    simpa using (ScopedSearch.Parameter.steps (fun x => (T.rows n).contains x) _ _).mp step
  · intro h
    exact ⟨a,b,(eq T).mpr rfl,(ScopedSearch.Parameter.steps
      (fun x => (T.rows n).contains x) a b).mpr (by simpa using h),(eq T).mpr rfl⟩

def growth : FilteredExecution.Diagram ℕ where
  stage := stage T
  arrow {i j} f := {
    mapTerm := fun x => x
    mapEquiv := fun h => (eq T).mpr ((eq T).mp h)
    mapStep := by
      intro x y st
      obtain ⟨mem,goal⟩ := (edge T).mp st
      exact GSLT.closure_step_of_step ((edge T).mpr ⟨T.extendsAt (leOfHom f) mem,goal⟩) }
  identity _ _ := rfl
  compose _ _ _ := rfl

theorem local_access (n : ℕ) : CodeComputable₂ (table T n).tuples :=
  SchematicEnumeration.accept_tuples_computable _
    (list_contains patternCode_injective' (const (T.rows n)) CodeComputable.id)

theorem advance : CodeComputable (hop (growth T)) :=
  pair (nat_add fst (const 1)) snd

variable (focus : ℕ → ℕ → Bool)

theorem reachable (a b : Pattern) :
    Reduction (programs (growth T) focus).F
      (runAt (growth T) focus 0 a) (runAt (growth T) focus 0 b) ↔
      a = b ∨ (∃ n, a ∈ T.rows n) ∧ b = answer := by
  rw [IndExecution.probes_iff]
  constructor
  · rintro ⟨n,f,g,run⟩
    have observed := ((stage T n).run_iff (focus n) a b).mp run
    obtain ⟨y,path,same⟩ := observed
    have final := (eq T (n := n)).mp same
    subst b
    refine GSLT.MultiStep.rec (S := (stage T n).source)
      (motive := fun start stop _ => start = stop ∨ (∃ n, start ∈ T.rows n) ∧ stop = answer)
      (fun _ => .inl rfl) ?_ path
    intro start mid stop first _ ih
    obtain ⟨mem,atEnd⟩ := (edge T).mp first
    exact .inr ⟨⟨n,mem⟩,ih.elim (fun h => h.symm.trans atEnd) And.right⟩
  · rintro (rfl | ⟨⟨n,mem⟩,rfl⟩)
    · exact ⟨0,𝟙 _,𝟙 _,.refl⟩
    · exact ⟨n,homOfLE (Nat.zero_le _),homOfLE (Nat.zero_le _),
        ((stage T n).run_iff _ _ _).mpr (GSLT.closure_step_of_step ((edge T).mpr ⟨mem,rfl⟩))⟩

/-- Each prefix is a finite list. No effective generation of these
prefixes is assumed. -/
noncomputable def counter : Tables where
  rows n := ((List.range n).map packet).filter oracle
  extendsAt := by
    intro i j le x member
    obtain ⟨mem,keep⟩ := List.mem_filter.mp member
    obtain ⟨k,somewhere,rfl⟩ := List.mem_map.mp mem
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k,
      List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp somewhere) le),rfl⟩,keep⟩

/-- Effective stages, computable transition maps and an enumerable
index category still do not imply an enumerable realized program. -/
theorem obstruction :
    (∀ n, CodeComputable₂ (table counter n).tuples) ∧ CodeComputable (hop (growth counter)) ∧
    ¬ EnumerableOnCodes (fun x y => Reduction (programs (growth counter) focus).F
      (runAt (growth counter) focus 0 x) (runAt (growth counter) focus 0 y)) := by
  classical
  refine ⟨local_access counter,advance counter,?_⟩
  rintro ⟨listed,recursive,matchAt⟩
  obtain ⟨track,computed,agrees⟩ := packet_computable
  have re : REPred fun c : Nat.Partrec.Code => listed (track (Encodable.encode c), code answer) :=
    Partrec.comp recursive ((computed.comp Computable.encode).pair (Computable.const _))
  apply ComputablePred.halting_problem_not_re 0
  apply re.of_eq
  intro c
  rw [show track (Encodable.encode c) = code (packet (Encodable.encode c))
    from agrees (Encodable.encode c),matchAt]
  dsimp only
  rw [reachable counter focus]
  have finite : (∃ n, packet (Encodable.encode c) ∈ counter.rows n) ↔
      oracle (packet (Encodable.encode c)) = true := by
    constructor
    · rintro ⟨n,h⟩
      exact (List.mem_filter.mp h).2
    · intro yes
      exact ⟨Encodable.encode c + 1,List.mem_filter.mpr ⟨List.mem_map_of_mem
        (List.mem_range.mpr (Nat.lt_succ_self _)),yes⟩⟩
  rw [finite]
  simp only [packet,answer,oracle,Denumerable.ofNat_encode,decide_eq_true_iff,and_true,
    reduceCtorEq,false_or]
  rfl

#print axioms reachable
#print axioms obstruction

theorem computed_tables (lists : CodeComputable T.rows) : TuplesComputable (table T) := by
  let params : ℕ × String × List Pattern → List Pattern := fun p => p.2.2
  have ps : CodeComputable params := snd.comp snd
  have element := list_getD (.bvar 0) ps (const 0)
  refine (CodeComputable.ite (nat_eq (list_length ps) (const 1))
    (CodeComputable.ite (list_contains patternCode_injective' (lists.comp fst) element)
      (list_cons (list_cons element list_nil) list_nil) (const []))
    (const [])).of_eq ?_
  rintro ⟨index,name,items⟩
  rcases items with _ | ⟨first,_ | ⟨second,rest⟩⟩ <;> simp [params,table,accept]

/-- Uniform access to the growing lists yields one program recognizing
the compiled relation between any given stages. -/
theorem effective (lists : CodeComputable T.rows) (i j : ℕ) :
    EnumerableOnCodes (Valid (growth T) (sequenceProbes i j)) ∧
    EnumerableOnCodes (fun x y => Reduction (programs (growth T) focus).F
      (runAt (growth T) focus i x) (runAt (growth T) focus j y)) := by
  have main := catalogue_iff (growth T) _ focus (sequenceProbes_cofinal i j)
    (prepare_sequence _ (advance T) i j) (computed_tables T lists) language []
    (const 0) (fun _ => rfl) (fun _ => rfl)
  exact ⟨main.1,main.2.1⟩

open Nat.Partrec (Code)

/-- Run a partial recursive program on each input below the stage
index for that many steps. Only observed successes enter the table. -/
def positives (c : Code) : Tables where
  rows n := ((List.range n).filter fun m => (c.evaln n m).isSome).map packet
  extendsAt := by
    intro i j le x member
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp member
    obtain ⟨less,seen⟩ := List.mem_filter.mp mem
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp seen
    exact List.mem_map.mpr ⟨m,List.mem_filter.mpr
      ⟨List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp less) le),
        Option.isSome_iff_exists.mpr ⟨v,Code.evaln_mono le hv⟩⟩,rfl⟩

theorem positives_computable (c : Code) : CodeComputable (positives c).rows :=
  list_map (image := fun _ n => packet n)
    (list_filter (test := fun n m => (c.evaln n m).isSome) (list_range CodeComputable.id)
      (of_computable_test₂ ((Primrec.option_isSome.comp
        (Code.primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair Primrec.snd))).to_comp)))
    (packet_computable.comp snd)

theorem appears (c : Code) (m : ℕ) :
    (∃ n, packet m ∈ (positives c).rows n) ↔ (c.eval m).Dom := by
  constructor
  · rintro ⟨n,here⟩
    obtain ⟨i,mem,e⟩ := List.mem_map.mp here
    obtain rfl : i = m := Nat.succ.inj (Pattern.multiLambda.inj e).1
    obtain ⟨v,seen⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp mem).2
    exact (Code.evaln_sound (x := v) seen).1
  · intro yes
    obtain ⟨v,done⟩ := Part.dom_iff_mem.mp yes
    obtain ⟨n,h⟩ := Code.evaln_complete.mp done
    exact ⟨max (m+1) n,List.mem_map.mpr ⟨m,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),Option.isSome_iff_exists.mpr ⟨v,Code.evaln_mono
        (le_max_right _ _) h⟩⟩,rfl⟩⟩

/-- Even one fixed public rule, on a sequence of finite growing fact
tables, realizes exactly the recursively enumerable predicates on
numerals when table generation is effective. -/
theorem expressive (R : ℕ → Prop) :
    REPred R ↔ ∃ U : Tables, CodeComputable U.rows ∧ ∀ m,
      Reduction (programs (growth U) focus).F
        (runAt (growth U) focus 0 (packet m)) (runAt (growth U) focus 0 answer) ↔ R m := by
  constructor
  · intro re
    obtain ⟨c,runs⟩ := Code.exists_code.mp re
    refine ⟨positives c,positives_computable c,fun m => ?_⟩
    rw [reachable,appears,runs]
    simp [packet,answer,Part.assert]
  · rintro ⟨U,lists,rep⟩
    obtain ⟨q,hq,agrees⟩ := (effective U focus lists 0 0).2
    obtain ⟨t,ht,tracks⟩ := packet_computable
    have result : REPred fun m => q (t m,code answer) :=
      Partrec.comp hq (ht.pair (Computable.const _))
    apply result.of_eq
    intro m
    rw [show t m = code (packet m) from tracks m]
    exact (agrees (packet m) answer).trans (rep m)

#print axioms effective
#print axioms expressive

end Facts

end Chain

end Diagrams

end Mettapedia.GSLT.Compilation.Correctness.CodedWalks
