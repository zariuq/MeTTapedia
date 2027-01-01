module

public import Mettapedia.OSLF.MeTTaIL.LinearCongruence

/-!
# Relational premises at the root

An assigned argument of a query is read at its binding site. The scoped
reader accepts a reply that repeats that argument up to a change of
binder labels. A provider returning the assigned argument as supplied
therefore gives the same answer with either reader. Returned values can
contain arbitrary binders and need no prior spelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.RootQueries

open Syntax Match Substitution Engine LinearCongruence

/-- Only fields present in both tuples can be compared. -/
def Preserves (i j : Inputs) (asked answered : List Pattern) : Prop :=
  ∀ a b, (a,b) ∈ asked.zip answered → i.equality b a → j.equality b a

/-- Scope-independent services can echo every supplied input, or
return values of a sort with unique representatives at those positions. -/
def Echoes (env : RelationEnv) : Prop :=
  ∀ rel asked answered, answered ∈ env.tuples rel asked → Preserves .schematic .literal asked answered

theorem literal_preserves (asked answered : List Pattern) : Preserves .literal .schematic asked answered :=
  fun _ _ _ => Match.alphaExtends _ _

theorem identical (i j : Inputs) (a : Pattern) : i.equality a a → j.equality a a := by
  cases j <;> simp [Inputs.equality,Frame.agrees]

theorem output (x : String) (term : Pattern) :
    Inputs.schematic.equality term (.fvar x) → Inputs.literal.equality term (.fvar x) := by
  cases term <;> simp [Inputs.equality, Frame.agrees, Pattern.eraseBinderMetadata]

def Columns (args : List Pattern) : Bool :=
  args.all (fun | .fvar _ => true | _ => false) && decide (Pattern.freeFvarNamesList args).Nodup

def accepts : Premise → Bool
  | .relationQuery name args => name != "eq" && Columns args
  | _ => false

def checkedRule (r : RewriteRule) : Bool :=
  r.bindings.isNone && leftByCapture r && decide r.left.freeFvarNames.Nodup &&
    binderFree (captureSites r) && r.premises.all accepts

def checked (l : LanguageDef.Source) := l.rewrites.all checkedRule

def frame (sites : Pattern) : Frame := ⟨sites,none,0⟩

variable {sites : Pattern} {i j : Inputs} {bs : Bindings}

/-- The request for a root parameter uses the actual capture. -/
theorem send (root : binderFree sites) (bs : Bindings) (port : Nat) (x : String) (v : Pattern) :
    ((frame sites).sending bs port x [] 0).act v = some v := by
  cases h : captureDepth x 0 sites with
  | none => simp [frame, Frame.sending, Frame.resolveUse, Frame.forward, atUse,h,Passage.act]
  | some n =>
    cases captureDepth_of_binderFree x 0 sites root n h
    simp [frame, Frame.sending, Frame.resolveUse, Frame.forward, atUse,h,Passage.act,moveBVars,liftBVars_zero]

theorem request (root : binderFree sites) (bs : Bindings) (port : Nat) (xs : List String) :
    (frame sites).offer bs port (xs.map .fvar) =
      some ((xs.map Pattern.fvar).map (applyBindings bs)) := by
  induction xs generalizing port with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, Frame.offer, ih, List.map_cons]
    simp only [frame, Frame.instantiate, applyBindings]
    cases h : bs.find? (·.1 == x) with
    | none => rfl
    | some y =>
      cases y
      simp only [show (⟨sites,none,0⟩ : Frame) = frame sites from rfl,send root]
      rfl

def field (i : Inputs) (bs : Bindings) (x : String) (v : Pattern) : List Bindings :=
  match bs.lookup x with
  | none => [[(x,v)]]
  | some held => if i.equality v held then [[]] else []

theorem receive (root : binderFree sites) (bs : Bindings) (port : Nat) (x : String) (v : Pattern) :
    (frame sites).receive bs port (.fvar x) v = field .schematic bs x v := by
  simp only [Frame.receive,field,show (frame sites).depth = 0 from rfl]
  cases h : bs.lookup x with
  | some t => simp only [send root, Inputs.equality, Option.any_some]; rfl
  | none =>
    have zero : (captureDepth x 0 sites).getD 0 = 0 := by
      cases hd : captureDepth x 0 sites with
      | none => rfl
      | some n => exact captureDepth_of_binderFree x 0 sites root n hd
    simp [frame,Frame.readback,matchPatternReading,readBinding,Frame.backward,atUse,
      zero, Passage.act,moveBVars,liftBVars_zero]

def fields (i : Inputs) (bs : Bindings) : List String → List Pattern → List Bindings
  | [], [] => [[]]
  | x :: xs, t :: ts => (field i bs x t).flatMap fun first =>
      match mergeBindings bs first with
      | none => []
      | some extended => (fields i extended xs ts).filterMap (mergeBindings first)
  | _, _ => []
termination_by xs _ => xs.length

theorem fields_literal (xs : List String) (ts : List Pattern) (bs : Bindings) :
    fields .literal bs xs ts = matchRelationArgs bs (xs.map .fvar) ts := by
  induction xs generalizing bs ts with
  | nil => cases ts <;> simp [fields,matchRelationArgs]
  | cons x xs ih =>
    cases ts with
    | nil => simp [fields,matchRelationArgs]
    | cons t ts =>
      have h : field .literal bs x t = matchRelationArgument bs (.fvar x) t := by
        simp only [field,matchRelationArgument,Inputs.equality]
        cases bs.lookup x with
        | none => rfl
        | some a =>
          by_cases h : a = t
          · subst a; simp
          · simp [h, Ne.symm h]
      rw [fields,List.map_cons,matchRelationArgs,h]
      simp only [ih]
      rfl

theorem accepts_fields (root : binderFree sites) (xs : List String) (ts : List Pattern) (bs : Bindings)
    (mode : Inputs) :
    Guard.accept (mode.scope (frame sites)) bs (xs.map .fvar) ts = fields mode bs xs ts := by
  cases mode with
  | literal => exact (fields_literal ..).symm
  | schematic =>
    suffices ∀ port, (frame sites).readFields bs port (xs.map .fvar) ts = fields .schematic bs xs ts from this 0
    intro port
    induction xs generalizing ts bs port with
    | nil => cases ts <;> simp [Frame.readFields,fields]
    | cons x xs ih =>
      cases ts with
      | nil => simp [Frame.readFields,fields]
      | cons t ts =>
        rw [List.map_cons, Frame.readFields, fields,receive root]
        simp only [ih]
        rfl

abbrev ask (bs : Bindings) (xs : List String) : List Pattern :=
  (xs.map Pattern.fvar).map (applyBindings bs)

theorem supplies {xs : List String} {x : String} (fresh : x ∉ xs)
    (v : Pattern) (bs : Bindings) :
    ask ((x,v)::bs) xs = ask bs xs := by
  apply List.map_congr_left
  intro p h
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp h
  have ne : x ≠ y := by rintro rfl; contradiction
  simp [applyBindings,ne]

theorem fields_mono {xs : List String} {ts : List Pattern} (distinct : xs.Nodup)
    (agrees : Preserves i j (ask bs xs) ts) :
    fields i bs xs ts ⊆ fields j bs xs ts := by
  induction xs generalizing bs ts with
  | nil => cases ts <;> simp [fields]
  | cons x xs ih =>
    cases ts with
    | nil => simp [fields]
    | cons t ts =>
      obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
      have tail : Preserves i j (ask bs xs) ts :=
        fun _ _ m => agrees _ _ (List.mem_cons_of_mem _ m)
      rw [fields, fields]
      cases find : bs.find? (·.1 == x) with
      | none =>
        have same : Preserves i j (ask ((x,t)::bs) xs) ts := by rwa [supplies fresh]
        have added : mergeBindings bs [(x,t)] = some ((x,t)::bs) := by
          simp [mergeBindings,find]
        simp only [field,Bindings.lookup,find,Option.map_none,List.flatMap_cons,added,List.flatMap_nil,
          List.append_nil]
        exact List.filterMap_subset _ (ih unique same)
      | some a =>
        have agreesHead : i.equality t a.2 → j.equality t a.2 := by
          apply agrees
          simp [ask,applyBindings,find]
        have unchanged : mergeBindings bs [] = some bs := rfl
        intro out m
        simp only [field,Bindings.lookup,find,Option.map_some] at m ⊢
        split at m
        next ok =>
          rw [ite_eq_left (agreesHead ok)]
          simp only [List.flatMap_cons,unchanged,List.flatMap_nil,List.append_nil] at m ⊢
          exact List.filterMap_subset _ (ih unique tail) m
        next => cases m

theorem free_fields (xs : List String) : Pattern.freeFvarNamesList (xs.map .fvar) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,Pattern.freeFvarNamesList,Pattern.freeFvarNames,ih]
    rfl

theorem columns {args : List Pattern} (ok : Columns args) :
    ∃ xs : List String, args = xs.map .fvar ∧ xs.Nodup := by
  obtain ⟨all,unique⟩ := Bool.and_eq_true_iff.mp ok
  have shape : ∃ xs : List String, args = xs.map .fvar := by
    clear ok unique
    induction args with
    | nil => exact ⟨[],rfl⟩
    | cons p ps ih =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
      obtain ⟨xs,rfl⟩ := ih tail
      cases p <;> try contradiction
      exact ⟨_ :: xs,rfl⟩
  obtain ⟨xs,rfl⟩ := shape
  exact ⟨xs,rfl, by simpa only [free_fields,decide_eq_true_eq] using unique⟩

def Provider (i j : Inputs) (env : RelationEnv) :=
  ∀ rel asked answered, answered ∈ env.tuples rel asked → Preserves i j asked answered

variable {env : RelationEnv} {l : LanguageDef.Source}

theorem provide {n : String} {xs : List String} {o : Inputs}
    (root : binderFree sites) (ne : n ≠ "eq") :
    Guard.provided (o.scope (frame sites)) env l bs n (xs.map .fvar) =
        env.tuples n (ask bs xs) := by
    have offer : Guard.offer (o.scope (frame sites)) bs (xs.map .fvar) = some (ask bs xs) := by
      cases o
      · rfl
      · exact request root ..
    have empty : builtinRelationTuples l n (ask bs xs) = [] := by
      rw [builtinRelationTuples]
      intro _ _ eq _
      exact ne eq
    simp only [Guard.provided,offer,empty,List.nil_append]

theorem compare_at {n : String} {xs : List String}
    (root : binderFree sites) (ne : n ≠ "eq") (uniq : xs.Nodup)
    (law : ∀ t ∈ env.tuples n (ask bs xs), Preserves i j (ask bs xs) t) :
    Guard.observe (i.scope (frame sites)) env l bs (.relationQuery n (xs.map .fvar)) ⊆
      Guard.observe (j.scope (frame sites)) env l bs (.relationQuery n (xs.map .fvar)) := by
  rw [Guard.read_query,Guard.read_query,Guard.query,Guard.query,provide root ne,provide root ne]
  intro out m
  obtain ⟨tuple,mem,selected⟩ := List.mem_flatMap.mp m
  refine List.mem_flatMap.mpr ⟨tuple,mem,?_⟩
  rw [accepts_fields root] at selected ⊢
  exact List.filterMap_subset _ (fields_mono uniq (law _ mem)) selected

theorem Preserves.copy {request answer : List Pattern} {x : Pattern}
    (tail : Preserves i j request answer) :
    Preserves i j (x::request) (x::answer) := by
  intro a b mem
  rcases List.mem_cons.mp mem with eq | later
  · cases eq; exact identical i j x
  · exact tail _ _ later

theorem Preserves.output {name : String} {value : Pattern} :
    Preserves i j [.fvar name] [value] := by
  intro a b mem
  obtain ⟨rfl,rfl⟩ : a = .fvar name ∧ b = value := by simpa using mem
  cases i <;> cases j
  · exact id
  · exact Match.alphaExtends _ _
  · exact RootQueries.output _ _
  · exact id

theorem Echoes.empty : Echoes RelationEnv.empty := fun _ _ _ m => by cases m

theorem compare_query {p : Premise} (root : binderFree sites)
    (query : accepts p) (law : Provider i j env) :
    Guard.observe (i.scope (frame sites)) env l bs p ⊆ Guard.observe (j.scope (frame sites)) env l bs p := by
  cases p <;> simp only [accepts] at query <;> try contradiction
  rename_i n args
  obtain ⟨ne,valid⟩ := Bool.and_eq_true_iff.mp query
  obtain ⟨xs,rfl,uniq⟩ := columns valid
  exact compare_at root (bne_iff_ne.mp ne) uniq (law _ _)

#print axioms compare_query

theorem sites_of_inputs {P : Premise → Bool} (only : ∀ p, P p → Inputs.inputSites p = [])
    {r : RewriteRule} (raw : r.bindings = none)
    (queries : r.premises.all P) (mode : Inputs) :
    mode.sites r = captureSites r := by
  cases mode with
  | literal => rfl
  | schematic =>
    have same : ∀ ps : List Premise, ps.all P → ∀ init : List Pattern,
        ps.foldl (fun seen p => seen ++ Inputs.inputSites p ++ premiseSites seen p) init =
        ps.foldl (fun seen p => seen ++ premiseSites seen p) init := by
      intro ps
      induction ps with
      | nil => intros; rfl
      | cons p ps ih =>
        intro all init
        obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
        have empty := only p head
        simp only [List.foldl_cons,empty,List.append_nil,ih tail]
    simp only [Inputs.sites,Inputs.sitesOf,dependencySites,raw,same _ queries,ite_self]
    rfl

theorem start_of_inputs {P : Premise → Bool} (only : ∀ p, P p → Inputs.inputSites p = [])
    {r : RewriteRule} (raw : r.bindings = none)
    (queries : r.premises.all P) (mode : Inputs) :
    mode.start r = frame (captureSites r) := by
  cases mode with
  | literal => rfl
  | schematic => simp [frame,Inputs.start,Address.start,raw,sites_of_inputs only raw queries]

theorem no_requests (p : Premise) (ok : accepts p) : Inputs.inputSites p = [] := by
  cases p <;> first | rfl | cases ok

theorem same_sites {r : RewriteRule} (raw : r.bindings = none)
    (queries : r.premises.all accepts) (mode : Inputs) :
    mode.sites r = captureSites r := sites_of_inputs no_requests raw queries mode

theorem start {r : RewriteRule} (raw : r.bindings = none)
    (queries : r.premises.all accepts) (mode : Inputs) :
    mode.start r = frame (captureSites r) := start_of_inputs no_requests raw queries mode

theorem premises {ps : List Premise} {ws : List Witness} {out : Bindings}
    (root : binderFree sites) (all : ps.all accepts) (law : Provider i j env)
    (ok : i.PremisesValid env l (frame sites) bs ps ws out) :
    j.PremisesValid env l (frame sites) bs ps ws out := by
  induction ps generalizing bs ws with
  | nil => cases ok; exact .nil _
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
    cases ok with
    | cons h more =>
      have next (m : Inputs) : m.next (frame sites) = frame sites := by cases m <;> rfl
      rw [next] at more
      refine .cons ?_ (by rw [next]; exact ih tail more)
      cases h with
      | base kind member => exact .base kind (compare_query root head law member)
      | step ends =>
        cases p <;> first | cases head | cases ends
      | forAll => cases head

theorem localAgreement {r : RewriteRule} (check : checkedRule r) (s : Pattern)
    (law : Provider i j env) : LocalAgreement env l r s i j := by
  simp only [checkedRule,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨raw,plain⟩,linear⟩,root⟩,qs⟩ := check
  intro initial final ws hit ps
  have eq := MatchedOccurrences.identical (s := s) (r := r) (.inr plain) (.inr linear)
  rw [eq] at hit
  rw [start raw qs] at ps
  refine ⟨by rwa [eq],by rw [start raw qs]; exact premises root qs law ps,?_⟩
  have common (m : Inputs) :
      ruleReduct? r final m = applyBindingsMoved? (captureSites r) final 0 r.right := by
    cases m <;> simp [ruleReduct?,raw,same_sites raw qs]
  exact (common i).trans (common j).symm

theorem single {r : RewriteRule} {s : Pattern} {n : String} {xs : List String}
    (check : checkedRule r)
    (one : r.premises = [.relationQuery n (xs.map .fvar)])
    (law : ∀ bs ∈ matchRule r s, ∀ t ∈ env.tuples n (ask bs xs), Preserves i j (ask bs xs) t) :
    LocalAgreement env l r s i j := by
  simp only [checkedRule,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨raw,plain⟩,linear⟩,root⟩,qs⟩ := check
  have shape := qs
  simp only [one,List.all_cons,List.all_nil,accepts,Columns,free_fields,
    Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at shape
  intro initial final ws hit ps
  have eq := MatchedOccurrences.identical (s := s) (r := r) (.inr plain) (.inr linear)
  rw [eq] at hit
  rw [start raw qs,one] at ps
  refine ⟨by rwa [eq],?_,?_⟩
  · rw [start raw qs,one]
    cases ps with
    | cons h tail =>
      cases tail
      cases h with
      | base kind ok => exact .cons (.base kind (compare_at root shape.1.1 shape.1.2.2 (law _ hit) ok)) (.nil _)
      | step ends => cases ends
  · cases i <;> cases j <;> simp [ruleReduct?,raw,same_sites raw qs]

theorem transfer {a b : Pattern} {w : Witness} (ok : checked l) (law : Provider i j env)
    (step : i.StepValid env l a w b) : j.StepValid env l a w b := by
  cases step with
  | rule found hit ps reduce =>
    obtain ⟨next,valid,eq⟩ := localAgreement (l := l)
      (List.all_eq_true.mp ok _ (List.mem_of_getElem? found)) _ law hit ps
    exact .rule found next valid (eq.symm.trans reduce)

theorem included {a b : Pattern} {w : Witness} (ok : checked l)
    (step : Fixed.StepValid env l a w b) : StepValid env l a w b :=
  transfer ok (fun _ _ _ _ => literal_preserves _ _) step

theorem witness_iff {a b : Pattern} {w : Witness} (ok : checked l) (echo : Echoes env) :
    Fixed.StepValid env l a w b ↔ StepValid env l a w b :=
  ⟨included ok,transfer ok echo⟩

#print axioms included
#print axioms witness_iff

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.RootQueries

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax LinearCongruence

/-- Agreement checked separately at the selected source of each rule.
Neither the verdict nor an answer of the full search is an input. -/
def LocalReading (env : Engine.RelationEnv) (l : LanguageDef.Source) (subject : Pattern) : Prop :=
  ∀ r ∈ l.rewrites, ∀ i j, LocalAgreement env l r subject i j

theorem LocalReading.transfer {env : Engine.RelationEnv} {l : LanguageDef.Source} {s t : Pattern}
    {i j : Inputs} {w : Witness} (ok : LocalReading env l s)
    (step : i.StepValid env l s w t) : j.StepValid env l s w t := by
  cases step with
  | rule found hit ps reduce =>
    obtain ⟨next,valid,eq⟩ := ok _ (List.mem_of_getElem? found) i j hit ps
    exact .rule found next valid (eq.symm.trans reduce)

theorem LocalReading.iff {env : Engine.RelationEnv} {l : LanguageDef.Source} {s t : Pattern}
    {w : Witness} (ok : LocalReading env l s) :
    Fixed.StepValid env l s w t ↔ StepValid env l s w t :=
  ⟨ok.transfer,ok.transfer⟩

theorem LocalReading.direct {env : Engine.RelationEnv} {l : LanguageDef.Source}
    (profile : ReferenceProfile l) (ok : MatchedOccurrences.Direct l)
    (s : Pattern) (clean : s.hasCanonicalBinderMetadata) : LocalReading env l s := by
  intro r m i j
  have plain := ruleAligned_leftByCapture (profile r m)
  obtain ⟨empty,h⟩ := ok r m
  have leaf : LinearCongruence.leaf r := by
    cases eq : r.bindings with
    | none => simp [LinearCongruence.leaf,eq]
    | some b =>
      rcases h with ⟨none,_⟩ | ⟨_,support,static⟩
      · rw [eq] at none; cases none
      · simp [LinearCongruence.leaf,eq,support,static b eq]
  have same := MatchedOccurrences.identical (s := s) (r := r) (.inr plain) (.inl clean)
  intro bs final ws hit ps
  exact leaf_agreement (s := s) (input := i) (output := j) plain empty leaf
    (by rw [same i]) (by rw [same j]) hit ps

#print axioms LocalReading.direct

theorem RootQueries.reading {env : Engine.RelationEnv} {l : LanguageDef.Source}
    (checked : RootQueries.checked l) (echo : RootQueries.Echoes env) (s : Pattern) :
    LocalReading env l s := by
  intro r m i j
  apply RootQueries.localAgreement (List.all_eq_true.mp checked r m)
  cases i <;> cases j
  · exact fun _ _ _ _ _ _ _ h => h
  · exact fun _ _ _ _ => RootQueries.literal_preserves _ _
  · exact echo
  · exact fun _ _ _ _ _ _ _ h => h

#print axioms RootQueries.reading

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
