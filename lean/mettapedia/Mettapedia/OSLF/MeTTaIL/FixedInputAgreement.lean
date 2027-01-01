module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStepExecution
public import Mettapedia.OSLF.MeTTaIL.BindingComparison
public import Mettapedia.OSLF.MeTTaIL.MatchInclusion

/-!
# When the fixed-input matcher preserves a proof

A value can be used without moving it at its original depth or when
it mentions no surrounding binders. Closure is tested at the returned
occurrence. For example, an identity abstraction is closed but the
subterm obtained by matching its body is not.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed

open Syntax Match Substitution

/-- A potential binding made by a reply. All selections of unordered
elements and their remainders are included, even on a failed branch. -/
inductive Capture : Nat → Pattern → Pattern → String → Nat → Pattern → Prop
  | here {n x v} : Capture n (.fvar x) v x n v
  | argument {n op other ps ts p t x k v} :
    p ∈ ps → t ∈ ts → Capture n p t x k v → Capture n (.apply op ps) (.apply other ts) x k v
  | under {n a b p t x k v} :
    Capture (n+1) p t x k v → Capture n (.lambda a p) (.lambda b t) x k v
  | underMany {n i j a b p t x k v} :
    Capture (n+i) p t x k v → Capture n (.multiLambda i a p) (.multiLambda j b t) x k v
  | body {n p t a b x k v} :
    Capture (n+1) p t x k v → Capture n (.subst p a) (.subst t b) x k v
  | replacement {n p t a b x k v} :
    Capture n a b x k v → Capture n (.subst p a) (.subst t b) x k v
  | element {n g h ps ts r u p t x k v} :
    p ∈ ps → t ∈ ts → Capture n p t x k v →
    Capture n (.collection g ps r) (.collection h ts u) x k v
  | rest {n g h ps ts u x vs} :
    vs ⊆ ts → Capture n (.collection g ps (some x)) (.collection h ts u) x n (.collection g vs none)

/-- The check only concerns values bound by the reply. Rigid syntax
outside those positions may contain any number of bound variables. -/
def Stable (sites : Pattern) (n : Nat) (pattern value : Pattern) : Prop :=
  ∀ x d v, Capture n pattern value x d v →
    d = (captureDepth x 0 sites).getD 0 ∨ v.isWellScopedAt 0 = true

private theorem read {sites : Pattern} {x : String} {d : Nat} {v : Pattern}
    (safe : d = (captureDepth x 0 sites).getD 0 ∨ v.isWellScopedAt 0 = true)
    (path : List Nat) : Inputs.atBinding sites x path d v = some v := by
  rcases safe with h | closed
  · subst d
    simp [Inputs.atBinding, moveBVars, liftBVars_zero]
  · unfold Inputs.atBinding moveBVars
    split
    · exact congrArg some (liftBVars_eq_self_of_isWellScopedAt closed)
    · exact lowerBVars?_eq_some_iff.mpr (liftBVars_eq_self_of_isWellScopedAt closed)

variable (sites : Pattern)

private def Members (n : Nat) (ps ts : List Pattern) : Prop :=
  ∀ p ∈ ps, ∀ t ∈ ts, Stable sites n p t

private def Rest (n : Nat) (r : Option String) (g : CollType) (ts : List Pattern) : Prop :=
  ∀ x, r = some x → ∀ vs ⊆ ts,
    n = (captureDepth x 0 sites).getD 0 ∨ (Pattern.collection g vs none).isWellScopedAt 0 = true

mutual
private theorem matched :
    ∀ (path : List Nat) (n : Nat) (p t : Pattern), Stable sites n p t →
      matchPatternReading (· == ·) (Inputs.atBinding sites) path n p t = matchPattern p t
  | path,n,.fvar x,t,ok => by
    simp only [matchPatternReading,readBinding,read (ok x n t .here),matchPattern]
    rfl
  | _,_,.bvar _,t,_ => by cases t <;> simp only [matchPatternReading, matchPattern]
  | path,n,.apply _ ps,t,ok => by
    cases t with
    | apply _ ts =>
      simp only [matchPatternReading,matchPattern]
      split
      · exact ordered path n 0 ps ts fun _ hp _ ht x d v c => ok x d v (.argument hp ht c)
      · rfl
    | _ => simp only [matchPatternReading, matchPattern]
  | path,n,.lambda _ p,t,ok => by
    cases t with
    | lambda _ t =>
      simp only [matchPatternReading, matchPattern]
      exact matched (path ++ [0]) (n+1) p t fun x d v c => ok x d v (.under c)
    | _ => simp only [matchPatternReading, matchPattern]
  | path,n,.multiLambda i _ p,t,ok => by
    cases t with
    | multiLambda _ _ t =>
      simp only [matchPatternReading,matchPattern]
      split
      · exact matched (path ++ [0]) (n+i) p t fun x d v c => ok x d v (.underMany c)
      · rfl
    | _ => simp only [matchPatternReading, matchPattern]
  | path,n,.subst p a,t,ok => by
    cases t with
    | subst t b =>
      simp only [matchPatternReading,matchPattern,mergeBindingsWith_beq,
        matched (path ++ [0]) (n+1) p t (fun x d v c => ok x d v (.body c)),
        matched (path ++ [1]) n a b (fun x d v c => ok x d v (.replacement c))]
    | _ => simp only [matchPatternReading, matchPattern]
  | path,n,.collection g ps r,t,ok => by
    cases t with
    | collection h ts u =>
      have mem : Members sites n ps ts := fun _ hp _ ht x d v c => ok x d v (.element hp ht c)
      have rest : Rest sites n r g ts := by
        intro x hr vs sub
        subst r
        exact ok x n _ (.rest sub)
      unfold matchPatternReading matchPattern
      split
      · split
        next vec =>
          have hg : g = .vec := by simpa using vec
          subst g
          cases r with
          | none => exact ordered path n 0 ps ts mem
          | some x =>
            simp only [ordered path n 0 ps (ts.take ps.length)
              (fun p hp t ht => mem p hp t (List.take_subset _ _ ht)),
              read (rest x rfl _ (List.drop_subset ps.length ts)),Option.bind_some,mergeBindingsWith_beq]
        next => exact unordered path n 0 ps r g ts mem rest
      · rfl
    | _ => simp only [matchPatternReading, matchPattern]

private theorem ordered :
    ∀ (path : List Nat) (n i : Nat) (ps ts : List Pattern), Members sites n ps ts →
      matchArgsReading (· == ·) (Inputs.atBinding sites) path n i ps ts = matchArgs ps ts
  | _,_,_,[],ts,_ => by cases ts <;> simp only [matchArgsReading,matchArgs]
  | _,_,_,_::_,[],_ => by simp only [matchArgsReading,matchArgs]
  | path,n,i,p::ps,t::ts,ok => by
    simp only [matchArgsReading,matchArgs,mergeBindingsWith_beq,
      matched (path ++ [i]) n p t (ok _ List.mem_cons_self _ List.mem_cons_self),
      ordered path n (i+1) ps ts (fun a ha b hb =>
        ok a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]

private theorem unordered :
    ∀ (path : List Nat) (n i : Nat) (ps : List Pattern) (r : Option String) (g : CollType)
      (ts : List Pattern), Members sites n ps ts → Rest sites n r g ts →
        matchBagReading (· == ·) (Inputs.atBinding sites) path n i ps r g ts = matchBag ps r g ts
  | _,_,_,[],none,_,_,_,_ => by simp only [matchBagReading,matchBag]
  | path,n,i,[],some x,g,ts,_,ok => by
    simp only [matchBagReading,readBinding,read (ok x rfl ts (fun _ m => m)),matchBag]
    rfl
  | path,n,i,p::ps,r,g,ts,mem,rest => by
    rw [matchBagReading,matchBag,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨t,j⟩ h
    have inside : t ∈ ts := by
      obtain ⟨_,_,eq⟩ := List.mem_zipIdx h
      rw [eq]
      exact List.getElem_mem _
    simp only [matched (path ++ [i]) n p t (mem _ List.mem_cons_self _ inside),
      unordered path n (i+1) ps r g (ts.eraseIdx j)
        (fun a ha b hb => mem a (List.mem_cons_of_mem _ ha) b (List.mem_of_mem_eraseIdx hb))
        (fun x hr vs sub => rest x hr vs (fun _ h => List.mem_of_mem_eraseIdx (sub h))),mergeBindingsWith_beq]
end

theorem at_binding (places : Pattern) : Canonical.Preserves (Inputs.atBinding places) := by
  intro _ _ _ _ _ h moved
  exact Canonical.move h moved

theorem outputs {n p t} (ok : Stable sites n p t) (h : t.hasCanonicalBinderMetadata)
    (entered : Option Bindings) :
    Inputs.schematic.outputs ⟨sites,none,0⟩ n p t entered = matchPattern p t :=
  (Canonical.matching (at_binding sites) [] n p t h).agree.trans (matched sites [] n p t ok)

/-- A declaration in the fixed comparison domain reads the capture
itself. An implicit capture may also lower it under more binders. -/
def Simple (r : RewriteRule) :=
  (r.bindings = none ∧ keepsCaptures r.left r.left = true) ∨ leftByCapture r

/-- All repeats in this fragment are at or below their binding site.
The old matcher can lower them without ever needing to lift. -/
theorem kept {r : RewriteRule} (raw : r.bindings = none) (down : keepsCaptures r.left r.left)
    (t : Pattern) :
    Inputs.schematic.matchLeft r t = matchPatternReading Frame.agrees (ruleReading r) [] 0 r.left t := by
  simp only [Inputs.matchLeft, Inputs.leftValue, raw, Inputs.equality]
  apply matchPatternReading_congr _ (fun _ => 0) .right
  intro o member value
  have move := List.all_eq_true.mp down o member
  rw [ruleReading_of_undeclared raw]
  have bounded : (captureDepth o.occurrence.name 0 r.left).getD 0 ≤ o.depth := by
    cases hit : captureDepth o.occurrence.name 0 r.left with
    | none => exact Nat.zero_le _
    | some n => simpa [hit] using move
  simp only [Inputs.atBinding,moveBVars,captureReading,ite_eq_left bounded]
  split
  · have eq := Nat.le_antisymm (by assumption) bounded
    simp [eq, liftBVars_zero, lowerBVars?_zero]
  · rfl

theorem at_capture {r : RewriteRule} (plain : leftByCapture r) (t : Pattern) (mode : Inputs) :
    mode.matchLeft r t = matchPatternReading mode.equality identityReading [] 0 r.left t := by
  refine matchPatternReading_congr _ (leftCapture r) .left [] 0 r.left t ?_
  intro entry present value
  have read := ruleReading_of_leftByCapture plain entry present value
  have dep := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp plain entry present)).1
  cases mode <;> cases b : r.bindings <;> simp only [Inputs.leftValue,b] <;> try exact read
  · simp [Inputs.atBinding,dep,moveBVars,liftBVars_zero,identityReading]
  · split
    · simp [Inputs.atBinding,dep,moveBVars,liftBVars_zero,identityReading]
    · exact read

/-- Literal matches survive the more permissive test, even when the
subject retains display names and the schema is nonlinear. -/
theorem included {r : RewriteRule} (plain : leftByCapture r) (t : Pattern) :
    (matchRule r t).Sublist (Inputs.schematic.matchLeft r t) := by
  rw [← Inputs.left_literal,at_capture plain t .literal,at_capture plain t .schematic]
  exact Match.Extends.term identityReading Match.alphaExtends _ _ _ _

theorem left {t r} (simple : Simple r) (clean : Pattern.hasCanonicalBinderMetadata t) :
    Inputs.schematic.matchLeft r t = matchRule r t := by
  rcases simple with ⟨raw,down⟩ | plain
  · have use : Canonical.Preserves (ruleReading r) := by
      rw [ruleReading_of_undeclared raw]
      exact Canonical.capture _
    rw [kept raw down]
    exact (Canonical.matching use [] 0 _ t clean).agree
  · exact (at_capture plain t .schematic).trans
      ((Canonical.matching Canonical.identity [] 0 r.left t clean).agree.trans
        (at_capture plain t .literal).symm)

#print axioms outputs

/-- A direct table position can be read literally if any value
already at that position has a unique spelling in its alpha class.
For example, constructors without binders have that property. -/
inductive FixedField (a : Pattern) (bs : Bindings) : Pattern → Prop
  | slot {x} :
      (captureDepth x 0 a).getD 0 = 0 →
      (∀ v, bs.lookup x = some v → ∀ t, t.AlphaEquiv v → t = v) →
      FixedField a bs (.fvar x)
  | constant (c : String) : FixedField a bs (.apply c [])
  | index (i : Nat) : FixedField a bs (.bvar i)

/-- The next column must remain literal for each possible extension
of the assignment at the previous one. -/
inductive FixedFields (a : Pattern) : Bindings → List Pattern → Prop
  | nil {bs} : FixedFields a bs []
  | cons {bs p ps} : FixedField a bs p →
      (∀ v extra next, extra ∈ Engine.matchRelationArgument bs p v →
        mergeBindings bs extra = some next → FixedFields a next ps) →
      FixedFields a bs (p::ps)

private theorem stationary_field (bs : Bindings) (i : Nat) (arg v : Pattern)
    (ok : FixedField sites bs arg) :
    Frame.receive ⟨sites,none,0⟩ bs i arg v = Engine.matchRelationArgument bs arg v := by
  cases ok with
  | index => cases v <;> simp only [Frame.receive, Engine.matchRelationArgument,
      matchPatternReading, matchPattern]
  | constant c =>
    cases v <;> simp only [Frame.receive, Engine.matchRelationArgument, matchPatternReading, matchPattern]
    split <;> rename_i cond
    · rename_i args
      have empty : args = [] := List.length_eq_zero_iff.mp (eq_of_beq (Bool.and_eq_true_iff.mp cond).2).symm
      subst args
      simp only [matchArgsReading,matchArgs]
    · rfl
  | @slot x root unique =>
    have pass : ∀ t, (Frame.sending ⟨sites,none,0⟩ bs i x [] 0).act t = some t := by
      intro t
      cases h : captureDepth x 0 sites with
      | none => simp [Frame.sending, Frame.resolveUse, Frame.forward, atUse,h,Passage.act]
      | some n =>
        simp only [h, Option.getD_some] at root
        subst n
        simp [Frame.sending, Frame.resolveUse, Frame.forward, atUse,h,Passage.act,moveBVars,liftBVars_zero]
    simp only [Frame.receive, Engine.matchRelationArgument]
    cases h : bs.lookup x with
    | none =>
      have stable : Stable sites 0 (.fvar x) v := by
        intro y d t c
        cases c
        exact Or.inl root.symm
      have same : Frame.readback ⟨sites,none,0⟩ i 0 (.fvar x) v = matchPattern (.fvar x) v :=
        matched sites [] 0 _ _ stable
      simpa only [matchPattern] using same
    | some t =>
      have test : Frame.agrees v t = true ↔ t = v :=
        ⟨fun m => (unique t h v (Frame.agrees_iff.mp m)).symm,
          fun e => Frame.agrees_iff.mpr (by rw [e]; exact Pattern.alphaSetoid.refl _)⟩
      simp only [pass,Option.any_some,test]

private theorem stationary_fields (bs : Bindings) (i : Nat) (args values : List Pattern)
    (ok : FixedFields sites bs args) :
    Frame.readFields ⟨sites,none,0⟩ bs i args values = Engine.matchRelationArgs bs args values := by
  induction ok generalizing i values with
  | nil => cases values <;> simp only [Frame.readFields,Engine.matchRelationArgs]
  | @cons bs p ps slot _ ih =>
    cases values <;> simp only [Frame.readFields, Engine.matchRelationArgs,
      stationary_field sites bs i p _ slot]
    rename_i v vs
    apply List.flatMap_congr
    intro first had
    cases joined : mergeBindings bs first with
    | none => rfl
    | some next => simp only [ih v first next had joined (i+1) vs]

/-- A fixed-input guard offers the same operands only when those
operands stay put. The field check also protects repeated names. -/
inductive Stationary (a : Pattern) (bs : Bindings) : Premise → Prop
  | fresh {c : FreshnessCondition} :
      (∀ value, bs.lookup c.varName = some value → ∃ x, value = .fvar x) →
      (∀ x ∈ c.term.freeFvarNames, (captureDepth x 0 a).getD 0 = 0) →
      Frame.instantiate ⟨a,none,0⟩ 0 bs [] 0 c.term = some (applyBindings bs c.term) →
      Stationary a bs (.freshness c)
  | query {name : String} {args : List Pattern} :
      Frame.offer ⟨a,none,0⟩ bs 0 args = some (args.map (applyBindings bs)) →
      FixedFields a bs args →
      Stationary a bs (.relationQuery name args)

theorem Stationary.guard {a bs p} (ok : Stationary a bs p) (env : Engine.RelationEnv)
    (l : LanguageDef.Source) : Guard.observe (some ⟨a,none,0⟩) env l bs p =
      Guard.observe none env l bs p := by
  cases ok with
  | @fresh c name closed same =>
    have zero : Guard.Support.capture a c.term.freeFvarNames = 0 :=
      Nat.eq_zero_of_le_zero (Guard.Support.capture_le.mpr fun x h => Nat.le_of_eq (closed x h))
    simp only [Guard.read_fresh, Guard.fresh, Guard.subject, Guard.Support.prepare, zero,
      Nat.sub_self, Guard.Support.read, same,Guard.nameAt,Engine.resolveFreshVarName]
    cases h : bs.lookup c.varName with
    | none => rfl
    | some t =>
      obtain ⟨x,rfl⟩ := name t h
      have free (d : Nat) : moveBVars d 0 (.fvar x) = some (.fvar x) := by
        unfold moveBVars
        split <;> rfl
      simp only [free,Option.map_some]
  | query same safe =>
    simp only [Guard.read_query, Guard.query, Guard.provided, Guard.offer, same,
      Guard.accept, stationary_fields a _ _ _ _ safe]

/-- Listing several representatives of a relation answer changes no
guard operands. Stationarity applies to every tuple in the listing. -/
theorem Stationary.query_presented {a bs n args}
    (ok : Stationary a bs (.relationQuery n args)) (env : Engine.RelationEnv)
    (l : LanguageDef.Source) (present : Pattern → List Pattern) :
    presentedQueryStep present env l bs n args (some ⟨a, none, 0⟩) =
      presentedQueryStep present env l bs n args none := by
  cases ok with
  | query same safe =>
    simp only [presentedQueryStep, Guard.provided, Guard.offer, same,
      Guard.accept, stationary_fields a _ _ _ _ safe]

/-- The order of capture sites may differ when a request repeats an
already supplied name. Its depth must be the same in both telescopes. -/
def SameDepths (s a : Pattern) := ∀ x, captureDepth x 0 s = captureDepth x 0 a

variable {s a : Pattern}

theorem SameDepths.instantiate (same : SameDepths s a) (bs : Bindings) (n : Nat) (p : Pattern) :
    applyBindingsMoved? s bs n p = applyBindingsMoved? a bs n p :=
  applyBindingsMoved?_congr [] n p fun _ _ => ⟨same _,rfl⟩

theorem SameDepths.call (same : SameDepths s a) (p : Premise) :
    stepDepth s p = stepDepth a p := by
  have one (q : Pattern) : inPlaceDepth s q = inPlaceDepth a q := by
    cases q <;> simp [inPlaceDepth, same _]
  cases p <;> simp [stepDepth,one]

open DeclaredInstantiation in
private theorem declared {r : RewriteRule} {decl : RuleBindingSpec}
    (same : SameDepths s a) (bs : Bindings) :
    declaredReduct? r decl s (support s bs) bs = declaredReduct? r decl a (support a bs) bs := by
  have h : support s bs = support a bs := by simp only [support,same _]
  have equal (d : Nat) : assignment r decl s d bs = assignment r decl a d bs := by
    clear h
    induction bs with
    | nil => rfl
    | cons entry rest ih =>
      cases entry
      simp only [assignment, contextualValue?, same _, ih]
  simp only [declaredReduct?, h, equal]

/-- A fixed substitution can emit an assigned variable directly if the
result has no operands computed from other values, and every occurrence
that the capture convention uses has a binding. -/
def CompleteRight (r : RewriteRule) (bs : Bindings) : Prop :=
  ∀ spec, r.bindings = some spec → computedResult r spec = false ∧
    (readsByCapture r = true → CoverRight r bs)

theorem reduct {r : RewriteRule} {bs : Bindings}
    (same : SameDepths (captureSites r) (Inputs.schematic.sites r)) (full : CompleteRight r bs) :
    ruleReduct? r bs .literal = ruleReduct? r bs .schematic := by
  cases h : r.bindings with
  | none =>
    simp only [ruleReduct?,h]
    exact same.instantiate bs 0 r.right
  | some spec =>
    simp only [ruleReduct?,h,(full spec h).1,Bool.false_eq_true,ite_false,
      ← declared (r := r) (decl := spec) same bs]
    split
    · next reads => exact (declaredReduct?_of_readsByCapture h reads ((full _ h).2 reads)).symm
    · rfl

theorem supplied {bs : Bindings} {q : Pattern} (filled : Inputs.missing bs q = [])
    (result : Bindings) : Inputs.schematic.enter? bs q result = some bs := by
  rw [Inputs.enter?, filled]
  rfl

/-! Syntactic conditions on the witness, independent of whether the
language proves it. A premise first introducing a name in its request
or crossing a binder with an open response must use the scoped check. -/
mutual
inductive Aligned (l : LanguageDef.Source) : Witness → Prop
  | rule {i r initial ws final} : l.rewrites[i]? = some r →
      Address.start r = none → Simple r →
      SameDepths (captureSites r) (Inputs.schematic.sites r) →
      AlignedList l (captureSites r) (Inputs.schematic.sites r) initial r.premises ws final →
      CompleteRight r final → Aligned l (.rule i initial ws)

inductive AlignedPremise (l : LanguageDef.Source) :
    Pattern → Pattern → Bindings → Premise → Witness → Bindings → Prop
  | base {s a bs p result} : Stationary a bs p → AlignedPremise l s a bs p (.base result) result
  | step {s a bs p src dst w v m result} :
      SameDepths s a → stepEndpoints p = some (src,dst) → Inputs.missing bs src = [] →
      Stable a (stepDepth a p) dst v → v.hasCanonicalBinderMetadata →
      Canonical.Values bs → Canonical.Values m →
      (∀ u, applyBindingsMoved? a bs (stepDepth a p) src = some u → u.hasCanonicalBinderMetadata) →
      Aligned l w →
      AlignedPremise l s a bs p (.premiseStep w v m result) result
  | each {s a : Pattern} {bs : Bindings} {c x p ws kind vs} :
      bs.lookup c = some (.collection kind vs none) →
      (captureDepth c 0 a).getD 0 = 0 →
      AlignedEach l (bodySites s c x) (Inputs.schematic.localSites ⟨a,none,0⟩ c x p).sites bs x p vs ws →
      AlignedPremise l s a bs (.forAll c x p) (.forAll ws) bs

inductive AlignedList (l : LanguageDef.Source) :
    Pattern → Pattern → Bindings → List Premise → List Witness → Bindings → Prop
  | nil {s a bs} : AlignedList l s a bs [] [] bs
  | cons {s a bs p w next ps ws final} :
      AlignedPremise l s a bs p w next → AlignedList l s a next ps ws final →
      AlignedList l s a bs (p::ps) (w::ws) final

inductive AlignedEach (l : LanguageDef.Source) :
    Pattern → Pattern → Bindings → String → Premise → List Pattern → List Witness → Prop
  | nil {s a bs x p} : AlignedEach l s a bs x p [] []
  | cons {s a bs x p v w result vs ws} :
      AlignedPremise l s a (bindParameter bs x v) p w result →
      AlignedEach l s a bs x p vs ws →
      AlignedEach l s a bs x p (v::vs) (w::ws)
end

variable {l : LanguageDef.Source} (env : Engine.RelationEnv)
def Together (left right : Option Bindings) (bs : Bindings) :=
  left = right ∧ ∀ out, right = some out → out = bs

mutual
theorem check {w : Witness} (ok : Aligned l w) (t : Pattern) (clean : t.hasCanonicalBinderMetadata) :
    Inputs.literal.checkStep env l t w = Inputs.schematic.checkStep env l t w := by
  cases ok with
  | @rule i r initial ws final chosen ordinary simple same conditions full =>
    obtain ⟨eq,unique⟩ := checkList conditions
    simp only [Inputs.checkStep, chosen, Inputs.start, ordinary, eq, Inputs.left_literal,left simple clean]
    cases h : Inputs.schematic.checkPremises env l ⟨Inputs.schematic.sites r,none,0⟩ initial r.premises ws with
    | none => rfl
    | some out =>
      cases unique out h
      simp only [Option.bind_some,reduct same full]
termination_by sizeOf w

private theorem checkOne {s a bs p w final} (ok : AlignedPremise l s a bs p w final) :
    Together (Inputs.literal.checkPremise env l ⟨s,none,0⟩ bs p w)
      (Inputs.schematic.checkPremise env l ⟨a,none,0⟩ bs p w) final := by
  cases ok with
  | base safe =>
    simp only [Together,Inputs.checkPremise,Inputs.scope,safe.guard]
    constructor
    · rfl
    · split <;> simp
  | @step s a bs p src dst w v m result same ends filled safe clean canon got request inner =>
    simp only [Together,Inputs.checkPremise,ends,Inputs.request?,Inputs.resolve?,Inputs.level,Option.any_none, Bool.false_eq_true,ite_false,ite_true,
      Inputs.send, show ∀ v, Inputs.literal.enter? bs src v = some bs from fun _ => rfl, supplied filled,
      Option.bind_eq_bind,Option.bind_some,same.call,same.instantiate,outputs _ safe clean]
    have consistent : Inputs.schematic.combine bs m = mergeBindings bs m := (Canonical.merge canon got).1
    cases h : applyBindingsMoved? a bs (stepDepth a p) src with
    | none => simp
    | some u =>
      simp only [check inner u (request u h),consistent]
      split <;> simp
  | @each _ _ _ c x p ws _ vs found root members =>
    have agree :
        Inputs.literal.checkForAll env l (Inputs.literal.localSites ⟨s,none,0⟩ c x p) bs x p vs ws =
        Inputs.schematic.checkForAll env l (Inputs.schematic.localSites ⟨a,none,0⟩ c x p) bs x p vs ws :=
      by simpa only [Inputs.localSites,root,max_self,ite_true,Option.map_none] using checkEach members
    simp only [Together, Inputs.checkPremise, found, agree]
    split <;> simp
termination_by sizeOf w

private theorem checkList {s a bs ps ws final} (ok : AlignedList l s a bs ps ws final) :
    Together (Inputs.literal.checkPremises env l ⟨s,none,0⟩ bs ps ws)
      (Inputs.schematic.checkPremises env l ⟨a,none,0⟩ bs ps ws) final := by
  cases ok with
  | nil => simp [Together,Inputs.checkPremises]
  | @cons _ _ bs p w mid ps ws final first later =>
    obtain ⟨eq,unique⟩ := checkOne first
    simp only [Inputs.checkPremises,eq]
    cases h : Inputs.schematic.checkPremise env l ⟨a,none,0⟩ bs p w with
    | none => simp [Together]
    | some out =>
      cases unique out h
      exact checkList later
termination_by sizeOf ws

private theorem checkEach {s a bs x p vs ws} (ok : AlignedEach l s a bs x p vs ws) :
    Inputs.literal.checkForAll env l ⟨s,none,0⟩ bs x p vs ws =
      Inputs.schematic.checkForAll env l ⟨a,none,0⟩ bs x p vs ws := by
  cases ok with
  | nil => rfl
  | cons first later =>
    simp only [Inputs.checkForAll,(checkOne first).1,checkEach later]
termination_by sizeOf ws
end

/-- Agreement concerns each individual witness, including refusals.
Neither a positive nor a negative fixed-input verdict is used outside
the comparison domain. -/
theorem valid_iff {t u : Pattern} {w : Witness} (ok : Aligned l w) (clean : t.hasCanonicalBinderMetadata) :
    Fixed.StepValid env l t w u ↔ ReferenceStep.StepValid env l t w u := by
  exact (Inputs.checkStep_eq_some_iff .literal env l w).symm.trans
    ((congrArg (· = some u) (check env ok t clean)).to_iff.trans
      (Inputs.checkStep_eq_some_iff .schematic env l w))

/-- For a witness in the fragment the bounded lister is exact as
soon as it can see all rule occurrences in that witness. -/
theorem mem_iff {t u : Pattern} {w : Witness} {n : Nat}
    (ok : Aligned l w) (clean : t.hasCanonicalBinderMetadata) (deep : w.depth ≤ n) :
    (w,u) ∈ stepsAt env l n t ↔ ReferenceStep.StepValid env l t w u :=
  ⟨fun h => (valid_iff env ok clean).mp (stepValid_of_mem_stepsAt env l h),
    fun h => mem_stepsAt_of_stepValid env l ((valid_iff env ok clean).mpr h) deep⟩

/-- At every other witness use the complete scoped replay, including
the check that proposal values in a shared request are consistent. -/
def replay (source : Pattern) (w : Witness) (shortcut : Option (PLift (Aligned l w ∧ source.hasCanonicalBinderMetadata))) : Option Pattern :=
  match shortcut with
  | none => ReferenceStep.checkStep env l source w
  | some _ => Fixed.checkStep env l source w

theorem replay_iff {t u : Pattern} (w : Witness) (shortcut : Option (PLift (Aligned l w ∧ t.hasCanonicalBinderMetadata))) :
    replay env t w shortcut = some u ↔ ReferenceStep.StepValid env l t w u := by
  cases shortcut with
  | none => exact Inputs.checkStep_eq_some_iff .schematic env l w
  | some ok => exact (Inputs.checkStep_eq_some_iff .literal env l w).trans (valid_iff env ok.down.1 ok.down.2)

#print axioms mem_iff
#print axioms replay_iff
#print axioms reduct
#print axioms check
#print axioms valid_iff

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed
