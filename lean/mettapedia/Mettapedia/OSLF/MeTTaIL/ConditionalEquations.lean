module

public import Mettapedia.GSLT.LanguageDef.EquationSemantics
public import Mettapedia.OSLF.MeTTaIL.RootReconciliation
public import Mettapedia.OSLF.MeTTaIL.MatchInclusion
public import Mettapedia.OSLF.MeTTaIL.ContextualMatching

/-!
# Finite derivations of conditional equations

An equation's conditions can use conversions proved earlier. The
strata below count nested uses of that permission. They impose no
ordering on declarations, matching choices or recursive calls.

A finite witness depends on only finitely many pairs in the relation
used at internal calls. This property includes the presentations of
provider tuples, matching a reply, and each element of a collection.
It permits taking the union of the finite strata, including when a
conversion class or the set of available terms is infinite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.EquationClosure

open Syntax Match
open DerivedContexts (OneHoleContext)
open ScopedEquationExecution (Orientation orientedRule)
open ScopedRuleMatching (Assignment matchRuleAt reduct?)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (closedRoot extendClosed DerivedInstance readsRaw)

abbrev Theory := Setoid Pattern

/-- Only positive uses of the indicated equations are needed. -/
def Supported (T : Theory) (P : Theory → Prop) : Prop :=
  ∃ pairs : List (Pattern × Pattern), (∀ p ∈ pairs, T.r p.1 p.2) ∧
    ∀ U : Theory, (∀ p ∈ pairs, U.r p.1 p.2) → P U

variable {T U : Theory} {P Q : Theory → Prop}

theorem Supported.always (h : ∀ U, P U) : Supported T P :=
  ⟨[], by simp, fun U _ => h U⟩

theorem Supported.map (h : Supported T P) (k : ∀ U, P U → Q U) : Supported T Q := by
  obtain ⟨pairs,actual,stable⟩ := h
  exact ⟨pairs,actual,fun U seen => k U (stable U seen)⟩

theorem Supported.both (p : Supported T P) (q : Supported T Q) :
    Supported T fun U => P U ∧ Q U := by
  obtain ⟨a,ma,ha⟩ := p
  obtain ⟨b,mb,hb⟩ := q
  exact ⟨a ++ b, fun x m => (List.mem_append.mp m).elim (ma x) (mb x),
    fun U seen => ⟨ha U fun x m => seen x (List.mem_append_left b m),
      hb U fun x m => seen x (List.mem_append_right a m)⟩⟩

theorem Supported.weaken (h : Supported T P) (le : ∀ a b, T.r a b → U.r a b) : P U := by
  obtain ⟨xs,given,holds⟩ := h
  exact holds U fun p m => le _ _ (given p m)

theorem one {x y : Pattern} (same : T.r x y) : Supported T (fun U => U.r x y) := by
  refine ⟨[(x,y)], ?_, fun _ h => h _ (List.mem_singleton_self _)⟩
  simpa using same

theorem tuple {xs ys : List Pattern} (h : List.Forall₂ T.r xs ys) :
    Supported T (fun U => List.Forall₂ U.r xs ys) := by
  induction h with
  | nil => exact .always fun _ => .nil
  | cons head _ tail => exact ((one head).both tail).map fun _ h => .cons h.1 h.2

variable {env : Engine.RelationEnv} {lang : LanguageDef.Source} {mode : Inputs}

mutual
theorem step_reads {s t : Pattern} (w : Witness)
    (ok : Inputs.StepValid mode env lang s w t (.equational T)) :
    Supported T fun U => Inputs.StepValid mode env lang s w t (.equational U) := by
  cases ok with
  | equationalRule present seen check write =>
    exact (conditions _ check).map fun _ hs => .equationalRule present seen hs write
termination_by sizeOf w

theorem premise_reads {sites : Frame} {initial final : Bindings} {p : Premise}
    (w : Witness) (ok : Inputs.PremiseValid mode env lang sites initial p w final (.equational T)) :
    Supported T fun U => Inputs.PremiseValid mode env lang sites initial p w final (.equational U) := by
  cases ok with
  | equationalFreshness fresh => exact .always fun _ => .equationalFreshness fresh
  | equationalQuery query =>
    obtain ⟨orig,returned,shown,same,extra,matched,merged⟩ := query
    exact (tuple same).map fun _ eq => .equationalQuery ⟨orig,returned,shown,eq,extra,matched,merged⟩
  | equationalStep ends moved before step after matched merged =>
    obtain ⟨shown,same,found⟩ := matched
    exact (((one before).both (step_reads _ step)).both ((one after).both (one same))).map
      fun _ h => .equationalStep ends moved h.1.1 h.1.2 h.2.1 ⟨shown,h.2.2,found⟩ merged
  | equationalForAll captured checks =>
    exact (members _ checks).map fun _ hs => .equationalForAll captured hs
termination_by sizeOf w

theorem conditions {sites : Frame} {initial final : Bindings} {ps : List Premise}
    (ws : List Witness) (ok : Inputs.PremisesValid mode env lang sites initial ps ws final (.equational T)) :
    Supported T fun U => Inputs.PremisesValid mode env lang sites initial ps ws final (.equational U) := by
  cases ok with
  | equationalNil => exact .always fun _ => .equationalNil _
  | equationalCons head tail =>
    exact ((premise_reads _ head).both (conditions _ tail)).map fun _ h => .equationalCons h.1 h.2
termination_by sizeOf ws

theorem members {sites : Frame} {bs : Bindings} {x : String} {p : Premise} {xs : List Pattern}
    (ws : List Witness) (ok : Inputs.ForAllValid mode env lang sites bs x p xs ws (.equational T)) :
    Supported T fun U => Inputs.ForAllValid mode env lang sites bs x p xs ws (.equational U) := by
  cases ok with
  | equationalNil => exact .always fun _ => .equationalNil
  | equationalCons head tail =>
    exact ((premise_reads _ head).both (members _ tail)).map fun _ h => .equationalCons h.1 h.2
termination_by sizeOf ws
end

#print axioms conditions

/-- Return a term at the current scope. A value obtained under a local
binder must survive leaving that binder. The fixed, aligned presentation
uses only occurrences which keep their captures. -/
def instantiate (input : Inputs) (sites : Pattern) (bs : Bindings) (p : Pattern) : Option Pattern :=
  match input with
  | .literal => some (applyBindingsScoped sites bs 0 p)
  | .schematic => applyBindingsMoved? sites bs 0 p

/-- A scoped equation has already abstracted its captures. Each
condition applies those bodies at its own ordered argument positions.
A fixed-input evaluation sees the root projections it can use. -/
def guardFrame (input : Inputs) (r : RewriteRule) (spec : RuleBindingSpec) : Frame :=
  match input with
  | .literal => ⟨input.sitesOf (.apply "" []) r.premises,none,0⟩
  | .schematic =>
    -- The assignment stores bodies in their formal telescopes, which
    -- can be shorter than the binders surrounding a matched occurrence.
    let params := spec.dependencies.map fun (name, ds) =>
      Pattern.multiLambda ds.length [] (.fvar name)
    let places := input.sitesOf (.apply "" params) r.premises
    ⟨places,some {rule := r, spec, place := .parameters},0⟩

def arguments : Inputs → Assignment → Bindings
  | .literal => closedRoot
  | .schematic => ScopedRuleMatching.bodies

def reconcile (input : Inputs) (spec : RuleBindingSpec) (depth : Nat)
    (captured : Assignment) (final : Bindings) : Option Assignment :=
  match input with
  | .literal => some (extendClosed depth captured final)
  | .schematic => ScopedRuleMatching.extendBodies? spec depth captured final

theorem root_preserves_capture {spec d captured final actual x v}
    (seen : ScopedRuleMatching.lookup captured x = some v)
    (ok : reconcile .schematic spec d captured final = some actual) :
    ScopedRuleMatching.lookup actual x = some v ∧
      ∀ p, (x,p) ∈ final → v.body = p := by
  obtain ⟨kept,valid⟩ := ScopedRuleMatching.extendBodies?_agreement ok
  have same := kept x v seen
  refine ⟨same,fun p present => ?_⟩
  obtain ⟨_,_,_,checked⟩ := valid x p present
  exact congrArg RuleBinding.ContextualValue.body (Option.some.inj (same.symm.trans checked))

#print axioms root_preserves_capture

/-- A fixed-input reading is the original structural matcher. Every
ordinary law in the public reading compares repeat occurrences at
their alpha classes. A declared law first recovers the open bodies. -/
def ordinary : Inputs → Pattern → Pattern → List Bindings
  | .literal => matchPattern
  | .schematic => fun p => matchPatternReading Frame.agrees (Inputs.atBinding p) [] 0 p

def captures : Inputs → RewriteRule → RuleBindingSpec → Nat → Pattern → List Assignment
  | .literal => matchRuleAt
  | .schematic => ContextualMatching.solutions (fun _ => Frame.agrees)

/-- An orientation with no binding declaration can use a value
above its binding site if that value actually descends there. The
fixed-input shortcut has to prove this syntactically in advance. -/
def usable : Inputs → Equation → Orientation → Bool
  | .literal => readsOriented
  | .schematic => fun _ _ => true

@[simp] theorem usable_literal (e : Equation) (d : Orientation) :
    usable .literal e d = readsOriented e d := rfl

theorem ordinary_inclusion {e : Equation} {d : Orientation}
    (read : readsOriented e d) (t : Pattern) :
    let p := (orientedRule e d).left
    (ordinary .literal p t).Sublist (ordinary .schematic p t) := by
  let r := {orientedRule e d with bindings := none}
  have plain : leftByCapture r := (readsOriented_parts read).2.1
  have move : matchPatternReading Frame.agrees (Inputs.atBinding r.left) [] 0 r.left t =
      matchPatternReading Frame.agrees identityReading [] 0 r.left t := by
    refine matchPatternReading_congr _ (leftCapture r) .left [] 0 r.left t ?_
    intro entry here v
    have dep := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp plain entry here)).1
    simp [Inputs.atBinding, dep, moveBVars, Substitution.liftBVars_zero,identityReading]
  change (matchPattern r.left t).Sublist (matchPatternReading Frame.agrees (Inputs.atBinding r.left) [] 0 r.left t)
  rw [move,← matchPatternReading_identity [] 0 r.left t]
  exact Match.Extends.term identityReading Match.alphaExtends [] 0 r.left t

theorem captured_inclusion (r : RewriteRule) (b : RuleBindingSpec) (d : Nat) (s : Pattern) :
    (captures .literal r b d s).Sublist (captures .schematic r b d s) :=
  (ScopedRuleMatching.matchRuleWithAt_mono (weaker := ScopedRuleMatching.literalBodyComparison)
    (stronger := fun _ => Frame.agrees) (fun _ _ _ => Match.alphaExtends _ _) r b d s).trans
      (ContextualMatching.retained ..)

/-- A declared application may read an argument supplied by another
occurrence or by a premise. Such laws use the same local assignment
as a rewrite. A declaration whose spines stand alone still admits
simultaneous inversion in any order. -/
def needsAssignment : Inputs → RewriteRule → Bool
  | .literal, _ => false
  | .schematic, r =>
    r.bindings.any fun spec => !RuleBinding.admittedFor r spec && RuleBinding.admittedCalls r spec

@[simp] theorem needsAssignment_literal (r : RewriteRule) :
    needsAssignment .literal r = false := rfl

theorem needsAssignment_static {r : RewriteRule} {spec : RuleBindingSpec}
    (given : r.bindings = some spec) (ok : RuleBinding.admittedFor r spec) :
    needsAssignment .schematic r = false := by simp [needsAssignment,given,ok]

variable (mode) (env : Engine.RelationEnv) (lang : LanguageDef.Source)

/-- At the source, the matcher supplies the initial assignment. An open
capture is held at its declaration while each condition sees its own
instance. The other end must still be well scoped after substitution. -/
def Instance (T : Theory) (e : Equation) (dir : Orientation) (depth : Nat)
    (s t : Pattern) : Prop :=
  let r := orientedRule e dir
  if readsRaw e then
    usable mode e dir = true ∧
    ∃ initial ∈ ordinary mode r.left s, ∃ ws final,
      Inputs.PremisesValid mode env lang (mode.start r) initial r.premises ws final
        (.equational T) ∧
      instantiate mode (mode.sitesOf r.left r.premises) final r.right = some t
  else if needsAssignment mode r then
    s.isWellScopedAt depth = true ∧ t.isWellScopedAt depth = true ∧
      ∃ initial ∈ mode.matchLeft r s, ∃ ws final,
        Inputs.PremisesValid mode env lang (mode.start r) initial r.premises ws final
          (.equational T) ∧ ruleReduct? r final mode = some t
  else
    ∃ spec, r.bindings = some spec ∧ RuleBinding.admittedFor r spec = true ∧
      s.isWellScopedAt depth = true ∧ t.isWellScopedAt depth = true ∧
      ∃ captured ∈ captures mode r spec depth s, ∃ actual,
        (if r.premises.isEmpty then actual = captured else
          ∃ ws final, Inputs.PremisesValid mode env lang
              (guardFrame mode r spec) (arguments mode captured)
            r.premises ws final (.equational T) ∧ reconcile mode spec depth captured final = some actual) ∧
        reduct? r spec depth actual = some t

theorem instance_reads {e dir depth s t} (ok : Instance mode env lang T e dir depth s t) :
    Supported T fun U => Instance mode env lang U e dir depth s t := by
  unfold Instance at *
  dsimp only at *
  split at ok
  next raw =>
    obtain ⟨read,initial,hit,ws,final,valid,out⟩ := ok
    apply (conditions ws valid).map
    intro U h
    rw [ite_eq_left raw]
    exact ⟨read,initial,hit,ws,final,h,out⟩
  next nonraw =>
    simp only [ite_eq_right nonraw]
    split at ok
    next computed =>
      obtain ⟨src,dst,initial,hit,ws,final,valid,out⟩ := ok
      apply (conditions ws valid).map
      intro U h
      rw [ite_eq_left computed]
      exact ⟨src,dst,initial,hit,ws,final,h,out⟩
    next independent =>
      simp only [ite_eq_right independent]
      obtain ⟨spec,decl,allowed,src,dst,captured,hit,actual,guard,out⟩ := ok
      split at guard
      next empty =>
        apply Supported.always
        intro U
        exact ⟨spec,decl,allowed,src,dst,captured,hit,actual,by rw [ite_eq_left empty]; exact guard,out⟩
      next nonempty =>
        obtain ⟨ws,final,valid,write⟩ := guard
        apply (conditions ws valid).map
        intro U h
        exact ⟨spec,decl,allowed,src,dst,captured,hit,actual,
          by rw [ite_eq_right nonempty]; exact ⟨ws,final,h,write⟩,out⟩

/-- Context closure includes the collection laws at every level. -/
inductive Edge (T : Theory) : Pattern → Pattern → Prop where
  | apply (c : OneHoleContext) {s t : Pattern} :
    (DerivedInstance lang s t ∨
      ∃ e ∈ lang.equations, ∃ dir d, Instance mode env lang T e dir d s t) →
    Edge T (c.fill s) (c.fill t)

@[instance_reducible] def close (R : Pattern → Pattern → Prop) : Theory where
  r := Relation.EqvGen R
  iseqv := ⟨.refl, fun h => .symm _ _ h, fun h g => .trans _ _ _ h g⟩

abbrev generate (T : Theory) := close (Edge mode env lang T)

theorem edge_reads {x y} (e : Edge mode env lang T x y) :
    Supported T fun U => Edge mode env lang U x y := by
  cases e with
  | apply c arg =>
    obtain h | ⟨law,decl,dir,d,instanceOf⟩ := arg
    · exact .always fun _ => .apply c (.inl h)
    · exact (instance_reads mode env lang instanceOf).map fun _ h =>
        .apply c (.inr ⟨law,decl,dir,d,h⟩)

theorem generated_reads {x y} (eq : (generate mode env lang T).r x y) :
    Supported T fun U => (generate mode env lang U).r x y := by
  change Relation.EqvGen _ x y at eq
  induction eq with
  | rel a b h => exact (edge_reads mode env lang h).map fun _ e => .rel a b e
  | refl a => exact .always fun _ => .refl a
  | symm _ _ _ ih => exact ih.map fun _ h => .symm _ _ h
  | trans _ _ _ _ _ ih₁ ih₂ => exact (ih₁.both ih₂).map fun _ h => .trans _ _ _ h.1 h.2

def Below (A B : Theory) : Prop := ∀ a b, A.r a b → B.r a b

theorem mono (sub : Below T U) :
    Below (generate mode env lang T) (generate mode env lang U) :=
  fun _ _ h => (generated_reads mode env lang h).weaken sub

@[instance_reducible] def level : Nat → Theory
  | 0 => ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  | n+1 => generate mode env lang (level n)

theorem increase (n : Nat) : Below (level mode env lang n) (level mode env lang (n+1)) := by
  induction n with
  | zero =>
    intro x y h
    change x = y at h
    subst y
    exact .refl _
  | succ n ih => exact mono mode env lang ih

theorem later {n m : Nat} (nm : n ≤ m) : Below (level mode env lang n) (level mode env lang m) := by
  induction nm with
  | refl => exact fun _ _ h => h
  | step _ ih => exact fun x y h => increase mode env lang _ x y (ih x y h)

@[instance_reducible] def equality : Theory where
  r x y := ∃ n, (level mode env lang n).r x y
  iseqv := by
    refine ⟨fun _ => ⟨0,rfl⟩,?_,?_⟩
    · rintro a b ⟨n,h⟩
      exact ⟨n,(level mode env lang n).iseqv.symm h⟩
    · rintro a b c ⟨m,h⟩ ⟨n,k⟩
      exact ⟨max m n, (level mode env lang (max m n)).iseqv.trans
        (later mode env lang (Nat.le_max_left m n) _ _ h)
        (later mode env lang (Nat.le_max_right m n) _ _ k)⟩

theorem bounded (pairs : List (Pattern × Pattern))
    (ok : ∀ p ∈ pairs, (equality mode env lang).r p.1 p.2) :
    ∃ n, ∀ p ∈ pairs, (level mode env lang n).r p.1 p.2 := by
  induction pairs with
  | nil => exact ⟨0, by simp⟩
  | cons p ps ih =>
    obtain ⟨m,h⟩ := ok p (List.mem_cons_self ..)
    obtain ⟨n,k⟩ := ih (fun q h => ok q (List.mem_cons_of_mem _ h))
    refine ⟨max m n,fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | mem
    · exact later mode env lang (Nat.le_max_left m n) _ _ h
    · exact later mode env lang (Nat.le_max_right m n) _ _ (k q mem)

theorem fixed : generate mode env lang (equality mode env lang) = equality mode env lang := by
  apply Setoid.ext
  intro x y
  constructor
  · intro h
    obtain ⟨pairs,seen,use⟩ := generated_reads mode env lang h
    obtain ⟨n,here⟩ := bounded mode env lang pairs seen
    exact ⟨n+1,use _ here⟩
  · rintro ⟨n,h⟩
    cases n with
    | zero =>
      change x = y at h
      subst y
      exact .refl _
    | succ n =>
      exact mono mode env lang (T := level mode env lang n) (U := equality mode env lang)
        (fun _ _ g => ⟨n,g⟩) _ _ h

theorem least (closed : Below (generate mode env lang T) T) : Below (equality mode env lang) T := by
  rintro a b ⟨n,h⟩
  suffices Below (level mode env lang n) T from this a b h
  clear h
  induction n with
  | zero =>
    intro x y h
    change x = y at h
    subst y
    exact T.iseqv.refl _
  | succ n ih => exact fun x y h => closed x y (mono mode env lang ih x y h)

#print axioms fixed
#print axioms least

/-- On a law without premises, taking account of additional binding
sites does not change the instruction on its right side. -/
theorem plain_output {e : Equation} {d : Orientation} (read : readsOriented e d = true)
    (bs : Bindings) :
    let r := orientedRule e d
    instantiate mode (mode.sitesOf r.left []) bs r.right =
      some (applyBindingsScoped (captureSitesOf r.left []) bs 0 r.right) := by
  let r := orientedRule e d
  have kept : keepsCaptures r.left r.right = true := (readsOriented_parts read).2.2
  have same (x : String) : captureDepth x 0 (captureSitesOf r.left []) =
      captureDepth x 0 r.left := by
    simp only [captureSitesOf, List.foldl_nil, captureDepth, captureDepthList]
    cases captureDepth x 0 r.left <;> rfl
  have aligned : keepsCaptures (captureSitesOf r.left []) r.right = true := by
    simp only [keepsCaptures, same]
    exact kept
  cases mode with
  | literal => rfl
  | schematic => exact applyBindingsMoved?_of_keepsCaptures aligned bs

theorem no_conditions {e : Equation} (empty : e.premises = []) (d : Orientation)
    (depth : Nat) (s t : Pattern) :
    Instance mode env lang T e d depth s t ↔
      Instance mode env lang (level mode env lang 0) e d depth s t := by
  unfold Instance
  simp only [ScopedEquationExecution.orientedRule_premises, empty, List.isEmpty_nil, ite_true]
  split
  · apply and_congr_right
    intro read
    apply exists_congr
    intro bs
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨ws, final, ok, out⟩
      cases ok
      exact ⟨[], _, .equationalNil _, out⟩
    · rintro ⟨ws, final, ok, out⟩
      cases ok
      exact ⟨[], _, .equationalNil _, out⟩
  · split
    · refine and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun _ => and_congr_right fun _ => ?_
      constructor <;> rintro ⟨ws, final, ok, out⟩ <;> cases ok <;>
        exact ⟨[], _, .equationalNil _, out⟩
    · rfl

theorem unconditional (empty : ∀ e ∈ lang.equations, e.premises = []) :
    equality mode env lang = level mode env lang 1 := by
  have same (a b : Pattern) :
      Edge mode env lang (equality mode env lang) a b ↔
        Edge mode env lang (level mode env lang 0) a b := by
    constructor
    · rintro ⟨c, h | ⟨e, mem, d, k, ok⟩⟩
      · exact .apply c (.inl h)
      · exact .apply c (.inr ⟨e, mem, d, k, (no_conditions mode env lang (empty e mem) d k _ _).mp ok⟩)
    · rintro ⟨c, h | ⟨e, mem, d, k, ok⟩⟩
      · exact .apply c (.inl h)
      · exact .apply c (.inr ⟨e, mem, d, k, (no_conditions mode env lang (empty e mem) d k _ _).mpr ok⟩)
  exact (fixed mode env lang).symm.trans (congrArg close (funext fun a => funext fun b => propext (same a b)))

/-- Every old match of an unconditional law is retained. The converse
can fail even for ground objects when two captures differ in spelling. -/
theorem literal_instance {e : Equation} (empty : e.premises = []) (d : Orientation)
    (depth : Nat) (s t : Pattern)
    (h : Instance .literal env lang T e d depth s t) :
    Instance .schematic env lang U e d depth s t := by
  unfold Instance at h ⊢
  simp only [ScopedEquationExecution.orientedRule_premises, empty,List.isEmpty_nil,ite_true,needsAssignment_literal, Bool.false_eq_true, ite_false] at h ⊢
  split at h
  · rename_i raw
    obtain ⟨read,bs,inside,_,_,proof,out⟩ := h
    cases proof
    rw [ite_eq_left raw]
    change readsOriented e d = true at read
    exact ⟨rfl,bs,(ordinary_inclusion read _).subset inside,[],_,.equationalNil _,
      (plain_output .schematic read _).trans out⟩
  · rename_i written
    obtain ⟨b,ok,admitted,scopeS,scopeT,initial,hit,final,eq,out⟩ := h
    rw [ite_eq_right written, needsAssignment_static ok admitted, ite_eq_right (by decide)]
    exact ⟨b,ok,admitted,scopeS,scopeT,initial,(captured_inclusion _ _ _ _).subset hit,final,eq,out⟩

theorem literal_below (empty : ∀ e ∈ lang.equations, e.premises = []) :
    Below (level .literal env lang 1) (equality .schematic env lang) := by
  intro s t old
  refine ⟨1,Relation.EqvGen.mono ?_ _ _ old⟩
  rintro _ _ ⟨c,h | ⟨e,mem,d,k,ok⟩⟩
  · exact .apply c (.inl h)
  · exact .apply c (.inr ⟨e,mem,d,k,literal_instance env lang (empty e mem) d k _ _ ok⟩)

/-- Without authored equations there is no comparison of pattern
variables in a law. Both readings retain the structural laws. -/
theorem purely_structural (none : lang.equations = []) :
    equality .schematic env lang = level .literal env lang 1 := by
  rw [unconditional .schematic env lang (by simp [none])]
  have same (a b : Pattern) :
      Edge .schematic env lang (level .schematic env lang 0) a b ↔
      Edge .literal env lang (level .literal env lang 0) a b := by
    constructor <;> rintro ⟨c,h|⟨e,m,_⟩⟩
    · exact .apply c (.inl h)
    · simp [none] at m
    · exact .apply c (.inl h)
    · simp [none] at m
  exact congrArg close (funext fun a => funext fun b => propext (same a b))

#print axioms literal_below
#print axioms purely_structural

/-- One pass is enough exactly when the generated equivalence is
already closed under another application of the conditional laws. -/
theorem one_pass :
    equality mode env lang = level mode env lang 1 ↔
    Below (generate mode env lang (level mode env lang 1)) (level mode env lang 1) := by
  constructor
  · intro eq
    rw [← eq, fixed]
    exact fun _ _ h => h
  · intro stable
    exact Setoid.ext fun _ _ => ⟨least mode env lang stable _ _, fun h => ⟨1,h⟩⟩

#print axioms unconditional
#print axioms one_pass

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.EquationClosure
