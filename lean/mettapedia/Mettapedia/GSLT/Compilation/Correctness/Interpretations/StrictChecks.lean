module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PremiseForms
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SequencePlans
public import Mettapedia.GSLT.Compilation.Correctness.Families.InterpretedRules
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ProvedInequalities
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ImageInequalities

/-!
# A finite test for rules that go to rules

An interpretation is strict when it sends every rule of the source to an
instance of one rule of the receiver, premise by premise. The premises
can be scoped or hypothetical, and they can test their arguments.

The arguments of the receiving rule are read off its conclusion and its
premises. This only proposes them. The test compares the declarations at
these arguments, in the formal telescope and before any substitution, so
a rule that passes has an image at every instance.

An open derivation can assume an inequality or prove one between terms
that no rule mentions. A strict interpretation therefore also has to keep
different values apart. An interpretation in which some rules go to paths
needs this only for the inequalities among its premises.

Other rules of the same interpretation can go to paths. A rule can then
still go to one rule, unless one of its premises is a single step.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.PremiseForm

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {ds ts : Signature}

def map (f : OpenAction ds ts) : {m : Nat} → PremiseForm ds m → PremiseForm ts m
  | _,.empty => .empty
  | _,.both p q => .both (p.map f) (q.map f)
  | _,.goal g => .goal (f.goal g)
  | _,.fresh t p => .fresh (ConstantExpansion.expand f.symbols t) (p.map f)
  | _,.assuming h p => .assuming (f.call h) (p.map f)
  | _,.each k t xs p => .each k (ConstantExpansion.expand f.symbols t)
      (ConstantExpansion.expand f.symbols xs) (p.map f)
  | _,.entry t ys p => .entry (ConstantExpansion.expand f.symbols t)
      (ConstantExpansion.expand f.symbols ys) (p.map f)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.PremiseForm

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ConstantExpansion (Bodies expand expandCtx constantNames constantNames_expand
  constantNames_liftClosed)
open DependentJudgments IndCompiler.Contextual
open Motion (Goal Query Branch Tasks PremiseForm rootForm structural headWords)
open Motion.Guard (instanceAt unaltered)
open OperatorSubstitution (registry)
open TypedEquality.StrongNormalization (ReducesStar)
open ConversionCoherence (stepStar_implies_conv)
open Program (inequality_sides inequality_typed inequality_test)
open Motion.Display (Related hasValues differ differ_clash differ_eq differ_sent differ_values
  valuesSent keepsMost keepsProofs unshared declared_constants typed_within within_iff within_related
  known_iff FixedHeads laws pressed)
open Motion.Display.TemplateInstances (clash)

variable {A B : Program} {a : ActionOf A B} {h : Hop} {l m n : Nat}

/-! ### Names and values -/

namespace Distinct

variable {b : Bodies Tower.Head}

/-- A free name goes to a free name with the same word. No other constant
brings a new word. -/
def sameWords (b : Bodies Tower.Head) (c : DeclName) : Bool :=
  decide (Motion.words (b c) = headWords c) &&
    (decide (headWords c = []) || match b c with | .const _ => true | _ => false)

theorem words_expand (t : Term n)
    (keep : ∀ c ∈ constantNames t, Motion.words (b c) = headWords c) :
    Motion.words (expand b t) = Motion.words t := by
  induction t <;>
    simp_all [constantNames,expand,Motion.words,liftClosed,Motion.words_rename,or_imp,forall_and]

end Distinct

/-- Every declared free name keeps its word, and no other declared constant
introduces one. -/
def keepsWords (a : ActionOf A B) : Bool :=
  ((program A.root.entry).profiles.map Prod.fst).all (Distinct.sameWords a.val.symbols)

/-- Different values stay different. Nothing is required if the source
cannot tell values apart. -/
def keepsValues (a : ActionOf A B) : Bool :=
  !hasValues A.root || valuesSent a.val.symbols A.root B.root

/-- Provable inequalities and absences are kept. -/
def distinguishes (a : ActionOf A B) : Bool := keepsValues a && keepsWords a

theorem keepsWords_of_distinguishes (ok : distinguishes a) : keepsWords a :=
  (Bool.and_eq_true_iff.mp ok).2

theorem keepsValues.read (ok : keepsValues a) (values : hasValues A.root) :
    valuesSent a.val.symbols A.root B.root :=
  (Bool.or_eq_true_iff.mp ok).resolve_left (by simp [values])

/-- A name that is absent from a term stays absent when every registered
symbol keeps its words. -/
theorem absent_preserved (ok : keepsWords a) {Γ : Context n} {hs : List (Call A.root.judgments n)}
    {x t : Motion.Endpoint n} (typed : Motion.Typed A.root ⟨n,Γ,hs,.absent x t⟩)
    (apart : Motion.separated (T := A.root) ⟨n,Γ,hs,.absent x t⟩) :
    Motion.separated (T := B.root) (a.val.sequent ⟨n,Γ,hs,.absent x t⟩) := by
  have each := fun c mem => List.all_eq_true.mp ok c mem
  have fields := (List.forall_mem_append.mp typed).2
  obtain ⟨s,v⟩ := x
  cases v with
  | var i =>
    change Motion.absent i t.value = true at apart
    change Motion.absent i (expand a.val.symbols t.value) = true
    unfold Motion.absent at apart ⊢
    rw [decide_eq_true_iff] at apart ⊢
    rw [← ConstantExpansion.expand_rename,← ConstantExpansion.expand_rename,apart]
  | const c =>
    have name := fields (.field Γ (.const c) s)
      (by simp [Goal.requirements,Motion.Endpoint.requirements])
    have value := fields (.field Γ t.value t.type)
      (by simp [Goal.requirements,Motion.Endpoint.requirements])
    simp only [Check.answer,DependentFormation.answers_iff] at name value
    have own := each c (declared_constants name.typing c List.mem_cons_self)
    have words := Distinct.words_expand (b := a.val.symbols) t.value fun d mem =>
      of_decide_eq_true (Bool.and_eq_true_iff.mp
        (each d (declared_constants value.typing d mem))).1
    obtain ⟨kept,shape⟩ := Bool.and_eq_true_iff.mp own
    have kept := of_decide_eq_true kept
    match c with
    | .str .anonymous raw =>
      obtain ⟨w,seen,free⟩ := (Option.any_eq_true _ _).mp apart
      have here : headWords (.str .anonymous raw) = [w] := by simp [headWords,seen]
      rw [here] at kept shape
      cases image : a.val.symbols (.str .anonymous raw) with
      | const d =>
        rw [image] at kept
        change headWords d = [w] at kept
        match d with
        | .str .anonymous raw' =>
          have seen' : Motion.nominalName? raw' = some w := by
            simpa [headWords,Option.toList_eq_singleton_iff] using kept
          simp only [OpenAction.sequent,OpenAction.goal,OpenAction.endpoint,expand,image,
            liftClosed,rename,Motion.separated,Motion.separatedBy,seen',Option.any_some,words]
          exact free
        | .anonymous | .str (.str ..) _ | .str (.num ..) _ | .num .. => simp [headWords] at kept
      | _ => simp [image] at shape
    | .anonymous | .str (.str ..) _ | .str (.num ..) _ | .num .. => cases apart
  | _ => cases apart

theorem fixed_heads (read : action h A B = some a.val) : FixedHeads a.val.symbols := fun k =>
  (OperatorSubstitution.collection_heads (action_iff.mp read).1 k).2

/-- An inequality has a provable image if the test tells the images of two typed
terms apart, once they are computed, and these terms display its sides. -/
theorem inequality_carried (read : action h A B = some a.val)
    (ok : keepsProofs a.val.symbols A.root B.root)
    {Γ : Context n} {hs : List (Call A.root.judgments n)} {t x y b u v : Term n}
    (typed : Motion.Typed A.root ⟨n,Γ,hs,.apart t x y⟩)
    (formed : Motion.Typed A.root ⟨n,Γ,hs,.apart b u v⟩) (ht : Related A.root b t)
    (hx : Related A.root u x) (hy : Related A.root v y)
    (apart : ∃ u' v', ReducesStar Tower.rules (expand a.val.symbols u) u' ∧
      ReducesStar Tower.rules (expand a.val.symbols v) v' ∧ differ B.root u' v') :
    B.closed (a.claim ⟨⟨n,Γ,hs,.apart t x y⟩,typed⟩) := by
  obtain ⟨u',v',left,right,apart⟩ := apart
  have shown {s t : Term n} (h : Related A.root s t) :
      Related B.root (expand a.val.symbols s) (expand a.val.symbols t) :=
    h.sent (keepsProofs.read ok).2.2.1 (fixed_heads read)
  have image := a.property.sequent formed
  obtain ⟨one,two⟩ := inequality_sides image
  have computed {s t : Term n} (steps : ReducesStar Tower.rules s t) : Related B.root t s :=
    .symm (.computation (stepStar_implies_conv steps.steps))
  exact (inequality_test (a.property.sequent typed)).mpr ⟨_,u',v',inequality_typed image
    (OperatorSubstitution.preserves one left.steps) (OperatorSubstitution.preserves two right.steps),
    shown ht,(computed left).trans (shown hx),(computed right).trans (shown hy),apart⟩

/-- The term displays a typed term without a constant that shares its image with
another one. -/
def UnsharedValue (a : ActionOf A B) (u : Term n) : Prop :=
  ∃ s Δ S, FormationSensitive.Judgment (rules A.root.entry) Δ s S ∧ Related A.root u s ∧
    ∀ c ∈ constantNames s, unshared a.val.symbols A.root.entry c

/-- Suppose that the test tells two typed terms apart that display the sides of an
inequality. If one of them displays a typed term all of whose constants are
unshared, the inequality has a provable image. -/
theorem inequality_kept (read : action h A B = some a.val)
    (ok : keepsMost a.val.symbols A.root B.root)
    {Γ : Context n} {hs : List (Call A.root.judgments n)} {t x y b u v : Term n}
    (typed : Motion.Typed A.root ⟨n,Γ,hs,.apart t x y⟩)
    (formed : Motion.Typed A.root ⟨n,Γ,hs,.apart b u v⟩) (ht : Related A.root b t)
    (hx : Related A.root u x) (hy : Related A.root v y) (apart : differ A.root u v)
    (mine : UnsharedValue a u ∨ UnsharedValue a v) :
    B.closed (a.claim ⟨⟨n,Γ,hs,.apart t x y⟩,typed⟩) := by
  have proofs := keepsMost.proofs ok
  have keeps := keepsMost.read ok (differ_values apart) (fixed_heads read)
  obtain ⟨values,_,_,full⟩ := keepsProofs.read proofs
  obtain ⟨left,right⟩ := inequality_sides formed
  have test := apart
  simp only [differ_eq,Bool.and_eq_true] at test
  obtain ⟨_,⟨⟨_,su⟩,sv⟩,_⟩ := test
  refine inequality_carried read proofs typed formed ht hx hy
    (differ_sent keeps a.property.constants values full left right ?_ apart)
  exact mine.imp
    (fun ⟨_,_,_,given,shown,own⟩ => within_related keeps given (within_iff.mpr own) shown su)
    fun ⟨_,_,_,given,shown,own⟩ => within_related keeps given (within_iff.mpr own) shown sv

/-- If different values have different images, every provable inequality has a
provable image. -/
theorem inequality_image (read : action h A B = some a.val) (ok : keepsValues a)
    {Γ : Context n} {hs : List (Call A.root.judgments n)} {t x y : Term n}
    (typed : Motion.Typed A.root ⟨n,Γ,hs,.apart t x y⟩)
    (proof : A.closed ⟨⟨n,Γ,hs,.apart t x y⟩,typed⟩) :
    B.closed (a.claim ⟨⟨n,Γ,hs,.apart t x y⟩,typed⟩) := by
  obtain ⟨b,u,v,formed,ht,hx,hy,apart⟩ := (inequality_test typed).mp proof
  obtain ⟨most,all⟩ := Bool.and_eq_true_iff.mp (keepsValues.read ok (differ_values apart))
  obtain ⟨left,_⟩ := inequality_sides formed
  exact inequality_kept read most typed formed ht hx hy apart (.inl ⟨u,Γ,b,left,.same _,
    fun c inside => List.all_eq_true.mp all c
      (known_iff.mp (.inl (declared_constants left.typing c inside)))⟩)

/-- A provable inequality and a provable absence have provable images. -/
theorem distinguished (read : action h A B = some a.val) (ok : distinguishes a)
    (q : Query A.root) (typed : Motion.Typed A.root q) (apart : Motion.separated q) :
    B.closed (a.claim ⟨q,typed⟩) := by
  obtain ⟨n,Γ,hs,g⟩ := q
  cases g with
  | apart t x y =>
    exact inequality_image read (Bool.and_eq_true_iff.mp ok).1 typed
      (Program.closed_of_separated apart)
  | absent x t =>
    exact Program.closed_of_separated
      (absent_preserved (keepsWords_of_distinguishes ok) typed apart)
  | _ => cases apart

/-! ### One inequality -/

/-- A term without variables. No other constant has the image of one of its
constants. -/
def recognized (a : ActionOf A B) (x : Term m) : Bool :=
  decide (x.support = ∅) && (constantNames x).all (unshared a.val.symbols A.root.entry)

theorem recognized.own {y : Term m} (known : recognized a y) (σ : Assignment m n) :
    ∀ c ∈ constantNames (subst σ y), unshared a.val.symbols A.root.entry c := by
  obtain ⟨empty,own⟩ := Bool.and_eq_true_iff.mp known
  obtain ⟨y,rfl⟩ := Motion.Guard.closed_form (of_decide_eq_true empty)
  rw [subst_liftClosed,constantNames_liftClosed]
  rw [constantNames_liftClosed] at own
  exact List.all_eq_true.mp own

/-- The images of these two terms are told apart whenever the terms are, for
all values of their variables: since the interpretation keeps all values
apart, since it recognizes one of the terms, or since the images have
different constants at one place that no computation reaches. -/
def tellsApart (a : ActionOf A B) (x y : Term m) : Bool :=
  keepsValues a ||
  keepsMost a.val.symbols A.root B.root && (recognized a x || recognized a y) ||
  keepsProofs a.val.symbols A.root B.root &&
    clash (laws B.root) (pressed a.val.symbols x []) (pressed a.val.symbols y [])

theorem tellsApart.image (read : action h A B = some a.val) {t x y : Term m}
    (ok : tellsApart a x y) (σ : Assignment m n) {Γ : Context n}
    {hs : List (Call A.root.judgments n)}
    (whole : Motion.Typed A.root ⟨n,Γ,hs,(Goal.apart t x y).atSub σ⟩)
    (typed : Motion.Typed A.root ⟨n,Γ,hs,instanceAt σ (.apart t x y)⟩)
    (proof : A.closed ⟨⟨n,Γ,hs,instanceAt σ (.apart t x y)⟩,typed⟩) :
    B.closed (a.claim ⟨⟨n,Γ,hs,instanceAt σ (.apart t x y)⟩,typed⟩) := by
  have computed (p : Term m) : Related A.root (subst σ p) (Motion.Guard.operand σ p) :=
    .computation (Motion.Guard.compatible σ p)
  obtain ⟨b,u,v,formed,ht,hx,hy,apart⟩ := (inequality_test typed).mp proof
  obtain ⟨left,right⟩ := inequality_sides whole
  have hx' := hx.trans (computed x).symm
  have hy' := hy.trans (computed y).symm
  rcases Bool.or_eq_true_iff.mp ok with ok | differs
  · rcases Bool.or_eq_true_iff.mp ok with all | ok
    · exact inequality_image read all typed proof
    · obtain ⟨most,known⟩ := Bool.and_eq_true_iff.mp ok
      exact inequality_kept read most typed formed ht hx hy apart
        ((Bool.or_eq_true_iff.mp known).imp
          (fun known => ⟨_,_,_,left,hx',recognized.own known σ⟩)
          fun known => ⟨_,_,_,right,hy',recognized.own known σ⟩)
  · obtain ⟨proofs,differs⟩ := Bool.and_eq_true_iff.mp differs
    obtain ⟨target,types,sent,full⟩ := keepsProofs.read proofs
    have shown {s t : Term n} (h : Related A.root s t) :
        Related B.root (expand a.val.symbols s) (expand a.val.symbols t) :=
      h.sent sent (fixed_heads read)
    obtain ⟨one,two⟩ := inequality_sides formed
    have test := apart
    simp only [differ_eq,Bool.and_eq_true] at test
    have sides := a.property.sequent whole
    simp only [OpenAction.sequent,a.val.goal_subst] at sides
    obtain ⟨leftImage,rightImage⟩ := inequality_sides sides
    have shownX := shown hx'
    have shownY := shown hy'
    rw [ConstantExpansion.expand_subst] at shownX shownY
    exact inequality_carried read proofs typed formed ht hx hy (differ_clash target types full
      (fixed_heads read) differs leftImage rightImage (a.property.constants.judgment one)
      (a.property.constants.judgment two) (typed_within one.typing) (typed_within two.typing)
      test.1.1 test.1.2 shownX shownY)

/-! ### The image of a premise form -/

/-- Every constant goes to a constant. -/
def renames (a : ActionOf A B) : Bool :=
  (program A.root.entry).profiles.all fun p =>
    match a.val.symbols p.1 with | .const _ => true | _ => false

theorem renames_symbols (read : action h A B = some a.val) (ok : renames a) (c : DeclName) :
    a.val.symbols c = .const (nameAt a c) := by
  unfold nameAt
  by_cases active : c ∈ (program A.root.entry).profiles.map Prod.fst
  · obtain ⟨p,member,rfl⟩ := List.mem_map.mp active
    have here := List.all_eq_true.mp ok p member
    cases eq : a.val.symbols p.1 <;> first | rfl | simp [eq] at here
  · simp [off_registry read c active]

/-- The operands of a test can be computed before or after the
interpretation. -/
def steady (a : ActionOf A B) (g : Goal A.root.judgments m) : Bool :=
  unaltered g && unaltered (a.val.goal g) || renames a

theorem steady_at (read : action h A B = some a.val) {g : Goal A.root.judgments m}
    (ok : steady a g) (σ : Assignment m n) :
    a.val.goal (instanceAt σ g) = instanceAt (a.val.arguments σ) (a.val.goal g) := by
  rcases Bool.or_eq_true_iff.mp ok with plain | constants
  · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp plain
    rw [Motion.Guard.unaltered_at left,Motion.Guard.unaltered_at right,a.val.goal_subst]
  · exact Renaming.instance_image (renames_symbols read constants) σ g

variable {D : Query A.root → Prop} {E : Query B.root → Prop}

/-- A goal is supplied with its operands computed. It is also formed as it
is written. -/
theorem Lifts.ask {g : Goal A.root.judgments m}
    (same : ∀ {n} (σ : Assignment m n),
      a.val.goal (instanceAt σ g) = instanceAt (a.val.arguments σ) (a.val.goal g))
    (supply : ∀ {n} (σ : Assignment m n) (Γ : Context n) hs,
      Motion.Typed A.root ⟨n,Γ,hs,g.atSub σ⟩ →
      D ⟨n,Γ,hs,instanceAt σ g⟩ → E (a.val.sequent ⟨n,Γ,hs,instanceAt σ g⟩)) :
    Lifts a D E (Motion.Guard.ask g) (Motion.Guard.ask (a.val.goal g)) := by
  intro n σ Γ hs given
  obtain ⟨first,rest⟩ := List.forall_mem_append.mp given.2.1
  have formed := a.property.sequent first
  have whole : Motion.Typed A.root ⟨n,Γ,hs,g.atSub σ⟩ := by
    cases g <;> first | exact rest | exact first
  have used := supply σ Γ hs whole (given.2.2 _ List.mem_cons_self)
  simp only [OpenAction.sequent,same] at formed used
  refine ⟨rfl,List.forall_mem_append.mpr ⟨formed,?_⟩,?_⟩
  · cases g with
    | absent x t =>
      have more := a.property.sequent rest
      simp only [OpenAction.sequent,a.val.goal_subst] at more
      exact more
    | apart t x y =>
      have more := a.property.sequent rest
      simp only [OpenAction.sequent,a.val.goal_subst] at more
      exact more
    | _ => exact fun _ none => absurd none List.not_mem_nil
  · intro q mem
    obtain rfl := List.mem_singleton.mp mem
    exact used

/-- It suffices to know the image of each goal, at every depth. -/
theorem Lifts.form (read : action h A B = some a.val)
    {P : {k : Nat} → Goal A.root.judgments k → Bool}
    (leaf : ∀ {k} (g : Goal A.root.judgments k), P g →
      Lifts a D E (Motion.Guard.ask g) (Motion.Guard.ask (a.val.goal g)))
    (p : PremiseForm A.root.judgments m) (ok : p.every P) (j : Nat) :
    Lifts a D E (p.branchAt j) ((p.map a.val).branchAt j) := by
  have table : registry A.root.entry B.root.entry h = some a.val.symbols := (action_iff.mp read).1
  induction p generalizing j with
  | empty =>
    intro n
    exact Lifts.together (a := a) (D := D) (E := E) (ps := []) fun _ none =>
      absurd none List.not_mem_nil
  | both p q left right =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    intro n
    refine Lifts.together (a := a) (D := D) (E := E) (ps := [p.branchAt j,q.branchAt j])
      (qs := [(p.map a.val).branchAt j,(q.map a.val).branchAt j]) fun r mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,List.mem_cons_self,left one j⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,right two j⟩
  | goal g => intro n; exact leaf g ok
  | fresh t p ih => intro n; exact Lifts.fresh t (ih ok j)
  | assuming c p ih => intro n; exact Lifts.assuming c (ih ok j)
  | each k t xs p ih => intro n; exact Lifts.eachApplied table k t xs (ih ok)
  | entry t ys p ih => intro n; exact Lifts.entry table t ys j (ih ok j)

/-! ### Reading off the arguments of a rule -/

namespace Matching

variable {ds : DependentJudgments.Signature} {i j k : Nat}

/-- The arguments found so far. -/
abbrev Found (k m : Nat) := Fin k → Option (Term m)

/-- A term below `d` binders that uses none of them. -/
def outside (m d : Nat) (t : Term n) : Option (Term m) :=
  let place : Ren n (m+1) := fun i =>
    if free : d ≤ i.val ∧ i.val - d < m then ⟨i.val - d,by omega⟩ else Fin.last m
  let back : Assignment (m+1) m := fun i =>
    if known : i.val < m then .var ⟨i.val,known⟩ else .const .anonymous
  let v := rename place t
  if rename Fin.castSucc (subst back v) = v then some (subst back v) else none

def put (f : Found k m) (i : Nat) (t : Term m) : Option (Found k m) :=
  if known : i < k then
    match f ⟨i,known⟩ with
    | none => some fun j => if j.val = i then some t else f j
    | some s => if s = t then some f else none
  else none

/-- Compare a pattern with a term below `d` binders. A parameter of the
pattern stands for the term at its first occurrence. -/
def term : {i : Nat} → Term i → {j : Nat} → Term j → Nat → Found k m → Option (Found k m)
  | _,.var x,_,t,d,f =>
    if x.val < d then
      match t with
      | .var y => if y.val = x.val then some f else none
      | _ => none
    else (outside m d t).bind (put f (x.val - d))
  | _,.const c,_,.const e,_,f => if c = e then some f else none
  | _,.head u,_,.head v,_,f => if u = v then some f else none
  | _,.pi p q,_,.pi s t,d,f => (term p s d f).bind (term q t (d+1))
  | _,.sigma p q,_,.sigma s t,d,f => (term p s d f).bind (term q t (d+1))
  | _,.id p q r,_,.id s t u,d,f => ((term p s d f).bind (term q t d)).bind (term r u d)
  | _,.lam p,_,.lam t,d,f => term p t (d+1) f
  | _,.app p q,_,.app s t,d,f => (term p s d f).bind (term q t d)
  | _,.pair p q,_,.pair s t,d,f => (term p s d f).bind (term q t d)
  | _,.fst p,_,.fst t,d,f => term p t d f
  | _,.snd p,_,.snd t,d,f => term p t d f
  | _,.refl p,_,.refl t,d,f => term p t d f
  | _,_,_,_,_,_ => none
termination_by structural _ p => p

/-- The kind of a goal, and its terms. -/
def fields : Goal ds n → Nat × List (Term n)
  | .step x y => (0,[x.type,x.value,y.type,y.value])
  | .path x y => (1,[x.type,x.value,y.type,y.value])
  | .absent x y => (2,[x.type,x.value,y.type,y.value])
  | .equation t x y => (3,[t,x,y])
  | .apart t x y => (4,[t,x,y])
  | .judgment c => (c.index.val + 5,List.ofFn c.values)

def goal (p : Goal ds i) (q : Goal ds j) (d : Nat) (f : Found k m) : Option (Found k m) :=
  if (fields p).1 = (fields q).1 ∧ (fields p).2.length = (fields q).2.length then
    ((fields p).2.zip (fields q).2).foldlM (fun f v => term v.1 v.2 d f) f
  else none

/-- Compare each premise of the pattern with those premises of the other
form that stand below the same names and assumptions. -/
def form : {i : Nat} → PremiseForm ds i → {j : Nat} → PremiseForm ds j → Nat → Found k m →
    List (Found k m)
  | _,.empty,_,_,_,f => [f]
  | _,.both p q,_,s,d,f => (form p s d f).flatMap (form q s d)
  | _,.goal g,_,s,d,f => s.parts.filterMap fun
    | .goal e => goal g e d f
    | _ => none
  | _,.fresh t p,_,s,d,f => s.parts.flatMap fun
    | .fresh u r => (term t u d f).toList.flatMap (form p r (d+1))
    | _ => []
  | _,.assuming c p,_,s,d,f => s.parts.flatMap fun
    | .assuming e r => (goal (.judgment c) (.judgment e) d f).toList.flatMap (form p r d)
    | _ => []
  | _,.each x t xs p,_,s,d,f => s.parts.flatMap fun
    | .each y u ys r =>
      if x = y then ((term t u d f).bind (term xs ys d)).toList.flatMap (form p r (d+1)) else []
    | _ => []
  | _,.entry t xs p,_,s,d,f => s.parts.flatMap fun
    | .entry u ys r => ((term t u d f).bind (term xs ys d)).toList.flatMap (form p r (d+1))
    | _ => []
termination_by structural _ p => p

end Matching

/-- Rule `j` of the receiver at the arguments that its conclusion and its
premises determine. A parameter that occurs in neither keeps its position. -/
def proposals (a : ActionOf A B) (i : A.root.Index) (j : B.root.Index) :
    List (Motion.Listing.RuleAt B.root (A.root.atIndex i).size) :=
  match Matching.goal (B.root.atIndex j).conclusion (a.val.goal (A.root.atIndex i).conclusion) 0
      (fun _ => none), rootForm A.root i, rootForm B.root j with
  | some f,some p,some q => (Matching.form q (p.map a.val) 0 f).map fun f => ⟨j,fun x =>
      (f x).getD (if here : x.val < (A.root.atIndex i).size then .var ⟨x.val,here⟩
        else .const .anonymous)⟩
  | _,_,_ => []

/-! ### One rule for one rule -/

variable {rows : List (String × Atom)} {k : Nat} {i : A.root.Index}
    {leaf : {m : Nat} → Goal A.root.judgments m → Bool}

/-- The rule written at a site, or any rule when nothing is written. -/
def allowed (rows : List (String × Atom)) (i : A.root.Index) (j : B.root.Index) : Bool :=
  match (rewriteName (A.root.original i)).bind (fun name => rows.lookup name) with
  | none => true
  | some (.grounded (.string name)) => decide ((B.root.original j).statement.name = name)
  | _ => false

/-- The instance of a receiving rule at formal arguments has the image of
the source conclusion as its conclusion. Each of its premises is the image
of a premise of the source, below the same names and assumptions. All goals
in the premises of the source pass `leaf`. -/
def sameRule (a : ActionOf A B) (leaf : {m : Nat} → Goal A.root.judgments m → Bool)
    (rows : List (String × Atom)) (i : A.root.Index)
    (u : Motion.Listing.RuleAt B.root (A.root.atIndex i).size) : Bool :=
  allowed rows i u.1 &&
    decide (a.val.goal (A.root.atIndex i).conclusion = (B.root.atIndex u.1).conclusion.atSub u.2) &&
    (rootForm A.root i).any fun p => (rootForm B.root u.1).any fun q =>
      p.every leaf &&
      ((List.finRange (B.root.atIndex u.1).size).all (fun x => Motion.Guard.literal (u.2 x)) ||
        q.untested) &&
      (p.map a.val).supplies (q.atSub u.2)

/-- The arguments also have the types of the parameters. -/
def fits (a : ActionOf A B) (leaf : {m : Nat} → Goal A.root.judgments m → Bool)
    (rows : List (String × Atom)) (k : Nat) (i : A.root.Index)
    (u : Motion.Listing.RuleAt B.root (A.root.atIndex i).size) : Bool :=
  sameRule a leaf rows i u && (resolveChecks B.root.entry (slots (B.root.atIndex u.1).telescope
    (expandCtx a.val.symbols (A.root.atIndex i).telescope) u.2) k).isSome

/-- The proposed arguments come first. All others are tried in the order
of their listing, so no image is missed at a sufficient rank. -/
def oneRule (a : ActionOf A B) (leaf : {m : Nat} → Goal A.root.judgments m → Bool)
    (rows : List (String × Atom)) (k : Nat) (i : A.root.Index) : Bool :=
  ((List.finRange B.root.source.sites.length).any fun j =>
    allowed rows i j && (proposals a i j).any (fits a leaf rows k i)) ||
  (Motion.OpenSearch.choices B (A.root.atIndex i).size k).any (fits a leaf rows k i)

theorem oneRule_fits (ok : oneRule a leaf rows k i) : ∃ u, fits a leaf rows k i u := by
  rcases Bool.or_eq_true_iff.mp ok with read | listed
  · obtain ⟨_,_,here⟩ := List.any_eq_true.mp read
    obtain ⟨u,_,found⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp here).2
    exact ⟨u,found⟩
  · obtain ⟨u,_,found⟩ := List.any_eq_true.mp listed
    exact ⟨u,found⟩

section Image

variable {u : Motion.Listing.RuleAt B.root (A.root.atIndex i).size}

def imageTarget (ok : fits a leaf rows k i u) : RootTarget a i where
  target := u.1
  args := u.2
  fields := by
    obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp ok).2
    exact ((slots_iff ..).mp ((replay_iff ..).mp ⟨_,resolves _ _ found⟩)).2
  result := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2

theorem image_authorized (ok : fits a leaf rows k i u) :
    authorized rows i (imageTarget ok) :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1

theorem image_premises (ok : fits a leaf rows k i u)
    (lift : ∀ p, rootForm A.root i = some p → p.every leaf →
      Lifts a D E p.branch (p.map a.val).branch) :
    Lifts a D E (A.root.atIndex i).premises
      (instantiate u.2 (B.root.atIndex u.1).premises) := by
  obtain ⟨p,source,rest⟩ := (Option.any_eq_true _ _).mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨q,target,rest⟩ := (Option.any_eq_true _ _).mp rest
  obtain ⟨rest,covered⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨goals,inert⟩ := Bool.and_eq_true_iff.mp rest
  have settled : PremiseForm.Inert u.2 ∨ q.untested :=
    (Bool.or_eq_true_iff.mp inert).imp_left fun all _ σ x =>
      Motion.Guard.literal_operand _ (List.all_eq_true.mp all x (List.mem_finRange x)) σ
  intro n σ Γ hs given
  rw [Motion.rootForm_branch source] at given
  have ready := PremiseForm.supplied covered 0 _ _ _ (lift p source goals σ Γ hs given)
  rw [PremiseForm.branch_atSub q settled] at ready
  unfold instantiate
  rw [Motion.rootForm_branch target]
  exact ready

end Image

/-! ### Strict interpretations -/

/-- The rule at `i` goes to an instance of one rule of the receiver. -/
def strictAt (a : ActionOf A B) (rows : List (String × Atom)) (k : Nat) (i : A.root.Index) : Bool :=
  oneRule a (steady a) rows k i

/-- All rules of the source are tested, whether a question uses them or not. -/
def strictRoots (a : ActionOf A B) (h : Hop) (k : Nat) : Bool :=
  distinguishes a && (rewritePairs A h).toOption.any fun rows =>
    (List.finRange A.root.source.sites.length).all (strictAt a rows k)

theorem written_rows {test : List (String × Atom) → Bool}
    (ok : (rewritePairs A h).toOption.any test) :
    ∃ rows, rewritePairs A h = .ok rows ∧ test rows := by
  cases eq : rewritePairs A h with
  | ok rows => rw [eq] at ok; exact ⟨rows,rfl,ok⟩
  | error => rw [eq] at ok; cases ok

/-- An interpretation that passes the test maps open derivations to open
derivations, rule by rule. The services of the receiver are a separate
condition. -/
theorem strict_rules (read : action h A B = some a.val) (ok : strictRoots a h k)
    (services : GrantLifts a) : Nonempty (ExactRules a h) := by
  obtain ⟨apart,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rows,written,every⟩ := written_rows rest
  have each (i : A.root.Index) : ∃ u, fits a (steady a) rows k i u :=
    oneRule_fits (List.all_eq_true.mp every i (List.mem_finRange i))
  choose u good using each
  have lifts (i) (D : Query B.root → Prop) :
      Lifts a (fun q => D (a.val.sequent q)) D (A.root.atIndex i).premises
        (instantiate (u i).2 (B.root.atIndex (u i).1).premises) :=
    image_premises (D := fun q => D (a.val.sequent q)) (E := D) (good i) fun p _ goals =>
      Lifts.form read (fun _ ok => Lifts.ask (steady_at read ok) fun _ _ _ _ used => used) p goals 0
  exact ⟨⟨⟨fun i => imageTarget (good i),lifts,distinguished read apart,services⟩,rows,written,
    fun i => image_authorized (good i)⟩⟩

/-! ### Rules beside paths -/

/-- What the receiver gets from a premise once other rules can have become
paths. A judgment, an equation or a path keeps a proof. A step does not,
because its image can be longer. A test is made again on the receiving
terms: an inequality holds if the interpretation keeps its two sides apart,
a freshness test holds if every registered symbol keeps its words, and
either holds when the operands are closed and already pass as they stand. -/
def delivers (a : ActionOf A B) (g : Goal A.root.judgments m) : Bool :=
  steady a g && match g with
  | .step .. => false
  | .apart _ x y => tellsApart a x y ||
      unaltered g && unaltered (a.val.goal g) && Motion.Guard.fixedTest B.root (a.val.goal g)
  | .absent .. => keepsWords a ||
      unaltered g && unaltered (a.val.goal g) && Motion.Guard.fixedTest B.root (a.val.goal g)
  | _ => true

/-- As `strictAt`, but no premise is a single step. -/
def directAt (a : ActionOf A B) (rows : List (String × Atom)) (k : Nat) (i : A.root.Index) : Bool :=
  oneRule a (delivers a) rows k i

/-- No premise of the rule at `i` is a path. -/
def pathless (T : Motion.Theory) (i : T.Index) : Bool :=
  (rootForm T i).any fun p => p.every fun | .path .. => false | _ => true

theorem test_image (read : action h A B = some a.val) {g : Goal A.root.judgments m}
    (test : structural g) (ok : delivers a g)
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call A.root.judgments n))
    (whole : Motion.Typed A.root ⟨n,Γ,hs,g.atSub σ⟩)
    (known : ∃ ok, A.closed ⟨⟨n,Γ,hs,instanceAt σ g⟩,ok⟩) :
    Motion.Established B (a.val.sequent ⟨n,Γ,hs,instanceAt σ g⟩) := by
  obtain ⟨typed,proof⟩ := known
  have rest := (Bool.and_eq_true_iff.mp ok).2
  have fixed_case (plain : unaltered g) (fixed : Motion.Guard.fixedTest B.root (a.val.goal g)) :
      B.closed (a.claim ⟨⟨n,Γ,hs,instanceAt σ g⟩,typed⟩) := by
    refine Program.closed_of_separated ?_
    change Motion.separated (T := B.root) ⟨n,expandCtx a.val.symbols Γ,hs.map a.val.call,
      a.val.goal (instanceAt σ g)⟩
    rw [Motion.Guard.unaltered_at plain,a.val.goal_subst]
    exact Motion.Guard.fixedTest_at fixed _ _ _
  refine ⟨a.property.sequent typed,?_⟩
  cases g with
  | apart t x y =>
    simp only [Bool.or_eq_true,Bool.and_eq_true] at rest
    rcases rest with kept | ⟨⟨plain,_⟩,fixed⟩
    · exact tellsApart.image read kept σ whole typed proof
    · exact fixed_case plain fixed
  | absent x t =>
    simp only [Bool.or_eq_true,Bool.and_eq_true] at rest
    rcases rest with words | ⟨⟨plain,_⟩,fixed⟩
    · exact Program.closed_of_separated
        (absent_preserved words typed ((Program.absence_test typed).mp proof))
    · exact fixed_case plain fixed
  | _ => cases test

theorem delivered_known (read : action h A B = some a.val) {g : Goal A.root.judgments m}
    (ok : delivers a g) (short : ∀ x y, g ≠ .path x y) :
    Transfers a (Motion.Guard.ask g) (Motion.Guard.ask (a.val.goal g)) := by
  refine Lifts.ask (steady_at read (Bool.and_eq_true_iff.mp ok).1) fun σ Γ hs whole given => ?_
  by_cases test : structural g
  · exact test_image read test ok σ Γ hs whole (given.imp fun _ known => known.1)
  · have same : instanceAt σ g = g.atSub σ := by
      cases g <;> first | rfl | exact absurd rfl test
    have kind : plain g := by
      cases g <;> first | rfl | exact absurd rfl test | exact absurd ok (by simp [delivers])
    rw [same] at given ⊢
    have image := plain_input kind (supplies_other short) given
    simpa only [OpenAction.sequent,a.val.goal_subst] using image

theorem delivered_earlier {result : B.Claim → Prop}
    (finish : ∀ q : B.Claim, result q → (∀ x y, Motion.observe q.val ≠ .step x y) → B.closed q)
    (read : action h A B = some a.val) {g : Goal A.root.judgments m}
    (ok : delivers a g) :
    Lifts a (Available a result) (Motion.Established B) (Motion.Guard.ask g)
      (Motion.Guard.ask (a.val.goal g)) := by
  refine Lifts.ask (steady_at read (Bool.and_eq_true_iff.mp ok).1) fun σ Γ hs whole given => ?_
  by_cases test : structural g
  · have active : structural (instanceAt σ g) := by cases g <;> first | rfl | cases test
    exact test_image read test ok σ Γ hs whole (given.imp fun _ known => known.1 active)
  · obtain ⟨typed,_,carried⟩ := given
    refine ⟨a.property.sequent typed,finish (a.claim ⟨_,typed⟩) (carried ?_) ?_⟩
    · cases g <;> first | rfl | exact absurd rfl test
    · intro x y seen
      rw [ActionOf.shape] at seen
      cases g <;> try solve | cases seen
      simp [delivers] at ok

theorem every_and {ds : DependentJudgments.Signature} {P Q : {k : Nat} → Goal ds k → Bool}
    {p : PremiseForm ds m} (one : p.every P) (two : p.every Q) :
    p.every fun g => P g && Q g := by
  induction p with
  | empty => rfl
  | both p q left right =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp two
    exact Bool.and_eq_true_iff.mpr ⟨left a c,right b d⟩
  | goal => exact Bool.and_eq_true_iff.mpr ⟨one,two⟩
  | fresh _ _ ih | assuming _ _ ih | each _ _ _ _ ih | entry _ _ _ ih => exact ih one two

theorem direct_image (read : action h A B = some a.val) (ok : directAt a rows k i)
    (short : pathless A.root i) :
    ∃ t : DirectRule a i (Known a (.any B)) (Motion.Established B),
      authorized rows i t.toRootTarget := by
  obtain ⟨u,good⟩ := oneRule_fits ok
  refine ⟨⟨imageTarget good,image_premises good fun p seen goals => ?_⟩,image_authorized good⟩
  obtain ⟨p',seen',free⟩ := (Option.any_eq_true _ _).mp short
  cases Option.some.inj (seen.symm.trans seen')
  refine Lifts.form read (fun g ok => ?_) p (every_and goals free) 0
  obtain ⟨supplied,other⟩ := Bool.and_eq_true_iff.mp ok
  exact delivered_known read supplied (by rintro x y rfl; cases other)

/-- In an induction where a carried path is one proof of the whole path,
path premises are supplied as well. -/
theorem direct_from {result : B.Claim → Prop}
    (finish : ∀ q : B.Claim, result q → (∀ x y, Motion.observe q.val ≠ .step x y) → B.closed q)
    (read : action h A B = some a.val) (ok : directAt a rows k i) :
    ∃ t : DirectRule a i (Available a result) (Motion.Established B),
      authorized rows i t.toRootTarget := by
  obtain ⟨u,good⟩ := oneRule_fits ok
  exact ⟨⟨imageTarget good,image_premises good fun p _ goals =>
    Lifts.form read (fun _ ok => delivered_earlier finish read ok) p goals 0⟩,image_authorized good⟩

theorem direct_earlier (read : action h A B = some a.val) (ok : directAt a rows k i) :
    ∃ t : DirectRule a i (Earlier a) (Motion.Established B), authorized rows i t.toRootTarget :=
  direct_from (result := Program.Produced B) (fun _ given => given.answer) read ok

/-- An instance of a rule that goes to one rule is again one use of a rule. -/
theorem direct_result (image : DirectRule a i (Earlier a) (Motion.Established B))
    (Γ : Context n) (hs : List (Call A.root.judgments n))
    (σ : Assignment (A.root.atIndex i).size n) :
    let f := Motion.applyAt (A.root.atIndex i) Γ hs σ
    Tasks.Holds A.root.entry (Earlier a) f.obligations →
    ∀ ok, Motion.Result B (a.claim ⟨f.result,ok⟩) :=
  fun used _ => .named (image.at_instance Γ hs σ used)

/-- Some rules have an open derivation as their image and the others one
rule. A rule of the first kind has only judgments, equations and paths to
use. A rule of the second kind can also have tests and scoped premises. -/
def mixedRoots (a : ActionOf A B) (h : Hop) (k : Nat) : Bool :=
  (rewritePairs A h).toOption.any fun rows =>
    (List.finRange A.root.source.sites.length).all fun i =>
      checkAt a rows k i || directAt a rows k i && pathless A.root i

theorem mixed_actions (read : action h A B = some a.val) (ok : mixedRoots a h k)
    (domains : ∀ i, PremiseDomains a i) (permissions : Permissions a) :
    Nonempty (RuleActions a h) := by
  obtain ⟨rows,written,every⟩ := written_rows ok
  refine ⟨⟨rows,written,fun i => ?_,permissions⟩⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp every i (List.mem_finRange i)) with here | here
  · exact .inl ⟨⟨k,here⟩,domains i⟩
  · obtain ⟨direct,short⟩ := Bool.and_eq_true_iff.mp here
    exact .inr (direct_image read direct short)

theorem mixed_images (read : action h A B = some a.val) (formed : B.root.Formed)
    (ok : mixedRoots a h k) (domains : ∀ i, PremiseDomains a i) (permissions : Permissions a) :
    PositiveImages a (.any B) :=
  (mixed_actions read ok domains permissions).elim fun acts => acts.images formed

/-! ### Nothing is refused for lack of search -/

theorem fits_later {u : Motion.Listing.RuleAt B.root (A.root.atIndex i).size}
    (ok : fits a leaf rows k i u) : ∃ l, ∀ n ≥ l, fits a leaf rows n i u := by
  obtain ⟨same,typed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp typed
  obtain ⟨l,later⟩ := (resolves_iff _ _).mp ((replay_iff ..).mp ⟨_,resolves _ _ found⟩)
  exact ⟨l,fun n le => Bool.and_eq_true_iff.mpr
    ⟨same,Option.isSome_iff_exists.mpr (later n le)⟩⟩

theorem oneRule_later {u : Motion.Listing.RuleAt B.root (A.root.atIndex i).size}
    (ok : fits a leaf rows k i u) : ∃ l, ∀ n ≥ l, oneRule a leaf rows n i := by
  obtain ⟨p,passes⟩ := fits_later ok
  obtain ⟨q,listed⟩ := Motion.OpenSearch.available u
  refine ⟨max p q,fun n le => Bool.or_eq_true_iff.mpr (.inr ?_)⟩
  exact List.any_eq_true.mpr ⟨u,listed n (by omega),passes n (by omega)⟩

/-- At large ranks the test passes exactly when values and names are
kept apart and every rule has an instance of one receiving rule as its
image, at any formal arguments. -/
theorem strictRoots_iff : (∃ k, ∀ n ≥ k, strictRoots a h n) ↔
    distinguishes a ∧ ∃ rows, rewritePairs A h = .ok rows ∧
      ∀ i, ∃ u k, fits a (steady a) rows k i u := by
  constructor
  · rintro ⟨k,ok⟩
    obtain ⟨apart,rest⟩ := Bool.and_eq_true_iff.mp (ok k le_rfl)
    obtain ⟨rows,written,every⟩ := written_rows rest
    refine ⟨apart,rows,written,fun i => ?_⟩
    obtain ⟨u,here⟩ := oneRule_fits (List.all_eq_true.mp every i (List.mem_finRange i))
    exact ⟨u,k,here⟩
  · rintro ⟨apart,rows,written,each⟩
    obtain ⟨k,all⟩ := Motion.OpenSearch.commonRank
      (List.finRange A.root.source.sites.length) (fun i n => strictAt a rows n i)
      fun i _ => (each i).elim fun _ ⟨_,ok⟩ => oneRule_later ok
    refine ⟨k,fun n le => Bool.and_eq_true_iff.mpr ⟨apart,?_⟩⟩
    rw [written]
    exact List.all_eq_true.mpr fun i mem => all n le i mem

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
