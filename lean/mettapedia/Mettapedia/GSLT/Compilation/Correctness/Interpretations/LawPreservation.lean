module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionNormalForms
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.DisplayRenaming

/-!
# Interpretations that keep the laws of collections

A language can declare that nested collections of an operator are
spliced and that a constant is its unit. An interpretation preserves
displays if the image of each such operator is an operator on the same
kind of collections, with the image of the unit as its unit, that
splices whenever the first one does. It can rename operators, exchange
them, or send several to one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule CollectionAlgebra)
open ConstantExpansion (Bodies)
open DependentJudgments
open ConstructorNames (collLit unfoldCollLit unfoldCollLit_iff)

namespace DependentJudgments.Motion.Display

variable {T U : Theory} {m n : Nat} {o p : CollectionLaw}

local notation "expand" => ConstantExpansion.expand

/-! ### The laws of a theory -/

/-- The constant of a constructor that takes this number of fields. -/
def head (T : Theory) (fields : Nat) (f : String) : Option DeclName :=
  (constructor T.entry f).bind fun i => if i.before.arity = fields then some i.name else none

private theorem as_vector {k : Nat} {xs : List (Term n)} (size : xs.length = k) :
    ∃ v : Assignment k n, xs = forward v := by
  cases read : vector k xs with
  | some v => exact ⟨v,(vector_iff _ _).mp read⟩
  | none => simp [vector,size] at read

theorem head_one {f : String} {c : DeclName} (found : head T 1 f = some c) (x : Term n) :
    readHead T.entry f [x] = some (.app (.const c) x) := by
  obtain ⟨i,known,same⟩ := Option.bind_eq_some_iff.mp found
  split at same <;> cases same
  rename_i size
  obtain ⟨v,form⟩ := as_vector (xs := [x]) (k := i.before.arity) size.symm
  exact (readHead_iff known _ _).mpr ⟨v,form,invoke_one _ _ _ form⟩

theorem head_none {f : String} {c : DeclName} (found : head T 0 f = some c) :
    readHead T.entry f ([] : List (Term n)) = some (.const c) := by
  obtain ⟨i,known,same⟩ := Option.bind_eq_some_iff.mp found
  split at same <;> cases same
  rename_i size
  obtain ⟨v,form⟩ := as_vector (n := n) (xs := []) (k := i.before.arity) size.symm
  exact (readHead_iff known _ _).mpr ⟨v,form,invoke_none _ _ _ form⟩

def unitOf (T : Theory) (sort : String) : Option String → Option (Option DeclName)
  | none => some none
  | some u =>
    if (declared T).any fun c => c.label == u && c.category == sort && c.params.isEmpty then
      (head T 0 u).map some else none

/-- The law that a grammar rule declares for its operator. -/
def lawOf (T : Theory) (r : GrammarRule) : Option CollectionLaw :=
  match r.algebra?, r.bareParams with
  | some law, [.simple _ (.collection k (.base a))] =>
    if r.category == a then
      match types T.entry a, head T 1 r.label, unitOf T a law.unit with
      | some element, some carrier, some unit => some ⟨k,element,carrier,law.flatten,unit⟩
      | _, _, _ => none
    else none
  | _, _ => none

private theorem exposed_eq {r : GrammarRule} {law : CollectionAlgebra}
    (carrier : head T 1 r.label = some o.carrier) (flatten : law.flatten = o.flatten) (x : Term n) :
    exposed T r law o.kind (liftClosed o.element) x = o.expose x := by
  unfold exposed CollectionLaw.expose
  rw [flatten]
  cases o.flatten with
  | false => rfl
  | true =>
    cases x with
    | app f ys =>
      by_cases same : f = .const o.carrier
      · subst same
        simp only [head_one carrier,CollectionLaw.members?]
        cases unfoldCollLit ys with
        | none => rfl
        | some v =>
          obtain ⟨l,t,zs⟩ := v
          by_cases fits : o.kind = l ∧ liftClosed o.element = t
          · simp [fits]
          · simp [fits]
      · have other : o.members? (.app f ys) = none := by
          cases found : o.members? (.app f ys) with
          | none => rfl
          | some zs => exact absurd (Tm.app.inj (CollectionLaw.members_iff.mp found)).1 same
        have apart : some (Tm.app (.const o.carrier) ys) ≠ some (.app f ys) :=
          fun h => same (Tm.app.inj (Option.some.inj h)).1.symm
        simp [head_one carrier,apart,other]
    | _ => rfl

private theorem collapsed_eq {r : GrammarRule} {law : CollectionAlgebra}
    (carrier : head T 1 r.label = some o.carrier) (flatten : law.flatten = o.flatten)
    (xs : List (Term n)) :
    collapsed T r law o.kind (liftClosed o.element) xs o.neutral = o.reduced xs := by
  unfold collapsed CollectionLaw.reduced
  have core : (xs.flatMap (exposed T r law o.kind (liftClosed o.element))).filter
      (fun x => o.neutral != some x) = o.core xs := by
    rw [show exposed T r law o.kind (liftClosed (n := n) o.element) = o.expose from
      funext (exposed_eq carrier flatten)]
    rfl
  simp only [core,flatten,head_one carrier]
  rcases o.core xs with _ | ⟨x,_ | ⟨y,ys⟩⟩
  · rfl
  · by_cases yes : o.flatten
    · simp [yes]
    · by_cases same : [x] = xs
      · subst same; simp [yes]
      · simp [yes,same,CollectionLaw.collection]
  · by_cases same : x :: y :: ys = xs
    · subst same; simp
    · simp [same,CollectionLaw.collection]

/-- The reduction of the theory by a grammar rule is the use of its law. -/
theorem reduce_iff {r : GrammarRule} (read : lawOf T r = some o) {x z : Term n} :
    reduceCarrier T r x = some z ↔ ∃ xs, x = o.collection xs ∧ o.reduced xs = some z := by
  unfold lawOf at read
  split at read <;> try contradiction
  rename_i law _ k a known shape
  split at read <;> try contradiction
  rename_i sort
  split at read <;> try contradiction
  rename_i element carrier unit typed op neutral
  cases read
  have last (xs : List (Term n)) := collapsed_eq (n := n) (T := T) (r := r) (law := law)
    (o := ⟨k,element,carrier,law.flatten,unit⟩) op rfl xs
  constructor
  · intro one
    unfold reduceCarrier at one
    rw [known] at one
    dsimp only at one
    rw [shape] at one
    dsimp only at one
    obtain ⟨_,_,one⟩ := Option.bind_eq_some_iff.mp one
    split at one <;> try contradiction
    obtain ⟨_,whole,read⟩ := Option.bind_eq_some_iff.mp one
    clear one
    obtain ⟨⟨j,t,xs⟩,seen,kinds⟩ := Option.bind_eq_some_iff.mp read
    clear read
    obtain ⟨_,same,sorts⟩ := Option.bind_eq_some_iff.mp kinds
    clear kinds
    obtain ⟨_,again,types⟩ := Option.bind_eq_some_iff.mp sorts
    clear sorts
    obtain ⟨_,fits,rest⟩ := Option.bind_eq_some_iff.mp types
    clear types
    obtain rfl := Option.some.inj (typed.symm.trans again)
    obtain rfl : j = k := beq_iff_eq.mp ((Option.guard_eq_some' _).mp same)
    obtain rfl : t = liftClosed element := (Option.guard_eq_some' _).mp fits
    have form := (Option.guard_eq_some' _).mp whole
    obtain rfl := ConstructorNames.unfoldCollLit_eq seen
    rw [head_one op] at form
    refine ⟨xs,(Option.some.inj form).symm,?_⟩
    rw [← last]
    cases given : law.unit with
    | none =>
      rw [given] at rest neutral
      cases neutral
      obtain ⟨_,unit,goal⟩ := Option.bind_eq_some_iff.mp rest
      cases unit
      exact goal
    | some u =>
      rw [given] at rest neutral
      simp only [unitOf] at neutral
      split at neutral <;> try contradiction
      obtain ⟨d,named,constant⟩ := Option.map_eq_some_iff.mp neutral
      cases constant
      obtain ⟨_,shown,next⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,unit⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_,unit,goal⟩ := Option.bind_eq_some_iff.mp unit
      cases unit
      obtain rfl := Option.some.inj ((head_none named).symm.trans shown)
      exact goal
  · rintro ⟨xs,rfl,one⟩
    rw [← last] at one
    unfold reduceCarrier
    rw [known]
    dsimp only
    rw [shape]
    dsimp only
    refine Option.bind_eq_some_iff.mpr ⟨(),(Option.guard_eq_some' _).mpr sort,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),(Option.guard_eq_some' _).mpr (head_one op _),?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(k,liftClosed element,xs),unfoldCollLit_iff.mpr rfl,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),(Option.guard_eq_some' _).mpr (beq_self_eq_true k),?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨element,typed,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),(Option.guard_eq_some' _).mpr rfl,?_⟩
    cases given : law.unit with
    | none =>
      rw [given] at neutral
      cases neutral
      exact Option.bind_eq_some_iff.mpr ⟨none,rfl,one⟩
    | some u =>
      rw [given] at neutral
      simp only [unitOf] at neutral
      split at neutral <;> try contradiction
      rename_i present
      obtain ⟨d,named,rest⟩ := Option.map_eq_some_iff.mp neutral
      cases rest
      refine Option.bind_eq_some_iff.mpr ⟨.const d,head_none named,?_⟩
      refine Option.bind_eq_some_iff.mpr ⟨(),(Option.guard_eq_some' _).mpr present,?_⟩
      exact Option.bind_eq_some_iff.mpr ⟨some (.const d),rfl,one⟩

theorem applies {r : GrammarRule} (source : r ∈ declared T) (read : lawOf T r = some o) :
    o.Applies T :=
  fun xs _ one => .collapse source ((reduce_iff read).mpr ⟨xs,rfl,one⟩) (.same _)

/-- The operator, the element sort and the unit of each declared law
are constants of the theory. -/
def lawsRead (T : Theory) : Bool :=
  (declared T).all fun r => r.algebra?.isNone || (lawOf T r).isSome

theorem lawsRead_of_plain (plain : plainTerms T) : lawsRead T :=
  List.all_eq_true.mpr fun r source =>
    Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp plain r source))

theorem lawsRead.law (read : lawsRead T) {r : GrammarRule} (source : r ∈ declared T)
    {x z : Term n} (one : reduceCarrier T r x = some z) :
    ∃ o xs, lawOf T r = some o ∧ x = o.collection xs ∧ o.reduced xs = some z := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp read r source) with none | found
  · rw [Option.isNone_iff_eq_none] at none
    simp [reduceCarrier,none] at one
  · obtain ⟨o,found⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨xs,form,law⟩ := (reduce_iff found).mp one
    exact ⟨o,xs,found,form,law⟩

/-! ### Images of laws -/

/-- The second law is one for the image of the first operator, and is at
least as strong. -/
def CollectionLaw.sent (b : Bodies Tower.Head) (o p : CollectionLaw) : Bool :=
  decide (o.kind = p.kind) && decide (expand b o.element = p.element) &&
  decide (b o.carrier = .const p.carrier) && (!o.flatten || p.flatten) &&
  o.unit.all fun e => p.unit.any fun d => decide (b e = .const d)

/-- Each law of the first theory has an image in the second. -/
def lawsSent (b : Bodies Tower.Head) (T U : Theory) : Bool :=
  (declared T).all fun r => r.algebra?.isNone || (lawOf T r).any fun o =>
    (declared U).any fun s => (lawOf U s).any (o.sent b)

theorem lawsSent_of_plain (b : Bodies Tower.Head) (plain : plainTerms T) : lawsSent b T U :=
  List.all_eq_true.mpr fun r source =>
    Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp plain r source))

variable {b : Bodies Tower.Head}

theorem lawsSent.read (sent : lawsSent b T U) : lawsRead T := by
  refine List.all_eq_true.mpr fun r source => ?_
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp sent r source) with none | found
  · exact Bool.or_eq_true_iff.mpr (.inl none)
  · exact Bool.or_eq_true_iff.mpr (.inr (Option.isSome_of_any found))

theorem lawsSent.image (sent : lawsSent b T U) {r : GrammarRule} (source : r ∈ declared T)
    {x z : Term n} (one : reduceCarrier T r x = some z) :
    ∃ (o p : CollectionLaw) (xs : List (Term n)), x = o.collection xs ∧ o.reduced xs = some z ∧
      o.sent b p ∧ p.Applies U := by
  obtain ⟨o,xs,read,form,law⟩ := lawsRead.law (lawsSent.read sent) source one
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp sent r source) with none | found
  · rw [Option.isNone_iff_eq_none] at none
    simp [reduceCarrier,none] at one
  · rw [read,Option.any_some] at found
    obtain ⟨s,target,found⟩ := List.any_eq_true.mp found
    obtain ⟨p,found,same⟩ := (Option.any_eq_true _ _).mp found
    exact ⟨o,p,xs,form,law,same,applies target found⟩

theorem CollectionLaw.sent.sends (fixed : FixedHeads b) (same : o.sent b p) :
    CollectionLaw.Sends (expand b : Term n → Term n) o p := by
  simp only [CollectionLaw.sent,Bool.and_eq_true,decide_eq_true_eq] at same
  obtain ⟨⟨⟨⟨kind,element⟩,carrier⟩,flatten⟩,unit⟩ := same
  refine ⟨fun xs => ?_,fun e named => ?_,fun yes => ?_⟩
  · simp only [CollectionLaw.collection,ConstantExpansion.expand,carrier,fixed.collection,
      ConstantExpansion.expand_liftClosed,element,kind]
    rfl
  · obtain ⟨d,here,rfl⟩ := Option.map_eq_some_iff.mp named
    rw [here] at unit
    obtain ⟨d',there,image⟩ := (Option.any_eq_true _ _).mp unit
    simp only [CollectionLaw.neutral,there,Option.map_some,ConstantExpansion.expand,
      of_decide_eq_true image]
    rfl
  · simpa [yes] using flatten

theorem CollectionLaw.sends_renamed (o : CollectionLaw) (ρ : Ren n m) :
    CollectionLaw.Sends (rename ρ) o o := by
  refine ⟨fun xs => ?_,fun e named => ?_,id⟩
  · have literal := ConstructorNames.subst_collLit (renSub ρ) o.kind (liftClosed o.element) xs
    simp only [show subst (renSub ρ) = (rename ρ : Term n → Term m) from
      funext (subst_renSub ρ),rename_liftClosed] at literal
    simp only [CollectionLaw.collection,rename,literal]
  · obtain ⟨d,here,rfl⟩ := Option.map_eq_some_iff.mp named
    simp only [CollectionLaw.neutral,here]
    rfl

private theorem map_members {α β : Type} (f : α → β) {xs ys : List α}
    (mem : ∀ x, x ∈ xs ↔ x ∈ ys) : ∀ x, x ∈ xs.map f ↔ x ∈ ys.map f := by
  intro x
  simp only [List.mem_map,mem]

private theorem literal_renamed (ρ : Ren n m) (k : CollType) (a : Term n) (xs : List (Term n)) :
    rename ρ (collLit k a xs) = collLit k (rename ρ a) (xs.map (rename ρ)) := by
  simpa only [show subst (renSub ρ) = (rename ρ : Term n → Term m) from funext (subst_renSub ρ)] using
    ConstructorNames.subst_collLit (renSub ρ) k a xs

/-- Displays are preserved if every law has an image. -/
theorem Related.sent (sent : lawsSent b T U) (fixed : FixedHeads b) {x y : Term n}
    (h : Related T x y) : Related U (expand b x) (expand b y) := by
  induction h with
  | computation proof =>
    exact .computation (ConstantExpansion.conv_expand (source := Tower.rules.computation) b
      (fun bad => bad.elim) proof)
  | same => exact .same _
  | trans _ _ l r => exact .trans l r
  | symm _ ih => exact .symm ih
  | app _ _ l r => exact .app l r
  | lam _ ih => exact .lam ih
  | bag a perm => rw [fixed.collection,fixed.collection]; exact .bag _ (perm.map _)
  | set a mem => rw [fixed.collection,fixed.collection]; exact .set _ (map_members _ mem)
  | collapse source one _ ih =>
    obtain ⟨o,p,xs,rfl,law,same,applied⟩ := lawsSent.image sent source one
    exact .trans ((CollectionLaw.sent.sends fixed same).reduced applied law) ih

/-- Displays are stable under a change of variables, also when two
variables become equal. -/
theorem Related.moved (read : lawsRead T) (ρ : Ren n m) {x y : Term n}
    (h : Related T x y) : Related T (rename ρ x) (rename ρ y) := by
  induction h generalizing m with
  | computation h => exact .computation (h.renameTerms ρ)
  | same => exact .same _
  | trans _ _ l r => exact .trans (l ρ) (r ρ)
  | symm _ ih => exact .symm (ih ρ)
  | app _ _ l r => exact .app (l ρ) (r ρ)
  | lam _ ih => rw [rename,rename]; exact .lam (ih _)
  | bag a perm => rw [literal_renamed,literal_renamed]; exact .bag _ (perm.map _)
  | set a mem => rw [literal_renamed,literal_renamed]; exact .set _ (map_members _ mem)
  | collapse source one _ ih =>
    obtain ⟨o,xs,found,rfl,law⟩ := lawsRead.law read source one
    exact .trans ((o.sends_renamed ρ).reduced (applies source found) law) (ih ρ)

/-- The images can be put into any context made of applications and
abstractions. -/
theorem Related.placed (sent : lawsSent b T U) (fixed : FixedHeads b) (v : Term m)
    (allowed : contextTerm v) {σ τ : Assignment m n} (each : ∀ i, Related T (σ i) (τ i)) :
    Related U (subst (fun i => expand b (σ i)) v) (subst (fun i => expand b (τ i)) v) := by
  induction v generalizing n with
  | var i => exact (each i).sent sent fixed
  | app f x l r =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp allowed
    exact .app (l left each) (r right each)
  | lam u ih =>
    rw [subst,subst,← ConstantExpansion.expand_liftSub,← ConstantExpansion.expand_liftSub]
    refine .lam (ih allowed ?_)
    intro i
    cases i using Fin.cases with
    | zero => exact .same _
    | succ i => exact (each i).moved (lawsSent.read sent) wk
  | _ =>
    apply Related.same_of_substitution
    exact of_decide_eq_true allowed

#print axioms reduce_iff
#print axioms Related.sent
#print axioms Related.placed

end DependentJudgments.Motion.Display

namespace FamilyReading.Receiving

open IndCompiler.Contextual
open Motion.Display (Related plainTerms lawsSent lawsSent_of_plain)

variable {A B : Program} {a : ActionOf A B} {n : Nat}

/-- Each law that the source declares for an operator on collections is
also declared, in the target, for the image of that operator. -/
def keepsLaws (a : ActionOf A B) : Bool := lawsSent a.val.symbols A.root B.root

/-- Without such laws nothing has to be kept. -/
theorem keepsLaws_of_plain (plain : plainTerms A.root) : keepsLaws a :=
  lawsSent_of_plain _ plain

theorem DisplayAction.fields (f : DisplayAction a) (laws : keepsLaws a)
    {x y : Call A.root.judgments n} (matched : x.index = y.index)
    (all : ∀ p ∈ (forward x.values).zip (forward y.values), Related A.root p.1 p.2) :
    ∀ p ∈ (forward (a.val.call x).values).zip (forward (a.val.call y).values),
      Related B.root p.1 p.2 := by
  obtain ⟨i,xs⟩ := x
  obtain ⟨j,ys⟩ := y
  change i = j at matched
  subst j
  intro p inList
  obtain ⟨l,rfl⟩ := Renames.pairs.mp inList
  exact Related.placed laws f.fixed _ (f.ports i l) fun slot => all _ (Renames.pairs.mpr ⟨slot,rfl⟩)

/-- An interpretation that keeps the laws preserves displays. -/
theorem DisplayAction.shows (f : DisplayAction a) (laws : keepsLaws a) (x y : A.Claim)
    (shown : Program.Shows y x) : Program.Shows (a.claim y) (a.claim x) := by
  obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := y
  obtain ⟨v,formed⟩ := x
  obtain ⟨fuel,seen⟩ := shown
  obtain ⟨h,ks,ps,rfl,facts,same,all⟩ := Motion.Display.agrees_sound A.root seen
  have mapped : ∀ q, q ∈ hs.map a.val.call ↔ q ∈ ks.map a.val.call := by
    intro q
    simp only [List.mem_map,facts]
  suffices next : ∃ zs, Motion.fields (a.val.goal g) (a.val.goal h) = some zs ∧
      ∀ p ∈ zs, Related B.root p.1 p.2 by
    obtain ⟨zs,compared,each⟩ := next
    exact Motion.Display.agrees_complete _ mapped compared each
  cases g <;> cases h <;> try contradiction
  case judgment.judgment x y =>
    simp only [Motion.fields] at same
    split at same
    · rename_i eq
      cases same
      have index : (a.val.call x).index = (a.val.call y).index :=
        congrArg (fun i => (a.val.ports i).index) eq
      simp only [OpenAction.goal,Motion.fields,index,↓reduceIte]
      exact ⟨_,rfl,f.fields laws eq all⟩
    · contradiction
  all_goals
    simp only [Motion.fields,Option.some.injEq] at same
    subst ps
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at all
    simp only [OpenAction.goal,OpenAction.endpoint,Motion.fields,Option.some.injEq,
      exists_eq_left',List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    repeat' apply And.intro
    all_goals (apply Related.sent laws f.fixed; tauto)

theorem Renames.shows {ρ : DeclName → DeclName} (f : Renames a ρ) (laws : keepsLaws a)
    (x y : A.Claim) (shown : Program.Shows y x) : Program.Shows (a.claim y) (a.claim x) := by
  refine DisplayAction.shows ⟨fun k => ?_,fun i j => ?_⟩ laws x y shown
  · simp only [f.symbols,(f.literals k).1,(f.literals k).2,and_self]
  · obtain ⟨v,same⟩ := f.ports i j
    rw [same]
    rfl

#print axioms DisplayAction.shows
#print axioms Renames.shows

end FamilyReading.Receiving
end Mettapedia.GSLT.Compilation.Correctness
