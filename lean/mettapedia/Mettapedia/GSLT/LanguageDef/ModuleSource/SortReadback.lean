module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports
public import Mettapedia.Data.List.ExceptMapM

/-!
# Reading the sorts of an authored declaration

Each typed declaration determines the very declaration read at that
position. Its parameter telescope and its uses of other declarations
are unchanged. The result includes every scoped hypothesis, including
the ones beneath an assumption, and every explicit type application.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.SortReadback

open Parametric
open ParametricDeclarations
open ParametricImports (moveJudgment moveHypothesis moveRule)
open ParametricDecode (Rule Hypothesis Judgment InstanceAt)
open LbnfDecode (Decode)
open Mettapedia.Data.List (mapM_success_forall₂)

variable {A B C : Type} {H : Sorts} {read : A → Decode B} {write : B → A}

theorem bind_ok {m : Decode A} {next : A → Decode B} {b : B}
    (ok : (m >>= next) = .ok b) : ∃ a, m = .ok a ∧ next a = .ok b := by
  cases m with
  | error msg => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

/-- Each successful read must preserve position and multiplicity. -/
theorem ordered {xs : List A} {ys : List B}
    (h : ∀ a ∈ xs, ∀ b, read a = .ok b → write b = a)
    (ok : xs.mapM read = .ok ys) : ys.map write = xs := by
  have pairs := mapM_success_forall₂ _ _ _ ok
  clear ok
  induction pairs with
  | nil => rfl
  | cons entry _ ih =>
    rw [List.map_cons,h _ (List.mem_cons_self ..) _ entry]
    exact congrArg (List.cons _) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

def Reads (read : A → Decode B) (write : B → A) : Prop :=
  ∀ ⦃a b⦄, read a = .ok b → write b = a

theorem Reads.list (h : Reads read write) : Reads (fun xs => xs.mapM read) (List.map write) :=
  fun _ _ ok => ordered (read := read) (write := write) (fun _ _ _ u => h u) ok

theorem Reads.pair (h : Reads read write) :
    Reads (fun p : C × A => do return (p.1, ← read p.2)) (Prod.map id write) := by
  intro a b ok
  obtain ⟨v,hv,eq⟩ := bind_ok ok
  obtain rfl := Except.ok.inj eq
  simp [Prod.map,h hv]

theorem Reads.fields (h : Reads read write) :
    Reads (field read) (Field.map write) := by
  intro a b ok
  unfold field at ok
  obtain ⟨bs,hb,next⟩ := bind_ok ok
  obtain ⟨t,ht,eq⟩ := bind_ok next
  obtain rfl := Except.ok.inj eq
  simp [Field.map,h.pair.list hb,h ht]

theorem Reads.constructor (h : Reads read write) :
    Reads (constructor read) (Constructor.map write) := by
  intro a b ok
  unfold ParametricDeclarations.constructor at ok
  obtain ⟨fs,hf,next⟩ := bind_ok ok
  obtain ⟨t,ht,eq⟩ := bind_ok next
  obtain rfl := Except.ok.inj eq
  simp [Constructor.map,h.fields.list hf,h ht]

theorem Reads.judgment (h : Reads read write) :
    Reads (judgment read) (moveJudgment write) := by
  intro a b ok
  unfold ParametricDeclarations.judgment at ok
  obtain ⟨xs,hx,next⟩ := bind_ok ok
  obtain ⟨ys,hy,eq⟩ := bind_ok next
  obtain rfl := Except.ok.inj eq
  simp [moveJudgment,Relation.map,h.fields.list hx,h.fields.list hy]

theorem Reads.endpoints (h : Reads read write) :
    Reads (fun p : Option (A × A) => p.mapM fun pair => do
            return (← read pair.1,← read pair.2))
      (Option.map (Prod.map write write)) := by
  intro a b ok
  cases a with
  | none => cases ok; rfl
  | some pair =>
    unfold Option.mapM at ok
    simp only [Functor.map,Except.map] at ok
    obtain ⟨v,hv,eq⟩ := bind_ok ok
    obtain ⟨x,hx,next⟩ := bind_ok hv
    obtain ⟨y,hy,exactly⟩ := bind_ok next
    obtain rfl := Except.ok.inj exactly
    obtain rfl := Except.ok.inj eq
    simp [Prod.map,h hx,h hy]

theorem Reads.hypotheses (h : Reads read write) :
    Reads (hypothesis read) (moveHypothesis write) := by
  intro a
  induction a using ParametricImports.moveHypothesis.induct with
  | case1 => intro _ eq; rw [hypothesis] at eq; cases eq; rw [moveHypothesis]
  | case2 x t body ih =>
    intro _ ok
    rw [hypothesis] at ok
    obtain ⟨v,hv,next⟩ := bind_ok ok
    obtain ⟨ps,hp,eq⟩ := bind_ok next
    obtain rfl := Except.ok.inj eq
    rw [moveHypothesis,h hv,ordered ih hp]
  | case3 g body ih =>
    intro _ ok
    rw [hypothesis] at ok
    obtain ⟨ps,hp,eq⟩ := bind_ok ok
    obtain rfl := Except.ok.inj eq
    rw [moveHypothesis,ordered ih hp]
  | case4 c bs ends l r =>
    intro _ ok
    rw [hypothesis] at ok
    obtain ⟨b,hb,next⟩ := bind_ok ok
    obtain ⟨ts,hts,eq⟩ := bind_ok next
    obtain rfl := Except.ok.inj eq
    rw [moveHypothesis,h.endpoints hb,h.list hts]
  | case5 => intro _ eq; rw [hypothesis] at eq; cases eq; rw [moveHypothesis]
  | case6 c x p ih =>
    intro _ ok
    rw [hypothesis] at ok
    obtain ⟨p,hp,eq⟩ := bind_ok ok
    obtain rfl := Except.ok.inj eq
    rw [moveHypothesis,ih hp]

theorem Reads.application (h : Reads read write) :
    Reads (fun x : InstanceAt A => do
            return InstanceAt.mk x.head x.occurrence (← x.arguments.mapM read))
      (fun a => InstanceAt.mk a.head a.occurrence (a.arguments.map write)) := by
  intro a b ok
  obtain ⟨vs,hv,eq⟩ := bind_ok ok
  obtain rfl := Except.ok.inj eq
  simp [h.list hv]

theorem Reads.rule (h : Reads read write) :
    Reads (ParametricDeclarations.rule read) (moveRule write) := by
  intro a b ok
  unfold ParametricDeclarations.rule at ok
  obtain ⟨ctx,hc,w⟩ := bind_ok ok
  obtain ⟨xs,hx,u⟩ := bind_ok w
  obtain ⟨ps,hp,eq⟩ := bind_ok u
  obtain rfl := Except.ok.inj eq
  simp [moveRule,h.pair.list hc,h.application.list hx,h.hypotheses.list hp]

theorem confirmed (H : Sorts) (V : Type) :
    Reads (confirm (V := V) H) Ty.expr :=
  fun _ _ ok => ((confirm_iff _ _).mp ok).symm

variable {F : Type → Type}

def quoteScheme (move : ∀ {A B}, (A → B) → (F A → F B)) (s : Scheme H F) : Written F :=
  ⟨s.names,s.distinct,move Ty.expr s.body⟩

theorem declaration (H : Sorts)
    (walk : ∀ {A B}, (A → Decode B) → (F A → Decode (F B)))
    (move : ∀ {A B}, (A → B) → (F A → F B))
    (ok : ∀ V, Reads (walk (confirm (V := V) H)) (move Ty.expr)) :
    Reads (check H walk) (quoteScheme move) := by
  intro a b valid
  unfold check at valid
  obtain ⟨t,read,eq⟩ := bind_ok valid
  obtain rfl := Except.ok.inj eq
  simp only [quoteScheme,ok _ read]

theorem terms (H : Sorts) :
    Reads (check H constructor) (quoteScheme Constructor.map) :=
  declaration H _ _ (fun V => (confirmed H V).constructor)

theorem judgments (H : Sorts) :
    Reads (check H judgment) (quoteScheme moveJudgment) :=
  declaration H _ _ (fun V => (confirmed H V).judgment)

theorem rules (H : Sorts) :
    Reads (check H rule) (quoteScheme moveRule) :=
  declaration H _ _ (fun V => (confirmed H V).rule)

/-- Every checked sort tree has a spelling in its own signature.
This direction makes the statement independent of a prior success of
the source reader. -/
def Replays (read : A → Decode B) (write : B → A) : Prop :=
  ∀ b, read (write b) = .ok b

theorem ordered_write {xs : List B}
    (ok : ∀ b ∈ xs, read (write b) = .ok b) :
    (xs.map write).mapM read = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons,List.mapM_cons,ok _ (List.mem_cons_self ..)]
    simp only [bind,Except.bind,tail,pure,Except.pure]

theorem Replays.list (h : Replays read write) :
    Replays (fun xs => xs.mapM read) (List.map write) :=
  fun _ => ordered_write (fun x _ => h x)

theorem Replays.pair (h : Replays read write) :
    Replays (fun p : C × A => do return (p.1, ← read p.2)) (Prod.map id write) := by
  intro b
  simp [Prod.map,h _,bind,Except.bind,pure,Except.pure]

theorem Replays.fields (h : Replays read write) :
    Replays (field read) (Field.map write) := by
  intro b
  simp only [field,Field.map,h.pair.list b.binders,h _]
  rfl

theorem Replays.constructor (h : Replays read write) :
    Replays (constructor read) (Constructor.map write) := by
  intro b
  simp only [ParametricDeclarations.constructor,Constructor.map,h.fields.list _,h _,
    bind,Except.bind,pure,Except.pure]

theorem Replays.judgment (h : Replays read write) :
    Replays (judgment read) (moveJudgment write) := by
  intro b
  simp only [ParametricDeclarations.judgment,moveJudgment,Relation.map,h.fields.list _,
    bind,Except.bind,pure,Except.pure]

theorem Replays.endpoints (h : Replays read write) :
    Replays (fun p : Option (A × A) => p.mapM fun pair => do
            return (← read pair.1,← read pair.2))
      (Option.map (Prod.map write write)) := by
  intro b
  cases b with
  | none => rfl
  | some pair =>
    simp [Prod.map,Option.mapM,h _,bind,Except.bind,pure,Except.pure]

theorem Replays.hypotheses (h : Replays read write) :
    Replays (hypothesis read) (moveHypothesis write) := by
  intro b
  induction b using ParametricImports.moveHypothesis.induct with
  | case1 | case5 => rw [moveHypothesis,hypothesis]; rfl
  | case2 x t body ih =>
    have nested := ordered_write (write := moveHypothesis write) (read := hypothesis read) ih
    simp only [moveHypothesis,hypothesis,nested,h _,bind,Except.bind,pure,Except.pure]
  | case3 g body ih =>
    have nested := ordered_write (write := moveHypothesis write) (read := hypothesis read) ih
    simp only [moveHypothesis,hypothesis,nested,bind,Except.bind,pure,Except.pure]
  | case4 c bs ends l r =>
    simp only [moveHypothesis,hypothesis,h.endpoints ends,h.list bs]
    rfl
  | case6 c x p ih =>
    simp only [moveHypothesis,hypothesis,ih,bind,Except.bind,pure,Except.pure]

theorem Replays.application (h : Replays read write) :
    Replays (fun x : InstanceAt A => do
            return InstanceAt.mk x.head x.occurrence (← x.arguments.mapM read))
      (fun a => InstanceAt.mk a.head a.occurrence (a.arguments.map write)) := by
  intro b
  simp only [h.list _,bind,Except.bind,pure,Except.pure]

theorem Replays.rule (h : Replays read write) :
    Replays (ParametricDeclarations.rule read) (moveRule write) := by
  intro b
  simp only [ParametricDeclarations.rule,moveRule,h.pair.list b.context,h.application.list b.instances,
    h.hypotheses.list b.hypotheses]
  rfl

theorem retyped (H : Sorts) (V : Type) :
    Replays (confirm (V := V) H) Ty.expr :=
  fun _ => (confirm_iff _ _).mpr rfl

theorem recheck (H : Sorts)
    (walk : ∀ {A B}, (A → Decode B) → (F A → Decode (F B)))
    (move : ∀ {A B}, (A → B) → (F A → F B))
    (ok : ∀ V, Replays (walk (confirm (V := V) H)) (move Ty.expr)) :
    Replays (check H walk) (quoteScheme move) := by
  intro t
  simp only [check,quoteScheme,ok _ t.body,bind,Except.bind,pure,Except.pure]

theorem constructors_read (H : Sorts) :
    Replays (check H constructor) (quoteScheme Constructor.map) :=
  recheck H _ _ (fun V => (retyped H V).constructor)

theorem judgments_read (H : Sorts) :
    Replays (check H judgment) (quoteScheme moveJudgment) :=
  recheck H _ _ (fun V => (retyped H V).judgment)

theorem rules_read (H : Sorts) :
    Replays (check H rule) (quoteScheme moveRule) :=
  recheck H _ _ (fun V => (retyped H V).rule)

end Mettapedia.GSLT.LanguageDef.ModuleSource.SortReadback
