module

public import Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
public import Mettapedia.GSLT.Core.ComputationQuotient

/-! # Observing the commits of the demand-transformed bag program

The tag follows the actual rule that fired. Demand and seed rules are
silent. A commit records its new current row, including when that row
equals the old current. A word contains target rows of commits. Its
initial row can be prepended separately by a state observer.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DemandCommitTraces

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (Tm inst)
open RuleSyntax.ComputedConditions (RuleWithCondition RelationStep Relations)
open Uniform.DemandTransformation

abbrev Rule := RuleWithCondition Nat Tm
abbrev Bag := Multiset Expr
variable (R : Relations) (program : List Clause) (moves : List Nat)

inductive Fired : Rule → Bag → Option Expr → Bag → Prop where
  | demand {rule b t} (origin : rule ∈ demandRules program) (firing : RelationStep R rule b t) : Fired rule b none t
  | seed {i b t} (selected : i ∈ moves) (firing : RelationStep R (seedRule i) b t) : Fired (seedRule i) b none t
  | commit {i x y rest} (selected : i ∈ moves) (returned : answer i x y ∈ rest) :
      Fired (commitRule i) (current x ::ₘ rest) (some y) (current y ::ₘ rest)

variable {R program moves}

private theorem commit_real {i : Nat} {x y : Expr} {rest : Bag} (answerIn : answer i x y ∈ rest) :
    RelationStep R (commitRule i) (current x ::ₘ rest) (current y ::ₘ rest) := by
  simpa using (commitRule_fires (R := R) (relation := i) (θ := fun n => if n = 0 then x else y)
    (rest := rest) (by simpa using answerIn))

/-- The tagged events cover every legal firing of each installed rule,
and every event erases to a legal firing of that same rule. -/
theorem firing_iff {rule : Rule} {b t : Bag} :
    (∃ observation, Fired R program moves rule b observation t) ↔
      rule ∈ runRules program moves ∧ RelationStep R rule b t := by
  constructor
  · rintro ⟨_,event⟩
    cases event with
    | demand origin fire => exact ⟨List.mem_append_right _ origin,fire⟩
    | seed selected fire => exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem selected)),fire⟩
    | commit selected answerIn => exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem selected)),
        commit_real answerIn⟩
  · rintro ⟨origin,fire⟩
    simp only [runRules,List.mem_append,List.mem_map] at origin
    rcases origin with (⟨i,selected,rfl⟩ | ⟨i,selected,rfl⟩) | generated
    · exact ⟨none,.seed selected fire⟩
    · obtain ⟨θ,rest,rfl,answerIn,rfl⟩ := commitRule_fired fire
      exact ⟨some (θ 1),.commit selected answerIn⟩
    · exact ⟨none,.demand generated fire⟩

private theorem current_of_mem {x other : Expr} {bag : Bag} (h : AtRow R program x bag)
    (mem : current other ∈ bag) : other = x := by
  obtain ⟨rest,rfl,quiet,_⟩ := h
  rcases Multiset.mem_cons.mp mem with eq | spare
  · exact current_inj.mp eq
  · exact (quiet _ spare other rfl).elim

private theorem current_mem {x : Expr} {b : Bag} (h : AtRow R program x b) : current x ∈ b := by
  obtain ⟨rest,rfl,_,_⟩ := h
  exact Multiset.mem_cons_self _ _

theorem current_unique {x y : Expr} {b : Bag} (hx : AtRow R program x b) (hy : AtRow R program y b) : x = y :=
  current_of_mem hy (current_mem hx)

private theorem preserves_known {rule : Rule} {b t : Bag} {x y : Expr} {o : Option Expr}
    (at_ : AtRow R program x b) (fired : Fired R program moves rule b o t) (kept : current y ∈ t) :
    AtRow R program y t := by
  have h := firing_iff.mp ⟨_,fired⟩
  rcases readStep at_ ⟨rule,h⟩ with unchanged | ⟨z,_,changed⟩
  · exact (current_of_mem unchanged kept).symm ▸ unchanged
  · exact (current_of_mem changed kept).symm ▸ changed

/-- The observed row on a commit is a semantic move. A silent event
retains the old current row. -/
theorem read_firing {rule : Rule} {b t : Bag} {x : Expr} {o : Option Expr}
    (at_ : AtRow R program x b) (fired : Fired R program moves rule b o t) :
    match o with
    | none => AtRow R program x t
    | some y => Moves R program moves x y ∧ AtRow R program y t := by
  cases fired with
  | demand origin fire =>
    have valid := at_.choose_spec.2.2
    obtain ⟨added,rfl,_⟩ := fired_sound origin valid fire
    exact preserves_known (moves := moves) at_ (.demand origin fire) (Multiset.mem_add.mpr (.inr (current_mem at_)))
  | seed selected fire =>
    obtain ⟨θ,_,_,rfl⟩ := readRule_fired fire
    exact preserves_known at_ (.seed selected fire) (Multiset.mem_add.mpr (.inr (current_mem at_)))
  | @commit i a y rest selected returned =>
    have source := current_of_mem at_ (Multiset.mem_cons_self (current a) rest)
    subst x
    have holds := at_.choose_spec.2.2 _ (Multiset.mem_cons_of_mem returned)
    exact ⟨⟨i,selected,holds.1 _ _ _ rfl⟩,preserves_known at_ (.commit selected returned) (Multiset.mem_cons_self _ _)⟩

/-- A silent rule has no consuming pattern, whereas a commit consumes
one current row. This test uses the rule itself and is independent of
equality or inequality of the two current values. -/
theorem silent_iff_take_empty {r : Rule} {b t : Bag} {o : Option Expr} (event : Fired R program moves r b o t) :
    o = none ↔ r.rule.body.take = [] := by
  cases event with
  | demand origin _ =>
    obtain ⟨_,_,_,rfl⟩ := demandRules_read origin
    exact iff_of_true rfl rfl
  | seed _ _ => exact iff_of_true rfl rfl
  | commit _ _ => simp [commitRule]

theorem unique_label {r : Rule} {b t : Bag} {o p : Option Expr} {x : Expr}
    (at_ : AtRow R program x b) (one : Fired R program moves r b o t) (two : Fired R program moves r b p t) : o = p := by
  cases o with
  | none => exact ((silent_iff_take_empty two).mpr ((silent_iff_take_empty one).mp rfl)).symm
  | some y =>
    cases p with
    | none => exact (silent_iff_take_empty one).mpr ((silent_iff_take_empty two).mp rfl)
    | some z => exact congrArg some (current_unique (read_firing at_ one).2 (read_firing at_ two).2)

variable (R program moves) in
inductive Word : Bag → List Expr → Bag → Prop where
  | nil (b : Bag) : Word b [] b
  | silent {r b mid t word} (event : Fired R program moves r b none mid) (rest : Word mid word t) : Word b word t
  | commit {r b mid t y word} (event : Fired R program moves r b (some y) mid) (rest : Word mid word t) : Word b (y::word) t

abbrev RowPath (R : Relations) (program : List Clause) (moves : List Nat) :=
  ComputationQuotient.Split.Trace (fun label x y => Moves R program moves x y ∧ y = label)

theorem read_word {b t : Bag} {x : Expr} {word : List Expr} (at_ : AtRow R program x b)
    (trace : Word R program moves b word t) : ∃ y, RowPath R program moves x word y ∧ AtRow R program y t := by
  induction trace generalizing x with
  | nil => exact ⟨x,.nil _,at_⟩
  | silent ev _ ih => exact ih (read_firing at_ ev)
  | commit ev _ ih =>
    obtain ⟨move,next⟩ := read_firing at_ ev
    obtain ⟨y,tail,final⟩ := ih next
    exact ⟨y,.cons ⟨move,rfl⟩ tail,final⟩

private theorem word_append {a b t : Bag} {s w : List Expr}
    (first : Word R program moves a s b) (second : Word R program moves b w t) : Word R program moves a (s++w) t := by
  induction first with
  | nil => exact second
  | silent e _ ih => exact .silent e (ih second)
  | commit e _ ih => exact .commit e (ih second)

theorem erase_word {a b : Bag} {w : List Expr} (t : Word R program moves a w b) :
    (bagSystem R (runRules program moves)).MultiStep a b := by
  induction t with
  | nil => exact .refl _
  | silent e _ ih | commit e _ ih => exact .step ⟨_,firing_iff.mp ⟨_,e⟩⟩ ih

/-- Every finite bag path admits at least one trace of fired-rule observations. -/
theorem decorate {a b : Bag} (p : (bagSystem R (runRules program moves)).MultiStep a b) :
    ∃ w, Word R program moves a w b := by
  refine multiStep_rec (S := bagSystem R (runRules program moves))
    (fun a b => ∃ w, Word R program moves a w b) (fun _ => ⟨[],.nil _⟩) ?_ p
  rintro src mid dst ⟨r,m,fired⟩ _ ⟨w,rest⟩
  obtain ⟨o,ev⟩ := firing_iff.mpr ⟨m,fired⟩
  cases o with
  | none => exact ⟨w,.silent ev rest⟩
  | some y => exact ⟨y::w,.commit ev rest⟩

private theorem demand_word {b t : Bag} (p : (bagSystem R (demandRules program)).MultiStep b t) :
    Word R program moves b [] t := by
  refine multiStep_rec (S := bagSystem R (demandRules program)) (fun a b => Word R program moves a [] b)
    (fun _ => .nil _) ?_ p
  rintro a mid dst ⟨rule,mem,fire⟩ _ rest
  exact .silent (.demand mem fire) rest

private theorem seed_real (i : Nat) {x : Expr} {bag : Bag} (holds : current x ∈ bag) :
    RelationStep R (seedRule i) bag (demand i x ::ₘ bag) := by
  have step := readRule_fires (R := R) (θ := fun _ => x) (bag := bag) (read := [currentRow (.var 0)])
    (produce := [demandRow i (.var 0)]) (conditions := [])
    (fun q h => by obtain rfl := List.mem_singleton.mp h; simpa using holds)
    (fun _ h => absurd h List.not_mem_nil)
  simpa [seedRule] using step

/-- Seed, derive a genuine answer with only demand rules, and fire the
commit once. There is exactly one symbol in the resulting word. -/
theorem realize_move {x y : Expr} {b : Bag} (at_ : AtRow R program x b) (move : Moves R program moves x y) :
    ∃ t, Word R program moves b [y] t ∧ AtRow R program y t := by
  obtain ⟨i,member,depth,derived⟩ := move
  let seed := demand i x ::ₘ b
  have seeded : Fired R program moves (seedRule i) b none seed := .seed member (seed_real i (current_mem at_))
  have asked : demand i x ∈ seed := Multiset.mem_cons_self _ _
  obtain ⟨answered,route,hit⟩ := answers_reachable depth derived asked
  have quiet : Word R program moves seed [] answered := demand_word route
  obtain ⟨cur,nilWord,atAnswer⟩ := read_word (read_firing at_ seeded) quiet
  cases nilWord
  let rest := atAnswer.choose
  have layout : answered = current x ::ₘ rest := atAnswer.choose_spec.1
  rw [layout] at hit
  have available : answer i x y ∈ rest := (Multiset.mem_cons.mp hit).resolve_left (answer_ne_current _ _ _ _)
  have commit : Fired R program moves (commitRule i) answered (some y) (current y ::ₘ rest) := by
    rw [layout]
    exact .commit member available
  refine ⟨_,.silent seeded (word_append quiet (.commit commit (.nil _))),?_⟩
  exact (read_firing atAnswer commit).2

/-- Every source word is realized from any sound working bag, and every
emitted commit follows a source move. The final row is read independently. -/
theorem trace_iff {x : Expr} {startBag : Bag} (at_ : AtRow R program x startBag) (word : List Expr) (y : Expr) :
    RowPath R program moves x word y ↔ ∃ endBag, Word R program moves startBag word endBag ∧ AtRow R program y endBag := by
  constructor
  · intro path
    induction path generalizing startBag with
    | nil => exact ⟨startBag,.nil _,at_⟩
    | cons first _ ih =>
      obtain ⟨move,rfl⟩ := first
      obtain ⟨middle,one,atMiddle⟩ := realize_move at_ move
      obtain ⟨t,rest,atEnd⟩ := ih atMiddle
      exact ⟨t,word_append one rest,atEnd⟩
  · rintro ⟨endBag,word_,atEnd⟩
    obtain ⟨z,path,also⟩ := read_word at_ word_
    exact (current_unique also atEnd) ▸ path

namespace Occurrences
open RuleSyntax
open RuleSyntax.Presentation.Schematic (SRule SState X E readsAs_unique)
open RuleSyntax.Machines (ReadsBag)
open RuleSyntax.ComputedConditions (specialized rows relationGraph relationStep_iff relations_fragment
  readsBag_forward_determined readsBag_backward_determined makesDetermined_of_writes DeterminedPositive programSystem)

abbrev installed (R : Relations) (p : List Clause) (m : List Nat) :=
  specialized rows (relationGraph R) {r | r ∈ runRules p m}

variable {O : Type} [DecidableEq O]
variable (R program moves)
def Seen (rule : SRule) (s : SState O) : Option Expr → Prop
  | none => rule.body.take = []
  | some y => rule.body.take ≠ [] ∧ ∃ bag, ReadsBag s bag ∧ current y ∈ bag

/-- An actual admitted firing on occurrence identities, classified by
the consumed-pattern list of its selected rule and the unique current
payload read in the result. -/
def Occurs (label : Option Expr) (s t : SState O) : Prop :=
  ∃ g : Firing O E (installed R program moves) s.frame,
    (step X O E (installed R program moves)).Admits (s := s) g ∧ g.result X s = t ∧ Seen g.rule t label

variable {R program moves}
private theorem fragment (moded : ∀ c ∈ program, Moded c) : ∀ r ∈ installed R program moves, DeterminedPositive r :=
  relations_fragment (fun ρ h => (runRules_plain moves ρ h).1)
    (fun ρ h => by rw [(runRules_plain moves ρ h).2]; rfl) (runRules_restricted moded moves)

omit [DecidableEq O] in
private theorem bag_unique {s : SState O} {b b' : Bag} (first : ReadsBag s b) (second : ReadsBag s b') : b = b' :=
  readsAs_unique first.readsAs.1 first.readsAs.2 second.readsAs.2

/-- Authenticate an arbitrary physical firing against a concrete originating
run rule. This includes even physically distinct firings with equal endpoint payloads. -/
theorem read_actual (moded : ∀ c ∈ program, Moded c) {s : SState O} {b : Bag} (read : ReadsBag s b)
    (g : Firing O E (installed R program moves) s.frame)
    (ok : (step X O E (installed R program moves)).Admits (s := s) g) :
    ∃ r label t, Fired R program moves r b label t ∧ ReadsBag (g.result X s) t ∧
      (label = none ↔ g.rule.body.take = []) ∧ ∃ points, g.rule = r.at rows points := by
  have legal := fragment (R := R) (moves := moves) moded g.rule g.member
  obtain ⟨after,concrete,reads⟩ := readsBag_backward_determined read g ok (makesDetermined_of_writes legal.2.2)
  obtain ⟨r,mem,points,len,onGraph,form⟩ := ComputedConditions.mem_specialized.mp g.member
  rw [form] at concrete
  have fired := (relationStep_iff R r b after).mpr ⟨points,len,onGraph,concrete⟩
  obtain ⟨label,event⟩ := firing_iff.mpr ⟨mem,fired⟩
  exact ⟨r,label,after,event,reads,by rw [form]; exact silent_iff_take_empty event,points,form⟩

theorem tag_actual (moded : ∀ c ∈ program, Moded c) {s : SState O} {b : Bag} {x : Expr}
    (read : ReadsBag s b) (at_ : AtRow R program x b) (g : Firing O E (installed R program moves) s.frame)
    (ok : (step X O E (installed R program moves)).Admits (s := s) g) :
    ∃ o, Seen g.rule (g.result X s) o := by
  obtain ⟨_,o,t,event,reads,shape,_⟩ := read_actual moded read g ok
  cases o with
  | none => exact ⟨none,shape.mp rfl⟩
  | some y => exact ⟨some y,fun empty => Option.some_ne_none y (shape.mpr empty),
      t,reads,current_mem (read_firing at_ event).2⟩

theorem step_iff_tagged (moded : ∀ c ∈ program, Moded c) {s t : SState O} {b : Bag} {x : Expr}
    (read : ReadsBag s b) (at_ : AtRow R program x b) :
    (programSystem O (installed R program moves)).Step s t ↔ ∃ o, Occurs R program moves o s t := by
  constructor
  · rintro ⟨g,ok,rfl⟩
    obtain ⟨o,kind⟩ := tag_actual moded read at_ g ok
    exact ⟨o,g,ok,rfl,kind⟩
  · rintro ⟨_,g,ok,rfl,_⟩
    exact ⟨g,ok,rfl⟩

theorem read_occurs (moded : ∀ c ∈ program, Moded c) {s t : SState O} {b : Bag} {x : Expr} {o : Option Expr}
    (read : ReadsBag s b) (at_ : AtRow R program x b) (one : Occurs R program moves o s t) :
    ∃ r b', Fired R program moves r b o b' ∧ ReadsBag t b' := by
  obtain ⟨g,ok,rfl,seen⟩ := one
  obtain ⟨r,label,b',event,reading,shape,_⟩ := read_actual moded read g ok
  cases o with
  | none =>
    obtain rfl : label = none := shape.mpr seen
    exact ⟨r,b',event,reading⟩
  | some y =>
    obtain ⟨takes,other,otherRead,inOther⟩ := seen
    obtain rfl := bag_unique otherRead reading
    cases label with
    | none => exact (takes (shape.mp rfl)).elim
    | some z =>
      obtain rfl : y = z := current_of_mem (read_firing at_ event).2 inOther
      exact ⟨r,_,event,reading⟩

theorem lift_firing [Infinite O] (moded : ∀ c ∈ program, Moded c) {s : SState O} {b t : Bag}
    {x : Expr} {r : Rule} {o : Option Expr} (read : ReadsBag s b) (at_ : AtRow R program x b)
    (event : Fired R program moves r b o t) :
    ∃ next : SState O, Occurs R program moves o s next ∧ ReadsBag next t := by
  obtain ⟨installedRule,legal⟩ := firing_iff.mp ⟨o,event⟩
  obtain ⟨points,len,valid,rewrites⟩ := (relationStep_iff R r b t).mp legal
  have member : r.at rows points ∈ installed R program moves :=
    ComputedConditions.mem_specialized.mpr ⟨r,installedRule,points,len,valid,rfl⟩
  obtain ⟨g,ok,kind,reads⟩ := readsBag_forward_determined member (fragment moded _ member) read rewrites
  refine ⟨g.result X s,⟨g,ok,rfl,?_⟩,reads⟩
  rw [kind]
  cases o with
  | none => exact (silent_iff_take_empty event).mp rfl
  | some y => exact ⟨fun empty => Option.some_ne_none y ((silent_iff_take_empty event).mpr empty),
      t,reads,current_mem (read_firing at_ event).2⟩

/-- Keep the actual occurrence-firing path, erasing only its silent letters. -/
def Observed (R : Relations) (program : List Clause) (moves : List Nat) (s : SState O) (w : List Expr) (t : SState O) : Prop :=
  ∃ tags, ComputationQuotient.Split.Trace (Occurs R program moves) s tags t ∧ tags.filterMap id = w

theorem read_observed (moded : ∀ c ∈ program, Moded c) {s t : SState O} {b : Bag} {x : Expr} {w}
    (read : ReadsBag s b) (at_ : AtRow R program x b) (path : Observed R program moves s w t) :
    ∃ b', Word R program moves b w b' ∧ ReadsBag t b' := by
  obtain ⟨tags,trace,rfl⟩ := path
  induction trace generalizing b x with
  | nil => exact ⟨b,.nil _,read⟩
  | @cons s mid t label tags head tail ih =>
    obtain ⟨r,midBag,event,next⟩ := read_occurs moded read at_ head
    cases label with
    | none =>
      obtain ⟨last,remaining,view⟩ := ih next (read_firing at_ event)
      exact ⟨last,.silent event remaining,view⟩
    | some y =>
      obtain ⟨last,remaining,view⟩ := ih next (read_firing at_ event).2
      exact ⟨last,.commit event remaining,view⟩

theorem lift_word [Infinite O] (moded : ∀ c ∈ program, Moded c) {s : SState O} {b t : Bag} {x : Expr} {w}
    (read : ReadsBag s b) (at_ : AtRow R program x b) (path : Word R program moves b w t) :
    ∃ finish, Observed R program moves s w finish ∧ ReadsBag finish t := by
  induction path generalizing s x with
  | nil => exact ⟨s,⟨[],.nil _,rfl⟩,read⟩
  | silent event _ ih =>
    obtain ⟨mid,one,next⟩ := lift_firing moded read at_ event
    obtain ⟨last,⟨tags,tail,same⟩,reads⟩ := ih next (read_firing at_ event)
    exact ⟨last,⟨none::tags,.cons one tail,same⟩,reads⟩
  | commit event _ ih =>
    obtain ⟨mid,one,next⟩ := lift_firing moded read at_ event
    obtain ⟨last,⟨tags,tail,same⟩,reads⟩ := ih next (read_firing at_ event).2
    exact ⟨last,⟨_::tags,.cons one tail,congrArg (List.cons _) same⟩,reads⟩

theorem trace_iff [Infinite O] (moded : ∀ c ∈ program, Moded c) {s : SState O} {b : Bag} {x : Expr}
    (read : ReadsBag s b) (at_ : AtRow R program x b) (w : List Expr) (y : Expr) :
    RowPath R program moves x w y ↔ ∃ finish t, Observed R program moves s w finish ∧ ReadsBag finish t ∧ AtRow R program y t := by
  constructor
  · intro path
    obtain ⟨t,word_,last⟩ := (DemandCommitTraces.trace_iff at_ w y).mp path
    obtain ⟨finish,obs,view⟩ := lift_word moded read at_ word_
    exact ⟨finish,t,obs,view,last⟩
  · rintro ⟨finish,t,obs,view,last⟩
    obtain ⟨b',word_,other⟩ := read_observed moded read at_ obs
    obtain rfl := bag_unique other view
    exact (DemandCommitTraces.trace_iff at_ w y).mpr ⟨_,word_,last⟩

end Occurrences

namespace Controls

def facts : Relations := fun _ _ _ => False
def idClause : Clause := ⟨0,.var 0,.var 0,[]⟩
private theorem identity_derived (x : Expr) : Derives facts [idClause] 0 x x := by
  apply derives_of_clause (c := idClause) (by simp) (fun _ => x)
  simp [idClause]

def busy (x : Expr) : Nat → Bag
  | 0 => current x ::ₘ {answer 0 x x}
  | n+1 => demand 0 x ::ₘ busy x n

private theorem initial (x : Expr) : AtRow facts [idClause] x (busy x 0) := by
  refine ⟨_,rfl,?_,?_⟩
  · intro e member y
    obtain rfl := Multiset.mem_singleton.mp member
    exact answer_ne_current _ _ _ _
  · intro e member
    rcases Multiset.mem_cons.mp member with rfl | hit
    · exact rowSound_current _
    · obtain rfl := Multiset.mem_singleton.mp hit
      exact rowSound_answer (identity_derived x)

theorem self_commit (x : Expr) :
    Fired facts [idClause] [0] (commitRule 0) (busy x 0) (some x) (busy x 0) ∧
      Word facts [idClause] [0] (busy x 0) [x] (busy x 0) := by
  have event : Fired facts [idClause] [0] (commitRule 0) (busy x 0) (some x) (busy x 0) :=
    .commit (.head _) (Multiset.mem_singleton_self _)
  exact ⟨event,.commit event (.nil _)⟩

private theorem in_busy (x : Expr) : ∀ n, current x ∈ busy x n
  | 0 => Multiset.mem_cons_self _ _
  | n+1 => Multiset.mem_cons_of_mem (in_busy x n)

/-- An enabled commit neither forces a finite scheduler to select it
nor prevents a legal infinite sequence of seed firings. Each seed
adds another occurrence, so these really are bag firings. -/
theorem silent_forever (x : Expr) (n : Nat) :
    Fired facts [idClause] [0] (seedRule 0) (busy x n) none (busy x (n+1)) ∧
    Fired facts [idClause] [0] (commitRule 0) (busy x n) (some x) (busy x n) := by
  refine ⟨.seed (.head _) (seed_real _ (in_busy x n)),?_⟩
  have cached : ∃ rest, busy x n = current x ::ₘ rest ∧ answer 0 x x ∈ rest := by
    induction n with
    | zero => exact ⟨_,rfl,Multiset.mem_singleton_self _⟩
    | succ n ih =>
      obtain ⟨rest,layout,already⟩ := ih
      exact ⟨demand 0 x ::ₘ rest,by rw [busy,layout,Multiset.cons_swap],Multiset.mem_cons_of_mem already⟩
  obtain ⟨rest,layout,available⟩ := cached
  rw [layout]
  exact .commit (.head _) available

theorem valid_stuttering (x : Expr) (n : Nat) : AtRow facts [idClause] x (busy x n) := by
  induction n with
  | zero => exact initial x
  | succ n ih => exact read_firing ih (silent_forever x n).1

/-- The same self-commit is realized by an admitted firing with actual
occurrence identities. Both states read as the same bag. -/
theorem occurrence_self_commit (x : Expr) :
    ∃ s t : RuleSyntax.Presentation.Schematic.SState Nat, RuleSyntax.Machines.ReadsBag s (busy x 0) ∧
      Occurrences.Occurs facts [idClause] [0] (some x) s t ∧ RuleSyntax.Machines.ReadsBag t (busy x 0) := by
  obtain ⟨s,read⟩ := RuleSyntax.Machines.exists_reads (busy x 0)
  have wellModed : ∀ c ∈ [idClause], Moded c := by
    intro c mem
    obtain rfl := List.mem_singleton.mp mem
    exact moded_of_check (by decide +kernel)
  obtain ⟨t,event,reads⟩ := Occurrences.lift_firing wellModed read (initial x) (self_commit x).1
  exact ⟨s,t,read,event,reads⟩

end Controls

end Mettapedia.GSLT.Compilation.DemandCommitTraces
