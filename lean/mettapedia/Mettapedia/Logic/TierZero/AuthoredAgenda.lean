module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.IndexedOccurrences
public import Mettapedia.Logic.Derivation

/-! # Generating agenda control from inference clauses

A source clause contains a conclusion and an ordered vector of premises in
guest syntax. Every occurrence uses one substitution admitted by its source clause. Contexts and their
premise-local extensions can be arguments of a judgment. Lowering constructs
root rewrite templates for the agenda and one finish rule for the whole module.
The continuation variable has a separate sort from guest variables.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.AuthoredAgenda
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels)
universe u v w

structure Clause (P : Type u) (S : Type w) where
  conclusion : P
  premises : List P
  enabled : S → Bool

inductive State (J : Type v) where
  | running (goals : List J)
  | done
  deriving DecidableEq, Repr

inductive Template (P : Type u) where
  | closed (head : List P)
  | openTail (head : List P)
  | done
  deriving DecidableEq, Repr

structure Rule (P : Type u) (S : Type w) where
  left : Template P
  right : Template P
  enabled : S → Bool

variable {P : Type u} {J : Type v} {S : Type w}

def fill (applySub : S → P → J) (σ : S) (tail : List J) : Template P → State J
  | .closed head => .running (head.map (applySub σ))
  | .openTail head => .running (head.map (applySub σ) ++ tail)
  | .done => .done

def lower (c : Clause P S) : Rule P S :=
  ⟨.openTail [c.conclusion],.openTail c.premises,c.enabled⟩

def compile (clauses : List (Clause P S)) : List (Rule P S) :=
  ⟨.closed [],.done,fun _ => true⟩ :: clauses.map lower

/-- Generic root rewriting uses the same substitution and tail on both sides. -/
def Rewrites (applySub : S → P → J) (program : List (Rule P S)) (x y : State J) :=
  ∃ r ∈ program, ∃ σ tail, r.enabled σ = true ∧ fill applySub σ tail r.left = x ∧ fill applySub σ tail r.right = y

/-- Independent instance relation for the source inference problem. -/
def Instance (applySub : S → P → J) (cs : List (Clause P S)) (children : List J) (parent : J) :=
  ∃ c ∈ cs, ∃ σ, c.enabled σ = true ∧ c.premises.map (applySub σ) = children ∧ applySub σ c.conclusion = parent

abbrev Provable (applySub : S → P → J) (cs : List (Clause P S)) := Mettapedia.Logic.Derives (Instance applySub cs)

private abbrev Steps (sub : S → P → J) (cs : List (Clause P S)) :=
  Relation.ReflTransGen (Rewrites sub (compile cs))

private theorem run_prefix (sub : S → P → J) (cs : List (Clause P S)) (goals tail : List J)
    (can : ∀ q ∈ goals, ∀ rest, Steps sub cs (.running (q :: rest)) (.running rest)) :
    Steps sub cs (.running (goals ++ tail)) (.running tail) := by
  induction goals with
  | nil => exact .refl
  | cons j js ih =>
    exact (can j List.mem_cons_self (js ++ tail)).trans (ih (fun q h => can q (List.mem_cons_of_mem _ h)))

private theorem run_goal (sub : S → P → J) (cs : List (Clause P S)) {j : J}
    (proof : Provable sub cs j) (tail : List J) :
    Steps sub cs (.running (j :: tail)) (.running tail) := by
  induction proof generalizing tail with
  | node ps j rule _ ih =>
    obtain ⟨c,m,σ,enabled,hps,hj⟩ := rule
    have expand : Rewrites sub (compile cs) (.running (j :: tail)) (.running (ps ++ tail)) :=
      ⟨lower c,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,m,rfl⟩),σ,tail,enabled,
        by simp [lower,fill,hj],by simp [lower,fill,hps]⟩
    exact (Relation.ReflTransGen.single expand).trans (run_prefix sub cs ps tail ih)

private def Valid (sub : S → P → J) (cs : List (Clause P S)) : State J → Prop
  | .done => True
  | .running gs => ∀ j ∈ gs, Provable sub cs j

private theorem back {sub : S → P → J} {cs : List (Clause P S)} {x y : State J}
    (step : Rewrites sub (compile cs) x y) (good : Valid sub cs y) : Valid sub cs x := by
  obtain ⟨r,m,σ,tail,enabled,rfl,rfl⟩ := step
  rcases List.mem_cons.mp m with rfl | m
  · simp [Valid,fill]
  · obtain ⟨c,member,rfl⟩ := List.mem_map.mp m
    change ∀ j ∈ c.premises.map (sub σ) ++ tail, _ at good
    change ∀ j ∈ sub σ c.conclusion :: tail, _
    intro j h
    rcases List.mem_cons.mp h with rfl | h
    · exact .node (c.premises.map (sub σ)) _ ⟨c,member,σ,enabled,rfl,rfl⟩
        (fun q hq => good q (List.mem_append_left _ hq))
    · exact good j (List.mem_append_right _ h)

/-- For any finite clause catalogue and every initial agenda, some generated
run reaches the final state exactly when every requested judgment follows.
The empty substitution supplies the variable-free finish rule. -/
theorem compiled_iff [Nonempty S] (sub : S → P → J) (cs : List (Clause P S)) (goals : List J) :
    Relation.ReflTransGen (Rewrites sub (compile cs)) (.running goals) .done ↔
      ∀ j ∈ goals, Provable sub cs j := by
  constructor
  · intro run
    have sound {x y : State J} (h : Steps sub cs x y) : Valid sub cs y → Valid sub cs x := by
      induction h with
      | refl => exact id
      | tail _ step ih => exact fun valid => ih (back step valid)
    exact sound run trivial
  · intro proven
    induction goals with
    | nil =>
      obtain ⟨σ⟩ := ‹Nonempty S›
      exact .single ⟨_,List.mem_cons_self,σ,[],rfl,rfl,rfl⟩
    | cons j rest ih =>
      exact (run_goal sub cs (proven j List.mem_cons_self) rest).trans
        (ih (fun q h => proven q (List.mem_cons_of_mem _ h)))

/-- Each generated root rewrite can run as one consuming Transform firing.
The sole agenda occurrence is replaced atomically by the successor agenda. -/
theorem one_transform_iff [DecidableEq J] (sub : S → P → J)
    (program : List (Rule P S)) (x y : State J)
    (world : Configuration (State J) (IndexedOccurrences.Occurrence (State J)))
    (consistent : (GroundAtomEffects.action (State J)).Consistent world.equations)
    (initial : labels IndexedOccurrences.label world.present = {x}) :
    Rewrites sub program x y ↔
      ∃ r ∈ program, ∃ σ tail next, r.enabled σ = true ∧ Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step (GroundAtomEffects.action (State J)) IndexedOccurrences.label
        ⟨[fill sub σ tail r.left],[],[],[],[fill sub σ tail r.right]⟩ world next ∧
        labels IndexedOccurrences.label next.present = {y} := by
  constructor
  · rintro ⟨r,m,σ,tail,enabled,left,right⟩
    let raw : RuleInstance (State J) := ⟨[fill sub σ tail r.left],[],[],[],[fill sub σ tail r.right]⟩
    have can : ∃ next, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
        (GroundAtomEffects.action (State J)) IndexedOccurrences.label raw world next ∧
        labels IndexedOccurrences.label next.present = {y} := by
      apply (GroundAtomEffects.step_exists_iff _ _ raw consistent IndexedOccurrences.supply _).mpr
      simp only [raw,initial,left,right]
      exact ⟨⟨by simp,by simp,(by intro _ h; cases h),(by intro _ h; cases h)⟩,
        by simp [GroundAtomEffects.output]⟩
    obtain ⟨next,h,got⟩ := can
    exact ⟨r,m,σ,tail,next,enabled,h,got⟩
  · rintro ⟨r,m,σ,tail,next,enabled,step,gives⟩
    obtain ⟨allowed,output⟩ := (GroundAtomEffects.step_exists_iff _ _ _ consistent
      IndexedOccurrences.supply _).mp ⟨next,step,gives⟩
    have took := allowed.takes
    rw [initial] at took
    have left : fill sub σ tail r.left = x := by simpa using took
    rw [initial] at output
    have right : y = fill sub σ tail r.right := by simpa [GroundAtomEffects.output,left] using output
    exact ⟨r,m,σ,tail,enabled,left,right.symm⟩

abbrev World (J : Type v) := Configuration (State J) (IndexedOccurrences.Occurrence (State J))

/-- The installed program checks a single atomic replacement in the same live
configuration. Its rules do not inspect a source proof. -/
def InstalledStep [DecidableEq J] (sub : S → P → J) (program : List (Rule P S))
    (before after : World J) := ∃ r ∈ program, ∃ σ tail, r.enabled σ = true ∧
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
        (GroundAtomEffects.action (State J)) IndexedOccurrences.label
        ⟨[fill sub σ tail r.left],[],[],[],[fill sub σ tail r.right]⟩ before after

private theorem realize_run [DecidableEq J] (sub : S → P → J) (pg : List (Rule P S))
    {x y : State J} (steps : Relation.ReflTransGen (Rewrites sub pg) x y) (before : World J)
    (ok : (GroundAtomEffects.action _).Consistent before.equations)
    (rep : labels IndexedOccurrences.label before.present = {x}) :
    ∃ after, Relation.ReflTransGen (InstalledStep sub pg) before after ∧
      (GroundAtomEffects.action _).Consistent after.equations ∧ labels IndexedOccurrences.label after.present = {y} := by
  induction steps with
  | refl => exact ⟨before,.refl,ok,rep⟩
  | tail _ step ih =>
    obtain ⟨mid,path,consistent,atMid⟩ := ih
    obtain ⟨r,m,σ,tail,after,enabled,fires,endWorld⟩ := (one_transform_iff sub pg _ _ mid consistent atMid).mp step
    exact ⟨after,path.tail ⟨r,m,σ,tail,enabled,fires⟩,fires.consistent,endWorld⟩

private theorem reflect_run [DecidableEq J] (sub : S → P → J) (pg : List (Rule P S))
    {x : State J} {before after : World J} (steps : Relation.ReflTransGen (InstalledStep sub pg) before after)
    (rep : labels IndexedOccurrences.label before.present = {x}) :
    ∃ y, Relation.ReflTransGen (Rewrites sub pg) x y ∧ labels IndexedOccurrences.label after.present = {y} := by
  induction steps with
  | refl => exact ⟨x,.refl,rep⟩
  | tail _ step ih =>
    obtain ⟨y,path,atMid⟩ := ih
    obtain ⟨r,m,σ,tail,enabled,picked,valid,rfl⟩ := step
    have took := (GroundAtomEffects.admits_of_valid valid).takes
    rw [atMid] at took
    have head : fill sub σ tail r.left = y := by simpa using took
    refine ⟨fill sub σ tail r.right,path.tail ⟨r,m,σ,tail,enabled,head,rfl⟩,?_⟩
    rw [GroundAtomEffects.output_of_valid valid,atMid]
    simp [GroundAtomEffects.output,head]

/-- End-to-end agenda adequacy on ordinary Transform configurations, starting
from any consistent physical representation of the initial agenda. -/
theorem observation_iff [Nonempty S] [DecidableEq J] (sub : S → P → J) (cs : List (Clause P S))
    (goals : List J) (initial : World J) (ok : (GroundAtomEffects.action _).Consistent initial.equations)
    (rep : labels IndexedOccurrences.label initial.present = {State.running goals}) :
    (∃ final, Relation.ReflTransGen (InstalledStep sub (compile cs)) initial final ∧
      labels IndexedOccurrences.label final.present = {State.done}) ↔ ∀ j ∈ goals, Provable sub cs j := by
  rw [← compiled_iff sub cs goals]
  constructor
  · rintro ⟨final,run,done⟩
    obtain ⟨y,path,endWorld⟩ := reflect_run sub _ run rep
    have same : y = State.done := Multiset.singleton_inj.mp (endWorld.symm.trans done)
    exact same ▸ path
  · intro run
    obtain ⟨final,path,_,endWorld⟩ := realize_run sub _ run initial ok rep
    exact ⟨final,path,endWorld⟩

end Mettapedia.Logic.TierZero.AuthoredAgenda
