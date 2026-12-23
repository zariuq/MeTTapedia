module

public import Mettapedia.GSLT.Compilation.Correctness.Families.CombinedQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionStages
public import Mettapedia.GSLT.Compilation.Correctness.Families.RulesAtCommonStages

/-!
# Questions assembled at a receiver chosen during search

A shared caller slot can be declared in more than one language. Its
two types have to agree at the receiving stage. Thus the place at
which a question can first be assembled is itself part of the search.

The passage to a limit requires stability of the assembly. It only
concerns which variables and slots are identified. It says nothing
about derivability. An inverse on the finitely many parts suffices.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family.Entrance

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open PresentedRoutes IndCompiler IndCompiler.Contextual
open QuestionContexts (Statement Combined assemble assemble_iff)

variable {K : Type} [SmallCategory K] [DecidableEq K] {Q : Presentation K}
    {t : Family Q} (E : t.Entrance) {k l : K}

/-- The claim assembled at a particular common receiver. -/
def issue (u : ∀ i, E.landing i ⟶ k) : E.Written → Option (t.input k).Claim
  | .whole i q => some ((t.action (u i)).claim ((E.leg i).claim q))
  | .parts ps => assemble (E.received u ps)

theorem issue_iff {tip : K} (r : ∀ i : K, i ⟶ tip)
    (w : E.Written) (q : (t.input tip).Claim) :
    E.issue (fun i => r (E.landing i)) w = some q ↔ E.Arrives r w q := by
  cases w with
  | whole i ask =>
    constructor
    · intro ok
      cases Option.some.inj ok
      exact .whole i ask
    · intro arrived
      cases arrived
      rfl
  | parts ps =>
    constructor
    · exact fun ok => .parts (assemble_iff.mp ok)
    · intro arrived
      cases arrived with
      | parts formed => exact assemble_iff.mpr formed

theorem issue_congr (free : Q.Free) {u v : ∀ i, E.landing i ⟶ k}
    (same : ∀ i, Q.project.map (u i) = Q.project.map (v i)) (w : E.Written) :
    E.issue u w = E.issue v w := by
  cases w with
  | whole i q => exact congrArg some (t.same_claims free (same i) _)
  | parts ps => exact congrArg assemble (received_congr free same ps)

/-- The identifications of slots that made a question well formed
survive a further interpretation. -/
def Stable (w : E.Written) : Prop :=
  ∀ ps, w = .parts ps → ∀ {i j : K} (u : ∀ n, E.landing n ⟶ i)
    (v : i ⟶ j) (q : (t.input i).Claim), Combined (E.received u ps) q.val →
      Combined ((E.received u ps).map (Statement.image (t.action v))) ((t.action v).claim q).val

theorem stable_whole (i : Fin E.size) (q : (E.stage i).Claim) :
    E.Stable (.whole i q) := fun _ h => nomatch h

theorem stable_of_return {ps : List (Σ i, Statement (E.stage i).program)}
    (returns : ∀ {i j : K} (u : ∀ n, E.landing n ⟶ i) (v : i ⟶ j),
      ∃ g : Receiving.ActionOf (t.input j).program (t.input i).program,
        ∀ x ∈ E.received u ps, g.claim ((t.action v).claim x.claim) = x.claim) :
    E.Stable (.parts ps) := by
  rintro _ eq i j u v q formed
  cases eq
  obtain ⟨g,back⟩ := returns u v
  exact formed.image back

theorem issue_later {w : E.Written} (stable : E.Stable w)
    (u : ∀ i, E.landing i ⟶ k) (v : k ⟶ l) {q : (t.input k).Claim}
    (ok : E.issue u w = some q) :
    E.issue (fun i => u i ≫ v) w = some ((t.action v).claim q) := by
  cases w with
  | whole i ask =>
    cases Option.some.inj ok
    exact congrArg some (t.compose _ _ _)
  | parts ps =>
    rw [issue,← received_later]
    exact assemble_iff.mpr (stable ps rfl u v q (assemble_iff.mp ok))

variable (free : Q.Free) (cert : Q.Supported)

def result (w : E.Written) (k : K) (u : ∀ i, E.landing i ⟶ k) : Prop :=
  ∃ q, E.issue u w = some q ∧ answers (t.input k).program q

def observation (w : E.Written) (stable : E.Stable w) : Q.Observation E.landing where
  holds := E.result w
  test k u n := (E.issue u w).any fun q => proves (t.input k).program q n
  found k u := by
    unfold result
    cases E.issue u w with
    | none => simp
    | some q => simp [proves_iff]
  later u v ok := by
    obtain ⟨q,read,done⟩ := ok
    exact ⟨_,E.issue_later stable u v read,t.carry free v _ done⟩
  alike u v same ok := by
    unfold result at ok ⊢
    rwa [← E.issue_congr free same]

/-- First assemble, then move to a stage supplying all the missing
inferences. A failed earlier join cannot block the later one. -/
theorem satisfies_facts (w : E.Written) (stable : E.Stable w) :
    E.Satisfies (t.Holds free cert) w ↔ ∃ k u, E.result w k u := by
  constructor
  · intro satisfied
    suffices ∃ k u q, E.issue (k := k) u w = some q ∧ t.Holds free cert k q by
      obtain ⟨k,u,q,here,known⟩ := this
      obtain ⟨l,v,answer⟩ := (t.facts_iff free cert q).mp known
      exact ⟨l,_,_,E.issue_later stable u v here,answer⟩
    cases w with
    | whole i q =>
      obtain ⟨k,_,legs,_⟩ := cert (List.ofFn E.landing).toFinset [] (by simp [Presentation.Inside])
      have reach := fun n => legs (E.landing n) (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨n,rfl⟩))
      choose u _ using reach
      exact ⟨k,u,_,rfl,(t.at_image free cert (u i) _).mpr satisfied⟩
    | parts ps =>
      obtain ⟨k,u,later⟩ := satisfied
      obtain ⟨q,formed,known⟩ := later k (𝟙 k)
      exact ⟨k,_,q,assemble_iff.mpr formed,known⟩
  · rintro ⟨k,u,q,read,answer⟩
    have known : t.Holds free cert k q := (t.facts_iff free cert q).mpr
      ⟨k,𝟙 k,by rwa [t.unit]⟩
    cases w with
    | whole i ask =>
      cases Option.some.inj read
      exact (t.at_image free cert (u i) _).mp known
    | parts ps =>
      refine ⟨k,u,fun l v => ⟨_,?_,(t.at_image free cert v _).mpr known⟩⟩
      exact assemble_iff.mp (E.issue_later stable u v read)

/-- Forming all the questions keeps the positions of their occurrences.
The choice of local answers can then be made independently. -/
theorem results_iff (ws : List E.Written) (k : K) (u : ∀ i, E.landing i ⟶ k) :
    (∃ cs, ws.mapM (E.issue u) = some cs ∧ ∀ q ∈ cs, answers (t.input k).program q) ↔
      ∀ w ∈ ws, E.result w k u := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨cs,ok,all⟩
      rw [List.mapM_cons] at ok
      obtain ⟨c,head,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rest,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj ok
      exact ⟨⟨c,head,all _ List.mem_cons_self⟩,
        ⟨rest,tail,fun q h => all q (List.mem_cons_of_mem _ h)⟩⟩
    · rintro ⟨⟨c,head,one⟩,⟨cs,tail,all⟩⟩
      exact ⟨c::cs,by simp [List.mapM_cons,head,tail],List.forall_mem_cons.mpr ⟨one,all⟩⟩

#print axioms results_iff
#print axioms issue_iff
#print axioms stable_of_return
#print axioms satisfies_facts

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family.Entrance
