module

public import Mettapedia.GSLT.Compilation.Correctness.DependentProofChoices

/-!
# Running a common dependent interpretation on a finite family of proofs

The executable reader tries one supplied open proof per applied ticket.
If it is missing or fails review, the reader takes the first checked
record in the structural enumeration. The caller can still enumerate
all choices with `translate`. A successful run retains its chosen
parts so the independent installer can check the entire result.

No diagram of proof choices is required for a finite submission.
Choose one route from each origin, one representative of an arbitrary
public ind-morphism, and run both legs. Every proof eventually appears
at a common rank. Running the composite plan gives exactly the same log.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Graft

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents mapHom)
open Direct (Instruction)
open Hosting.Premises.ReturnReplay (Move)

namespace Resolve

variable {L K : Language} (f : Templates L.judgments K.judgments)
    (suggest : Ticket L → Option (Record K))

/-- The order on the complete part of the reader is independent of
the bound. An accepted suggestion takes priority at every bound. -/
def choices (t : Ticket L) (n : ℕ) :=
  ((suggest t).filter (Local f t)).toList ++ plans f t n

theorem initial_segment (t : Ticket L) {k n : ℕ} (le : k ≤ n) :
    choices f suggest t k <+: choices f suggest t n := by
  induction le with
  | refl => exact List.prefix_refl _
  | @step n _ ih =>
    refine ih.trans ?_
    unfold choices plans
    rw [@List.range_succ (n+1),List.filterMap_append,← List.append_assoc]
    exact List.prefix_append _ _

theorem wins (t : Ticket L) {p : Record K} {n : ℕ}
    (seen : p ∈ choices f suggest t n) : Local f t p := by
  rcases List.mem_append.mp seen with h|h
  · exact (Option.filter_eq_some_iff.mp (Option.mem_toList.mp h)).2
  · exact offered f (m := .enter t) h

def part (n : ℕ) : Instruction L → Option (Record K)
  | .enter t => (choices f suggest t n).head?
  | _ => some []

def run (n : ℕ) (book : Book L) (q : Request L.judgments) (xs : Record L) :
    Option (List (Record K) × Record K) := do
  let parts ← xs.mapM (part f suggest n)
  let result ← install f book q xs parts
  return (parts,result)

variable {book : Book L} {q : Request L.judgments} {xs : Record L}

theorem run_iff {n : ℕ} {ps : List (Record K)} {ys : Record K} :
    run f suggest n book q xs = some (ps,ys) ↔
      xs.mapM (part f suggest n) = some ps ∧ Image f book q xs ps ys := by
  simp [run,Option.bind_eq_some_iff,install_iff]

theorem sound {n : ℕ} {ps : List (Record K)} {ys : Record K}
    (h : run f suggest n book q xs = some (ps,ys)) :
    review K (transportBook f book) (f.request q) ys :=
  Graft.sound f ((run_iff ..).mp h).2

theorem settled (ok : Realizes (L := L) (K := K) f)
    (t : Ticket L) (passed : Direct.Passed t) :
    ∃ p k, Local f t p ∧ ∀ n ≥ k, part f suggest n (.enter t) = some p := by
  obtain ⟨p,hp⟩ := at_use f ok t passed
  obtain ⟨k,hk⟩ := (plans_iff f t p).mp hp
  have someChoice : p ∈ choices f suggest t k := List.mem_append_right _ (hk k le_rfl)
  cases eq : choices f suggest t k with
  | nil => rw [eq] at someChoice; contradiction
  | cons x tail =>
    refine ⟨x,k,wins f suggest t (n := k) (by rw [eq]; exact List.mem_cons_self),?_⟩
    intro n le
    obtain ⟨rest,eq'⟩ := initial_segment f suggest t le
    rw [part,← eq',eq]
    rfl

#print axioms sound
#print axioms settled

theorem part_grows {m : Instruction L} {p : Record K} {i j : ℕ} (le : i ≤ j)
    (hit : part f suggest i m = some p) : part f suggest j m = some p := by
  cases m with
  | enter t =>
    obtain ⟨rest,h⟩ := initial_segment f suggest t le
    rw [part] at hit ⊢
    rw [← h]
    cases e : choices f suggest t i <;> simp [e] at hit ⊢
    exact hit
  | _ => exact hit

/-- After a successful reply the selected open proofs and the entire
receiving record are stable under all larger bounds. -/
theorem stable {i j : ℕ} (le : i ≤ j) {ps : List (Record K)} {ys : Record K}
    (hit : run f suggest i book q xs = some (ps,ys)) :
    run f suggest j book q xs = some (ps,ys) := by
  obtain ⟨selected,cert⟩ := (run_iff ..).mp hit
  apply (run_iff ..).mpr
  refine ⟨?_,cert⟩
  clear cert hit
  induction xs generalizing ps with
  | nil => exact selected
  | cons m xs ih =>
    rw [List.mapM_cons] at selected ⊢
    cases e : part f suggest i m with
    | none => simp [e] at selected
    | some p =>
      rw [part_grows _ _ le e]
      cases h : xs.mapM (part f suggest i) with
      | none => simp [e,h] at selected
      | some zs => simpa [e,h,ih h] using selected

#print axioms stable

def Selects (d : Plan L K f) :=
  ∀ t, Direct.Passed t → ∃ k, ∀ n ≥ k, part f suggest n (.enter t) = some (d.use t)

theorem selects (ok : Realizes (L := L) (K := K) f) :
    ∃ d : Plan L K f, Selects f suggest d := by
  have one (t : Ticket L) : ∃ p, Direct.Passed t →
      Local f t p ∧ ∃ k, ∀ n ≥ k, part f suggest n (.enter t) = some p := by
    by_cases h : Direct.Passed t
    · obtain ⟨p,k,y,r⟩ := settled f suggest ok t h
      exact ⟨p,fun _ => ⟨y,k,r⟩⟩
    · exact ⟨[],fun bad => (h bad).elim⟩
  choose use checked using one
  exact ⟨⟨use,fun t h => (checked t h).1⟩,fun t h => (checked t h).2⟩

/-- Each plan can be requested directly. Every supplied body still
passes the ordinary open proof check. -/
theorem specified (d : Plan L K f) :
    Selects f (fun t => some (d.use t)) d := by
  intro t h
  exact ⟨0,fun _ _ => by simp [part,choices,d.legal t h]⟩

theorem schedule {d : Plan L K f} (chosen : Selects f suggest d) (checked : review L book q xs) :
    ∃ k, ∀ n ≥ k, xs.mapM (part f suggest n) = some (xs.map d.body) := by
  have one (m : Instruction L) (mem : m ∈ xs) :
      ∃ k, ∀ n ≥ k, part f suggest n m = some (d.body m) := by
    cases m with
    | enter t => exact chosen t (Direct.used checked mem)
    | _ => exact ⟨0,fun _ _ => rfl⟩
  suffices ∀ ms : Record L, ms ⊆ xs →
      ∃ k, ∀ n ≥ k, ms.mapM (part f suggest n) = some (ms.map d.body) from
    this xs (fun {_} ok => ok)
  intro ms
  induction ms with
  | nil => exact fun _ => ⟨0,fun _ _ => rfl⟩
  | cons m ms ih =>
    intro included
    obtain ⟨a,ma⟩ := one m (included List.mem_cons_self)
    obtain ⟨b,mb⟩ := ih (fun {_} h => included (List.mem_cons_of_mem _ h))
    refine ⟨max a b,fun n le => ?_⟩
    simp [List.mapM_cons,ma n ((le_max_left ..).trans le),mb n ((le_max_right ..).trans le)]

theorem runs {d : Plan L K f} (chosen : Selects f suggest d) (checked : review L book q xs) :
    ∃ k, ∀ n ≥ k, run f suggest n book q xs = some (xs.map d.body,d.result xs) := by
  obtain ⟨k,ready⟩ := schedule f suggest chosen checked
  exact ⟨k, fun n le => (run_iff ..).mpr ⟨ready n le,d.image checked⟩⟩

#print axioms runs
#print axioms specified

variable {A B C : Public.Stage}

abbrev Input (A : Public.Stage) := RecordAt ⟨A⟩

def issue {a : A ⟶ B} (d : Plan A.language B.language a.val) (p : Input A) : Input B :=
  applyPlan (A := ⟨A⟩) (B := ⟨B⟩) (a := a) d p

/-- The receiving log, the selected parts, and the rank of the
executable reader are all visible. The same proof is also present
in the reading that enumerates every possible choice. -/
def Ready (a : A ⟶ B) (p : Input A) (q : Input B) (n : ℕ)
    (advice : Ticket A.language → Option (Record B.language) := fun _ => none) :=
  ∃ ps, run a.val advice n #[] p.val.1 p.val.2 = some (ps,q.val.2) ∧
    install a.val #[] p.val.1 p.val.2 ps = some q.val.2 ∧
    (ps,q.val.2) ∈ translate a.val #[] p.val.1 p.val.2 n ∧
    q.val.1 = a.val.request p.val.1

theorem ready {a : A ⟶ B} {d : Plan A.language B.language a.val}
    {advice : Ticket A.language → Option (Record B.language)}
    (choice : Selects a.val advice d) (p : Input A) :
    ∃ k, ∀ n ≥ k, Ready a p (issue (a := a) d p) n advice := by
  obtain ⟨k,settle⟩ := runs _ _ choice p.property
  obtain ⟨l,appear⟩ := d.available p.property
  exact ⟨max k l,fun n le => ⟨_,settle n ((le_max_left ..).trans le),
    (install_iff ..).mpr (d.image p.property),appear n ((le_max_right ..).trans le),rfl⟩⟩

theorem determines {a : A ⟶ B} {d : Plan A.language B.language a.val}
    {advice : Ticket A.language → Option (Record B.language)}
    (choice : Selects a.val advice d) {x : Input A} {y : Input B} {n : ℕ}
    (yes : Ready a x y n advice) : y = issue (a := a) d x := by
  obtain ⟨l,atL⟩ := runs _ _ choice x.property
  obtain ⟨_,ran,_,_,query⟩ := yes
  have same := Option.some.inj ((stable _ _ (le_max_left n l) ran).symm.trans
    (atL _ (le_max_right n l)))
  exact Subtype.ext (Prod.ext query (Prod.mk.inj same).2)

theorem issued {a : A ⟶ B} {b : B ⟶ C} (d : Plan A.language B.language a.val)
    (e : Plan B.language C.language b.val) (p : Input A) :
    issue (a := a ≫ b) (d.compose e) p = issue (a := b) e (issue (a := a) d p) :=
  Subtype.ext (Prod.ext (a.val.composite_request b.val p.val.1) (d.fusion e p.property))

variable {X Y : IndDiagram Public.Stage}

noncomputable def fact (X : IndDiagram Public.Stage) (i : X.I) (p : Input (X.F.obj i)) :=
  resultAt X i (statement (A := ⟨X.F.obj i⟩) p)

theorem at_arrow {i : X.I} {j : X.I} {u : i ⟶ j}
    (d : Plan (X.F.obj i).language (X.F.obj j).language (X.F.map u).val)
    (p : Input (X.F.obj i)) :
    fact X j (issue (a := X.F.map u) d p) = fact X i p := by
  let a : (⟨X.F.obj i⟩ : Stage) ⟶ ⟨X.F.obj j⟩ := ⟨X.F.map u,_,.expand d⟩
  have act := statement_map a p
  unfold fact resultAt
  erw [act]
  exact InferenceTheory.along (X.F ⋙ Public.systems) u (statement p)

theorem at_leg {m : X.value ⟶ Y.value} {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j}
    (leg : Represents m i j a)
    (d : Plan (X.F.obj i).language (Y.F.obj j).language a.val)
    (p : Input (X.F.obj i)) :
    fact Y j (issue (a := a) d p) =
      (InferenceTheory.transport (mapHom Public.systems m)).map (fact X i p) := by
  let b : (⟨X.F.obj i⟩ : Stage) ⟶ ⟨Y.F.obj j⟩ := ⟨a,_,.expand d⟩
  have act := statement_map b p
  unfold fact resultAt
  erw [act]
  exact (InferenceTheory.transport_inject (leg.map Public.systems) (statement p)).symm

/-- The receiving log comes from the two ordinary executions. The
composite enumeration also emits it and accepts its exact parts.
No agreement of independent searches for a first proof is assumed. -/
def Joined (a : A ⟶ B) (b : B ⟶ C) (x : Input A) (y : Input B) (z : Input C) (n : ℕ) :=
  Ready a x y n ∧ Ready b y z n ∧
  ∃ ps, install (a ≫ b).val #[] x.val.1 x.val.2 ps = some z.val.2 ∧
    (ps,z.val.2) ∈ translate (a ≫ b).val #[] x.val.1 x.val.2 n

theorem joined {a : A ⟶ B} {b : B ⟶ C} {d : Plan A.language B.language a.val}
    {e : Plan B.language C.language b.val}
    (first : Selects a.val (fun _ => none) d) (second : Selects b.val (fun _ => none) e)
    (x : Input A) :
    ∃ k, ∀ n ≥ k, Joined a b x (issue (a := a) d x)
      (issue (a := b) e (issue (a := a) d x)) n := by
  obtain ⟨i,one⟩ := ready (a := a) first x
  obtain ⟨j,two⟩ := ready (a := b) second (issue (a := a) d x)
  obtain ⟨l,three⟩ := (d.compose e).available x.property
  refine ⟨max (max i j) l,fun n le => ⟨one n (by omega),two n (by omega),?_⟩⟩
  rw [← issued d e x]
  exact ⟨_,(install_iff ..).mpr ((d.compose e).image x.property),three n (by omega)⟩

/-- All submitted proofs, at possibly different origins, travel by
one route per origin and one common final interpretation. Any public
representative at the common source stage works. The destination
diagram may be indexed by an unrelated category. -/
theorem together (m : X.value ⟶ Y.value) {V : Type*} [Finite V]
    (site : V → X.I) (x : ∀ v, Input (X.F.obj (site v))) :
    ∃ (i : X.I) (u : ∀ s, s ∈ Set.range site → (s ⟶ i)) (y : V → Input (X.F.obj i)),
      (∀ v, fact X i (y v) = fact X (site v) (x v)) ∧
      ∀ (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j), Represents m i j a →
        ∃ (e : Plan (X.F.obj i).language (Y.F.obj j).language a.val) (k : ℕ),
          Selects a.val (fun _ => none) e ∧
          ∀ n ≥ k, ∀ v,
            let z := issue (a := a) e (y v)
            Joined (X.F.map (u _ (Set.mem_range_self v))) a (x v) (y v) z n ∧
            fact Y j z = (InferenceTheory.transport (mapHom Public.systems m)).map
              (fact X (site v) (x v)) := by
  classical
  let stages := (Set.finite_range site).toFinset
  obtain ⟨i,reach⟩ := IsFiltered.sup_objs_exists stages
  let u (s : X.I) (h : s ∈ Set.range site) : s ⟶ i :=
    (reach (X := s) (by simpa [stages] using h)).some
  choose d check using fun s h => selects (X.F.map (u s h)).val (fun _ => none) (X.F.map (u s h)).property
  let y (v : V) := issue (a := X.F.map (u _ (Set.mem_range_self v))) (d _ (Set.mem_range_self v)) (x v)
  have common (v : V) : fact X i (y v) = fact X (site v) (x v) :=
    at_arrow (u := u _ (Set.mem_range_self v)) _ _
  refine ⟨i,u,y,common,?_⟩
  intro j a rep
  obtain ⟨e,selected⟩ := selects a.val (fun _ => none) a.property
  choose bound both using fun v => joined (a := X.F.map (u _ (Set.mem_range_self v))) (b := a)
    (check _ (Set.mem_range_self v)) selected (x v)
  obtain ⟨k,le⟩ := (Set.finite_range bound).bddAbove
  refine ⟨e,k,selected,fun n h v => ⟨both v n ((le ⟨v,rfl⟩).trans h),?_⟩⟩
  exact (at_leg rep e (y v)).trans (congrArg _ (common v))

#print axioms joined
#print axioms together

noncomputable abbrev semantics (X : IndDiagram Public.Stage) :=
  InferenceTheory.ambient (X.F ⋙ Public.systems)

theorem supported (X : IndDiagram Public.Stage) (q : (semantics X).Judgment) :
    (semantics X).Holds q ↔ ∃ (i : X.I) (p : Input (X.F.obj i)), fact X i p = q := by
  constructor
  · intro h
    obtain ⟨i,a,rfl⟩ := Types.jointly_surjective _ (colimit.isColimit
      ((X.F ⋙ Public.systems) ⋙ InferenceTheory.judgments)) q
    obtain ⟨j,u,proved⟩ := (InferenceTheory.holds_iff (X.F ⋙ Public.systems) (i := i) a).mp h
    let y : Public.Fact (X.F.obj j).language := ((X.F ⋙ Public.systems).map u).map a
    obtain ⟨_,log,ok⟩ := (Public.accepted (X.F.obj j) y).mp proved
    exact ⟨j,⟨(y.val,log),(Bool.and_eq_true_iff.mp ok).2⟩,InferenceTheory.along (X.F ⋙ Public.systems) u a⟩
  · rintro ⟨i,p,rfl⟩
    apply (InferenceTheory.holds_iff (X.F ⋙ Public.systems) (i := i) _).mpr
    refine ⟨i,𝟙 _,?_⟩
    erw [(X.F ⋙ Public.systems).map_id]
    obtain ⟨declarations,ready⟩ := (verified _).mpr (X.F.obj i).checked
    exact (Public.accepted (X.F.obj i) (statement p)).mpr
      ⟨declarations,p.val.2,Bool.and_eq_true_iff.mpr ⟨ready,p.property⟩⟩

/-- A finite family of judgments holds in the generated theory exactly
when one checked source stage proves them all and every representative
from that stage carries their logs, in one interpretation and at one
finite rank, to proofs of the transported judgments. -/
theorem ambient_iff (m : X.value ⟶ Y.value) {V : Type*} [Finite V]
    (q : V → (semantics X).Judgment) :
    (∀ v, (semantics X).Holds (q v)) ↔
      ∃ (i : X.I) (p : V → Input (X.F.obj i)),
        (∀ v, fact X i (p v) = q v) ∧
        ∀ (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j), Represents m i j a →
          ∃ (d : Plan (X.F.obj i).language (Y.F.obj j).language a.val) (k : ℕ),
            Selects a.val (fun _ => none) d ∧ ∀ n ≥ k, ∀ v,
              let z := issue (a := a) d (p v)
              Ready a (p v) z n ∧ fact Y j z =
                (InferenceTheory.transport (mapHom Public.systems m)).map (q v) := by
  constructor
  · intro holds
    choose site x origins using fun v => (supported X (q v)).mp (holds v)
    obtain ⟨i,_,p,common,all⟩ := together m site x
    refine ⟨i,p,fun v => (common v).trans (origins v),?_⟩
    intro j a h
    obtain ⟨d,k,picked,carried⟩ := all j a h
    refine ⟨d,k,picked,fun n le v => ?_⟩
    obtain ⟨use,same⟩ := carried n le v
    exact ⟨use.2.1,same.trans (congrArg _ (origins v))⟩
  · rintro ⟨i,p,same,_⟩ v
    exact (supported X _).mpr ⟨i,p v,same v⟩

#print axioms ambient_iff

end Resolve

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Graft
