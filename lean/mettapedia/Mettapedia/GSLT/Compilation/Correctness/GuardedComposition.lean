module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedSearch
public import Mettapedia.GSLT.Compilation.Correctness.FamilyExtensions

/-!
# Composition over a fixed polymorphic signature

Every enabled instance at an indexed declaration survives inclusion.
Restricting to the image recovers exactly the old one-step consequence
and therefore every answer. A join takes the union of the two one-step
consequences *before* deriving answers, so a proof can use declarations
from both sides. A freshly added rule may depend on the older family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyExtensions.Guarded

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations Rule)
open ParametricSource (objects constructors relations arities frame atSorts RuleBody)
open SortInstantiation (atContext)
open FamilyFormation (Request Command Context selected Entry program validate_iff)
open Hosting.Premises

variable {H : Sorts} {V : Type} (d : Declarations H) [DecidableEq V]
  (B : Frame (objects d V)) (C : GuardedPremises.Interpretation B)
  {xs ys : List (Scheme H Rule)}

/-- Values of the sort arguments, the common assignment and the
hypotheses are part of the inference instance. Its position is a
separate component of the citation. -/
def Generates (r : Scheme H Rule) (q : Request d B) (b : Command d B) : Prop :=
  ∃ ts, ∃ (body : RuleBody (atSorts d r.body ts)),
    (∃ p, SortInference.constraints d r.body = .ok p ∧ FamilyFormation.Solved p ts) ∧
    ParametricSource.reconstruct d r.body ts = .ok body ∧
    ∃ (σ : Parameter r.names → Ty H V)
      (Ω : List (Ty H V))
      (θ : OpenAssignment ((SortInstantiation.change (constructors d) (relations d) σ).frame
        (frame (atSorts d r.body ts))).arity B.arity Ω)
      (hs : Context d B Ω),
      q = ⟨Ω,hs,GuardedPremises.supply θ (GuardedPremises.unit B) (GuardedPremises.empty B)
        (atContext σ body.2)⟩ ∧
      GuardedPremises.compile C σ θ body.1 hs = some b

def fragment (xs : List (Scheme H Rule)) (P : Fin xs.length → Prop) :=
  selected (layer d xs) B C (fun s _ => P s.position)

theorem entry_iff (P : Fin d.rules.length → Prop) (q : Request d B) (b : Command d B) :
    (∃ id, (selected d B C (fun s _ => P s.position)).entry q id b) ↔
      (q.conclusion ∈ q.hypotheses ∧ b = .yield ()) ∨
      ∃ i, P i ∧ Generates d B C (d.rules.get i) q b := by
  constructor
  · rintro ⟨id,entry⟩
    cases entry with
    | hypothesis Γ hs j => exact .inl ⟨List.get_mem hs j,rfl⟩
    | rule site Ω allowed σ θ hs _ ok =>
      have valid := (validate_iff _ _ _ _).mp site.checked
      exact .inr ⟨site.position,allowed,site.arguments,site.body,valid.sorts,valid.terms,
        σ,Ω,θ,hs,rfl,ok⟩
  · obtain ⟨Γ,hs,j⟩ := q
    rintro (⟨mem,rfl⟩|⟨i,p,ts,body,sorts,terms,σ,Ω,θ,base,e,ready⟩)
    · change j ∈ hs at mem
      obtain ⟨index,rfl⟩ := List.mem_iff_get.mp mem
      exact ⟨_,.hypothesis Γ hs index⟩
    · cases e
      exact ⟨_, FamilyFormation.EntryOf.rule (F := FamilyFormation.reconstructed d)
        ⟨i,ts,body,(validate_iff _ _ _ _).mpr ⟨sorts,terms⟩⟩ Γ p σ θ hs _ ready⟩

abbrev Relation := CallReturn.Answers (Request d B) Unit

theorem one_step (P : Fin xs.length → Prop) (D : Relation d B) (q : Request d B) :
    (fragment d B C xs P).consequence D q () ↔
      q.conclusion ∈ q.hypotheses ∨
      ∃ i, P i ∧ ∃ b, Generates d B C (xs.get i) q b ∧
        (CallReturn.withoutFresh b).holdsIn GuardedPremises.Test.holds D () := by
  constructor
  · rintro ⟨id,b,entry,ok⟩
    rcases (entry_iff (layer d xs) B C P q b).mp ⟨id,entry⟩ with ⟨mem,_⟩|⟨i,p,h⟩
    · exact .inl mem
    · exact .inr ⟨i,p,b,h,ok⟩
  · rintro (mem|⟨i,p,b,h,ok⟩)
    · obtain ⟨r,e⟩ := (entry_iff (layer d xs) B C P q (.yield ())).mpr (.inl ⟨mem,rfl⟩)
      exact ⟨r,_,e,rfl⟩
    · obtain ⟨r,e⟩ := (entry_iff (layer d xs) B C P q b).mpr (.inr ⟨i,p,h⟩)
      exact ⟨r,b,e,ok⟩

def step (xs : List (Scheme H Rule)) : Relation d B →o Relation d B :=
  (program (layer d xs) B C).consequence

theorem step_iff (xs : List (Scheme H Rule)) (D : Relation d B) (q : Request d B) :
    step d B C xs D q () ↔
      q.conclusion ∈ q.hypotheses ∨
      ∃ r ∈ xs, ∃ b, Generates d B C r q b ∧
        (CallReturn.withoutFresh b).holdsIn GuardedPremises.Test.holds D () := by
  rw [show step d B C xs = (fragment d B C xs (fun _ => True)).consequence from rfl,one_step]
  simp only [true_and]
  apply or_congr_right
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,List.get_mem xs i,h⟩
  · rintro ⟨r,mem,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨i,h⟩


/-- Selecting occurrences commutes with the compiler even if several
positions carry identical text. -/
theorem window (f : Fin xs.length → Fin ys.length) (same : ∀ i, ys.get (f i) = xs.get i) :
    step d B C xs =
      (fragment d B C ys (fun j => ∃ i, f i = j)).consequence := by
  ext D q v
  cases v
  rw [step_iff,one_step]
  apply or_congr_right
  constructor
  · rintro ⟨r,mem,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨f i,⟨i,rfl⟩,by rw [same]; exact h⟩
  · rintro ⟨j,⟨i,rfl⟩,h⟩
    exact ⟨ys.get (f i), (same i).symm ▸ List.get_mem xs i, h⟩

theorem window_answers (f : Fin xs.length → Fin ys.length)
    (same : ∀ i, ys.get (f i) = xs.get i) :
    (program (layer d xs) B C).leastModel =
      (fragment d B C ys (fun j => ∃ i, f i = j)).leastModel :=
  congrArg OrderHom.lfp (window d B C f same)

theorem inclusion (sub : xs ⊆ ys) :
    (program (layer d xs) B C).leastModel ≤ (program (layer d ys) B C).leastModel := by
  apply CallReturn.Program.leastModel_le
  intro q v
  cases v
  intro h
  have inL := (step_iff d B C xs _ q).mp h
  rw [← CallReturn.Program.consequence_leastModel]
  apply (step_iff d B C ys _ q).mpr
  rcases inL with mem|⟨r,mem,h⟩
  · exact .inl mem
  · exact .inr ⟨r,sub mem,h⟩

theorem join_step (xs ys : List (Scheme H Rule)) (D : Relation d B) (q : Request d B) :
    step d B C (xs ++ ys) D q () ↔ step d B C xs D q () ∨ step d B C ys D q () := by
  simp only [step_iff,List.mem_append]
  constructor
  · rintro (mem|⟨r,(l|r'),h⟩)
    · exact .inl (.inl mem)
    · exact .inl (.inr ⟨r,l,h⟩)
    · exact .inr (.inr ⟨r,r',h⟩)
  · rintro ((mem|⟨r,l,h⟩)|(mem|⟨r,r',h⟩))
    · exact .inl mem
    · exact .inr ⟨r,.inl l,h⟩
    · exact .inl mem
    · exact .inr ⟨r,.inr r',h⟩

/-- Characterization by simultaneous closure. Mutual recursion across
the two source files is allowed. -/
theorem join (xs ys : List (Scheme H Rule)) (D : Relation d B) :
    step d B C (xs ++ ys) D ≤ D ↔
      step d B C xs D ≤ D ∧ step d B C ys D ≤ D := by
  constructor
  · intro h
    exact ⟨fun q v l => by cases v; exact h q () ((join_step d B C xs ys D q).mpr (.inl l)),
      fun q v r => by cases v; exact h q () ((join_step d B C xs ys D q).mpr (.inr r))⟩
  · rintro ⟨l,r⟩ q ⟨⟩ h
    exact ((join_step d B C xs ys D q).mp h).elim (l q ()) (r q ())

theorem join_induction (xs ys : List (Scheme H Rule)) (D : Relation d B)
    (left : step d B C xs D ≤ D) (right : step d B C ys D ≤ D) :
    (program (layer d (xs ++ ys)) B C).leastModel ≤ D :=
  (program _ _ _).leastModel_le ((join d B C xs ys D).mpr ⟨left,right⟩)


/-- Visibility of every invoked judgment, including invocations behind
a test or a previous call. The continuation of a proof call receives
an acknowledgement. -/
def Internal (old : Request d B → Prop) : Command d B → Prop
  | .refuse | .yield _ => True
  | .check _ b => Internal old b
  | .invoke q k => old q ∧ Internal old (k ())
  | .fresh more rest => (∀ n, Internal old (more n)) ∧ Internal old rest

omit [DecidableEq V] in
theorem internal_holds (old : Request d B → Prop) (b : Command d B)
    (D : Relation d B) (ok : Internal d B old b)
    (valid : (CallReturn.withoutFresh b).holdsIn GuardedPremises.Test.holds
      (fun q v => old q → D q v) ()) :
    (CallReturn.withoutFresh b).holdsIn GuardedPremises.Test.holds D () := by
  induction b with
  | refuse => contradiction
  | yield => exact valid
  | fresh => contradiction
  | check _ _ ih => exact ⟨valid.1,ih ok valid.2⟩
  | invoke _ _ ih =>
    obtain ⟨⟨⟩,answer,further⟩ := valid
    exact ⟨(),answer ok.1,ih () ok.2 further⟩

/-- A new family can issue no old query if it adds no old conclusion
and all instances deriving old conclusions ask only old questions.
Hypotheses remain available at their exact caller contexts. -/
theorem conservative (xs ys : List (Scheme H Rule)) (old : Request d B → Prop)
    (closed : ∀ r ∈ xs, ∀ q b, Generates d B C r q b → old q → Internal d B old b)
    (novel : ∀ r ∈ ys, ∀ q b, Generates d B C r q b → ¬ old q)
    (s : Request d B) (visible : old s) :
    (program (layer d (xs ++ ys)) B C).leastModel s () ↔
      FamilyFormation.Derives (layer d xs) B C s := by
  rw [← FamilyFormation.transform_iff]
  let X := program (layer d xs) B C
  let D := fun q v => old q → X.leastModel q v
  constructor
  · intro h
    refine (program (layer d (xs ++ ys)) B C).leastModel_le (answers := D) ?_ s () h visible
    intro q v
    cases v
    intro enabled seen
    change X.leastModel q ()
    rw [← X.consequence_leastModel]
    apply (step_iff d B C xs _ _).mpr
    rcases (step_iff d B C (xs ++ ys) D _).mp enabled with mem|⟨r,mem,b,app,valid⟩
    · exact .inl mem
    rcases List.mem_append.mp mem with l|newRule
    · exact .inr ⟨r,l,b,app,internal_holds d B old b X.leastModel (closed r l q b app seen) valid⟩
    · exact (novel r newRule q b app seen).elim
  · exact inclusion d B C (xs := xs) (ys := xs ++ ys)
      (fun _ m => List.mem_append_left _ m) s ()

end Mettapedia.GSLT.Compilation.Correctness.FamilyExtensions.Guarded
