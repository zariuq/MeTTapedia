module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Projection of adaptive query observations

An enriched query can erase both its answer and its reads. Projection
preserves their order and multiplicity, including the visits whose
answers are empty. Dependent sequencing, traversal, and left folds
preserve this observation law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

variable {K L V W A B C D I J : Type}
variable {fine : K → V} {coarse : L → W}
variable {key : K → L} {reply : V → W}

structure Projects (fine : K → V) (coarse : L → W) (key : K → L) (reply : V → W)
    (answer : A → B) (first : Program K V A) (second : Program L W B) : Prop where
  result : answer (run fine first).answer = (run coarse second).answer
  trace : (run fine first).reads.map (fun entry => (key entry.1,reply entry.2)) = (run coarse second).reads

namespace Projects

theorem pure (answer : A → B) (value : A) :
    Projects fine coarse key reply answer (.pure value) (.pure (answer value)) :=
  ⟨rfl,rfl⟩

theorem read (agrees : ∀ request, reply (fine request) = coarse (key request)) (request : K) :
    Projects fine coarse key reply reply (.read request .pure) (.read (key request) .pure) := by
  refine ⟨agrees request,?_⟩
  simp only [run,List.map_cons,List.map_nil,agrees]

theorem bind {answer : A → B} {result : C → D} {first : Program K V A} {second : Program L W B}
    {next : A → Program K V C} {later : B → Program L W D}
    (now : Projects fine coarse key reply answer first second)
    (thenStep : ∀ value, Projects fine coarse key reply result (next value) (later (answer value))) :
    Projects fine coarse key reply result (ReadOnlyQuery.bind first next) (ReadOnlyQuery.bind second later) := by
  obtain ⟨out,heard⟩ := thenStep (run fine first).answer
  rw [now.result] at out heard
  exact ⟨by simpa only [run_bind] using out,by simp only [run_bind,List.map_append,now.trace,heard]⟩

theorem map {answer : A → B} {result : C → D} {first : Program K V A} {second : Program L W B}
    {f : A → C} {g : B → D}
    (now : Projects fine coarse key reply answer first second)
    (commutes : ∀ value, result (f value) = g (answer value)) :
    Projects fine coarse key reply result (ReadOnlyQuery.map f first) (ReadOnlyQuery.map g second) :=
  ⟨by simp only [run_map,commutes,now.result],by simp only [run_map,now.trace]⟩

theorem traverse (items : List I) (eraseItem : I → J) (eraseAnswer : A → B)
    {first : I → Program K V (List A)} {second : J → Program L W (List B)}
    (step : ∀ item, Projects fine coarse key reply (List.map eraseAnswer) (first item) (second (eraseItem item))) :
    Projects fine coarse key reply (List.map eraseAnswer) (flatTraverse items first)
      (flatTraverse (items.map eraseItem) second) := by
  induction items with
  | nil => exact pure _ _
  | cons item rest ih =>
    exact (step item).bind (fun _ => ih.map (fun _ => List.map_append))

theorem fold (items : List I) (eraseItem : I → J) (eraseAnswer : A → B)
    (start : A) {first : A → I → Program K V A} {second : B → J → Program L W B}
    (step : ∀ state item, Projects fine coarse key reply eraseAnswer
      (first state item) (second (eraseAnswer state) (eraseItem item))) :
    Projects fine coarse key reply eraseAnswer (foldQueries items start first)
      (foldQueries (items.map eraseItem) (eraseAnswer start) second) := by
  induction items generalizing start with
  | nil => exact pure _ _
  | cons item rest ih =>
    exact (step start item).bind (fun value => ih value)

end Projects

#print axioms Projects.bind
#print axioms Projects.traverse
#print axioms Projects.fold

end Mettapedia.Machines.ReadOnlyQuery
