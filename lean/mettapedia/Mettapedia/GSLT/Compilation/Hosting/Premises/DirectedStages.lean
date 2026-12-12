module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturnRenaming
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel

/-!
# Finite support for calls in directed theories

A fresh premise denotes a cofinite family of calls. If all openings outside
its support are related by renamings that preserve the rules, a proof at one
opening supplies them all at the same stage. Directedness then combines the
stages of the ordered premises and the rule that uses them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

universe u v
variable {Request Value Test RuleId : Type u} {Index : Type v}

/-- Choose the branch recorded in the trace and check the remaining fresh
openings with any cofinite family of successful evaluations. -/
theorem Evaluation.fresh_of {program : Program Request Value Test RuleId}
    {branch : Nat → Body Request Value Test} {rest : Body Request Value Test}
    {name : Nat} {reply value : Value} {recorded trace : List (Event Request Value Test RuleId)}
    (on : program.opensNames = true) (opened : Evaluation program (.run (branch name)) reply recorded)
    (avoid : List Nat) (each : ∀ x ∉ avoid, ∃ v log, Evaluation program (.run (branch x)) v log)
    (resumed : Evaluation program (.run rest) value trace) :
    Evaluation program (.run (.fresh branch rest)) value (.fresh name recorded :: trace) := by
  classical
  let excluded := avoid.filter (· != name)
  have pair (x : Nat) (outside : x ∉ avoid) :
      ∃ read : Value × List (Event Request Value Test RuleId), Evaluation program (.run (branch x)) read.1 read.2 := by
    obtain ⟨v, log, executed⟩ := each x outside
    exact ⟨⟨v, log⟩, executed⟩
  let history (x : Nat) := if x = name then (reply, recorded) else
    if outside : x ∉ avoid then (pair x outside).choose else (value, [])
  have all (x : Nat) (outside : x ∉ excluded) :
      Evaluation program (.run (branch x)) (history x).1 (history x).2 := by
    by_cases same : x = name
    · subst x
      simpa only [history, ite_true] using opened
    · have available : x ∉ avoid := fun h => outside (List.mem_filter.mpr ⟨h, by simp [same]⟩)
      simpa only [history, same, ite_false, dite_eq_left available] using (pair x available).choose_spec
  have chosen : name ∉ excluded := by simp [excluded]
  simpa only [history, ite_true] using Evaluation.fresh on chosen all resumed

/-- A renaming of generated names preserves the rules, their sites, and the
interpretation of guards. -/
structure Program.PreservesRenaming (program : Program Request Value Test RuleId)
    (ρ : Renaming Request Value Test) : Prop where
  entry : ∀ {q r b}, program.entry q r b → program.entry (ρ.request q) r (ρ.body b)
  test : ∀ g, program.holds g → program.holds (ρ.test g)

def Renaming.control (ρ : Renaming Request Value Test) :
    Control Request Value Test → Control Request Value Test
  | .call request => .call (ρ.request request)
  | .run body => .run (ρ.body body)
  | .returned value => .returned (ρ.value value)

theorem Program.PreservesRenaming.evaluation {program : Program Request Value Test RuleId}
    {ρ : Renaming Request Value Test} (preserves : program.PreservesRenaming ρ)
    {focus value trace} (proved : Evaluation program focus value trace) :
    ∃ renamed, Evaluation program (ρ.control focus) (ρ.value value) renamed := by
  induction proved with
  | enter entered _ ih =>
    obtain ⟨_, body⟩ := ih
    exact ⟨_, .enter (preserves.entry entered) body⟩
  | check guard _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, .check (preserves.test _ guard) tail⟩
  | invoke _ _ ihFirst ihRest =>
    obtain ⟨_, first⟩ := ihFirst
    obtain ⟨_, rest⟩ := ihRest
    exact ⟨_, .invoke first (by simpa only [Renaming.control, Equiv.symm_apply_apply] using rest)⟩
  | @fresh branch rest value trace name avoid values logs on fresh _ _ opened later =>
    obtain ⟨selected, run⟩ := opened name fresh
    have chosen : Evaluation program (.run (ρ.body (branch (ρ.names.symm (ρ.names name)))))
        (ρ.value (values name)) selected := by simpa only [Renaming.control, Equiv.symm_apply_apply] using run
    have all (x : Nat) (outside : x ∉ avoid.map ρ.names) :
        ∃ v log, Evaluation program (.run (ρ.body (branch (ρ.names.symm x)))) v log := by
      obtain ⟨log, seen⟩ := opened (ρ.names.symm x) (fun denied => outside
        (List.mem_map.mpr ⟨_, denied, ρ.names.apply_symm_apply x⟩))
      exact ⟨_, log, seen⟩
    obtain ⟨_, tail⟩ := later
    exact ⟨_, .fresh_of on chosen (avoid.map ρ.names) all tail⟩
  | yield output => exact ⟨_, .yield (ρ.value output)⟩
  | returned output => exact ⟨_, .returned (ρ.value output)⟩

/-- An additive extension retains the same interpretation of fresh premises. -/
structure Program.Includes (before after : Program Request Value Test RuleId) : Prop where
  entry : ∀ {q r b}, before.entry q r b → after.entry q r b
  test : before.holds ≤ after.holds
  openings : before.opensNames = after.opensNames

theorem Program.Includes.evaluation {before after : Program Request Value Test RuleId}
    (included : before.Includes after) {focus value trace} (observed : Evaluation before focus value trace) :
    Evaluation after focus value trace := by
  induction observed with
  | enter entered _ ih => exact .enter (included.entry entered) ih
  | check passed _ ih => exact .check (included.test _ passed) ih
  | invoke _ _ first rest => exact .invoke first rest
  | fresh on chosen _ _ all rest => exact .fresh (included.openings ▸ on) chosen all rest
  | yield value => exact .yield value
  | returned value => exact .returned value

/-- All openings outside a finite support belong to one orbit. -/
def FreshOrbit (allowed : Renaming Request Value Test → Prop) (branch : Nat → Body Request Value Test) : Prop :=
  ∃ support : List Nat, ∀ a ∉ support, ∀ b ∉ support,
    ∃ ρ, allowed ρ ∧ ρ.names a = b ∧ ρ.body (branch a) = branch b

inductive Body.FinitelySupported (allowed : Renaming Request Value Test → Prop) :
    Body Request Value Test → Prop where
  | refuse : FinitelySupported allowed .refuse
  | yield (value : Value) : FinitelySupported allowed (.yield value)
  | check {guard rest} : FinitelySupported allowed rest → FinitelySupported allowed (.check guard rest)
  | invoke {request resume} : (∀ reply, FinitelySupported allowed (resume reply)) →
      FinitelySupported allowed (.invoke request resume)
  | fresh {branch rest} : FreshOrbit allowed branch →
      (∀ name, FinitelySupported allowed (branch name)) → FinitelySupported allowed rest →
      FinitelySupported allowed (.fresh branch rest)

theorem Body.finitelySupported_withoutFresh (allowed : Renaming Request Value Test → Prop)
    (body : Body Request Value Test) : FinitelySupported allowed (withoutFresh body) := by
  induction body with
  | refuse | fresh => exact .refuse
  | yield value => exact .yield value
  | check _ _ ih => exact .check ih
  | invoke _ _ ih => exact .invoke ih

structure DirectedPrograms (Index : Type v) (Request Value Test RuleId : Type u) where
  stage : Index → Program Request Value Test RuleId
  opensNames : Bool
  openings : ∀ i, (stage i).opensNames = opensNames
  directed : ∀ i j, ∃ k, (stage i).Includes (stage k) ∧ (stage j).Includes (stage k)

namespace DirectedPrograms

variable (system : DirectedPrograms Index Request Value Test RuleId)

def union : Program Request Value Test RuleId where
  entry q r b := ∃ i, (system.stage i).entry q r b
  holds g := ∃ i, (system.stage i).holds g
  opensNames := system.opensNames

theorem intoUnion (i : Index) : (system.stage i).Includes system.union :=
  ⟨fun h => ⟨i, h⟩, fun _ h => ⟨i, h⟩, system.openings i⟩

def answers : Answers Request Value := fun q v => ∃ i, (system.stage i).leastModel q v

def preserves (ρ : Renaming Request Value Test) : Prop :=
  ∀ i, (system.stage i).PreservesRenaming ρ

def FinitelySupported : Prop :=
  ∀ i q site body, (system.stage i).entry q site body →
    (system.union.scopedBody body).FinitelySupported system.preserves

theorem finitelySupported_of_noFresh (closed : system.opensNames = false) : system.FinitelySupported := by
  intro _ _ _ body _
  simpa only [Program.scopedBody, union, closed, Bool.false_eq_true, ite_false] using
    body.finitelySupported_withoutFresh system.preserves

private def supportsFocus (focus : Control Request Value Test) : Prop :=
  match focus with
  | .call _ | .returned _ => True
  | .run body => (system.union.scopedBody body).FinitelySupported system.preserves

private theorem supported_check {guard : Test} {rest : Body Request Value Test}
    (h : system.supportsFocus (.run (.check guard rest))) : system.supportsFocus (.run rest) := by
  cases on : system.union.opensNames <;>
    simp only [supportsFocus, Program.scopedBody, on, Bool.false_eq_true, ite_false, ite_true, withoutFresh] at h ⊢ <;>
    cases h <;> assumption

private theorem supported_invoke {request : Request} {resume : Value → Body Request Value Test}
    (h : system.supportsFocus (.run (.invoke request resume))) (reply : Value) :
    system.supportsFocus (.run (resume reply)) := by
  cases on : system.union.opensNames <;>
    simp only [supportsFocus, Program.scopedBody, on, Bool.false_eq_true, ite_false, ite_true, withoutFresh] at h ⊢ <;>
    cases h with
    | invoke each => exact each reply

variable [Nonempty Index]

private theorem evaluation_at {focus value trace} (observed : Evaluation system.union focus value trace)
    (supported : system.FinitelySupported)
    (active : system.supportsFocus focus) : ∃ i, Evaluation (system.stage i) focus value trace := by
  induction observed with
  | @enter q site body value trace entered _ ih =>
    obtain ⟨i, entered⟩ := entered
    obtain ⟨j, executed⟩ := ih (supported i q site body entered)
    obtain ⟨k, first, later⟩ := system.directed i j
    exact ⟨k, .enter (first.entry entered) (later.evaluation executed)⟩
  | check passed _ ih =>
    obtain ⟨i, passed⟩ := passed
    obtain ⟨j, resumed⟩ := ih (system.supported_check active)
    obtain ⟨k, first, later⟩ := system.directed i j
    exact ⟨k, .check (first.test _ passed) (later.evaluation resumed)⟩
  | @invoke request resume reply _ _ _ _ _ ihFirst ihRest =>
    obtain ⟨i, answered⟩ := ihFirst True.intro
    obtain ⟨j, resumed⟩ := ihRest (system.supported_invoke active reply)
    obtain ⟨k, first, later⟩ := system.directed i j
    exact ⟨k, .invoke (first.evaluation answered) (later.evaluation resumed)⟩
  | @fresh branch rest value trace name avoid values logs on chosen _ _ ihBranch ihRest =>
    have shaped : (Body.fresh branch rest).FinitelySupported system.preserves := by
      simpa only [supportsFocus, Program.scopedBody, on, ite_true] using active
    cases shaped with
    | fresh orbit children continued =>
      obtain ⟨support, transport⟩ := orbit
      obtain ⟨representative, outside⟩ := Finset.exists_notMem (support ++ avoid).toFinset
      have clear : representative ∉ support ++ avoid := by simpa using outside
      have fresh : representative ∉ support := fun h => clear (List.mem_append_left _ h)
      obtain ⟨i, witnessed⟩ := ihBranch name chosen (by simpa [supportsFocus, Program.scopedBody, on] using children name)
      obtain ⟨j, generic⟩ := ihBranch representative (fun h => clear (List.mem_append_right _ h))
        (by simpa [supportsFocus, Program.scopedBody, on] using children representative)
      obtain ⟨l, after⟩ := ihRest (by simpa [supportsFocus, Program.scopedBody, on] using continued)
      obtain ⟨both, recorded, uniform⟩ := system.directed i j
      obtain ⟨k, opened, resumed⟩ := system.directed both l
      have actual := opened.evaluation (recorded.evaluation witnessed)
      have reference := opened.evaluation (uniform.evaluation generic)
      have freshMode : (system.stage k).opensNames = true := (system.openings k).trans on
      have other (x : Nat) (outside : x ∉ support) :
          ∃ v log, Evaluation (system.stage k) (.run (branch x)) v log := by
        obtain ⟨ρ, preserves, _, mapped⟩ := transport representative fresh x outside
        obtain ⟨log, seen⟩ := (preserves k).evaluation reference
        exact ⟨_, log, by simpa only [Renaming.control, mapped] using seen⟩
      exact ⟨k, .fresh_of freshMode actual support other (resumed.evaluation after)⟩
  | yield | returned => exact ⟨Classical.choice inferInstance, by constructor⟩

/-- A completed call's actual trace already exists in some stage, including
the name and subtrace recorded at each fresh opening. -/
theorem evaluation_union_iff (supported : system.FinitelySupported)
    (q : Request) (v : Value) (trace : List (Event Request Value Test RuleId)) :
    Evaluation system.union (.call q) v trace ↔ ∃ i, Evaluation (system.stage i) (.call q) v trace :=
  ⟨fun observed => system.evaluation_at observed supported True.intro,
    fun ⟨i, observed⟩ => (system.intoUnion i).evaluation observed⟩

theorem walk_union_iff (supported : system.FinitelySupported) (q : Request) (v : Value)
    (trace : List (Event Request Value Test RuleId)) :
    Walk system.union ⟨.call q, []⟩ trace ⟨.returned v, []⟩ ↔
      ∃ i, Walk (system.stage i) ⟨.call q, []⟩ trace ⟨.returned v, []⟩ :=
  (walk_iff system.union).trans ((system.evaluation_union_iff supported q v trace).trans
    (exists_congr fun i => (walk_iff (system.stage i)).symm))

theorem derivable_union_iff (supported : system.FinitelySupported) (q : Request) (v : Value) :
    system.union.derivable q v ↔ ∃ i, (system.stage i).derivable q v := by
  constructor
  · rintro ⟨trace, observed⟩
    obtain ⟨i, run⟩ := (system.evaluation_union_iff supported q v trace).mp observed
    exact ⟨i, trace, run⟩
  · rintro ⟨i, trace, observed⟩
    exact ⟨trace, (system.intoUnion i).evaluation observed⟩

/-- The least model of the union is the directed union of the least models. -/
theorem leastModel_union (supported : system.FinitelySupported) :
    system.union.leastModel = system.answers := by
  funext q v
  exact propext ((system.union.leastModel_iff_derivable q v).trans
    ((system.derivable_union_iff supported q v).trans
      (exists_congr fun i => ((system.stage i).leastModel_iff_derivable q v).symm)))

end DirectedPrograms

#print axioms DirectedPrograms.leastModel_union
#print axioms DirectedPrograms.walk_union_iff

section Controls

private abbrev Query := Option (Nat × Bool)
private abbrev Code := Body Query Unit Unit

private def opened (name : Nat) : Code :=
  .invoke (some (name, true)) (fun _ =>
    .invoke (some (0, true)) (fun _ => .check () (.yield ())))

private def close : Code := .fresh opened (.yield ())

private def controlProgram (available : Nat → Prop) (licensed : Prop) : Program Query Unit Unit Unit where
  entry q _ body := match q with
    | none => body = close
    | some (name, localAssumption) => available name ∧ localAssumption = true ∧ body = .yield ()
  holds _ := licensed
  opensNames := true

private def increasingPrograms (available : Nat → Nat → Prop) (licensed : Nat → Prop)
    (availableMono : ∀ {i j}, i ≤ j → ∀ {n}, available i n → available j n)
    (licensedMono : Monotone licensed) : DirectedPrograms Nat Query Unit Unit Unit where
  stage i := controlProgram (available i) (licensed i)
  opensNames := true
  openings _ := rfl
  directed i j := by
    have included {i k} (h : i ≤ k) :
        (controlProgram (available i) (licensed i)).Includes (controlProgram (available k) (licensed k)) := by
      refine ⟨?_, fun _ => licensedMono h, rfl⟩
      rintro (_ | ⟨name, localAssumption⟩) site body entered
      · exact entered
      · exact ⟨availableMono h entered.1, entered.2⟩
    exact ⟨max i j, included (Nat.le_max_left ..), included (Nat.le_max_right ..)⟩

private theorem local_answer {available : Nat → Prop} {licensed : Prop} {name : Nat} (h : available name) :
    (controlProgram available licensed).leastModel (some (name, true)) () := by
  refine (controlProgram available licensed).consequence_leastModel.le _ _ ?_
  exact ⟨(), .yield (), ⟨h, rfl, rfl⟩, rfl⟩

private theorem local_answer_only {available : Nat → Prop} {licensed : Prop} {name : Nat} {has : Bool}
    (h : (controlProgram available licensed).leastModel (some (name, has)) ()) : available name ∧ has = true := by
  obtain ⟨site, body, entered, _⟩ := (controlProgram available licensed).consequence_leastModel.ge _ _ h
  exact ⟨entered.1, entered.2.1⟩

private theorem root_answer {available : Nat → Prop} {licensed : Prop} (h : ∀ name, available name) (law : licensed) :
    (controlProgram available licensed).leastModel none () := by
  refine (controlProgram available licensed).consequence_leastModel.le _ _ ?_
  exact ⟨(), close, rfl, ⟨[], fun name _ => ⟨(), (), local_answer (h name), (), local_answer (h 0), law, rfl⟩⟩, rfl⟩

private theorem root_openings {available : Nat → Prop} {licensed : Prop}
    (h : (controlProgram available licensed).leastModel none ()) :
    ∃ support : List Nat, ∀ name ∉ support, available name ∧ licensed := by
  obtain ⟨site, body, entered, held⟩ := (controlProgram available licensed).consequence_leastModel.ge _ _ h
  change body = close at entered
  subst body
  obtain ⟨⟨avoid, each⟩, _⟩ := held
  refine ⟨avoid, fun name outside => ?_⟩
  obtain ⟨⟨⟩, ⟨⟨⟩, child, ⟨⟨⟩, _, law, _⟩⟩⟩ := each name outside
  exact ⟨(local_answer_only child).1, law⟩

private def uniform : DirectedPrograms Nat Query Unit Unit Unit :=
  increasingPrograms (fun i _ => 0 < i) (fun i => 1 < i)
    (by intro i j le n h; exact Nat.lt_of_lt_of_le h le)
    (by intro i j le h; exact Nat.lt_of_lt_of_le h le)

private def swapName (a b : Nat) : Renaming Query Unit Unit where
  names := Equiv.swap a b
  request := Equiv.optionCongr (Equiv.prodCongr (Equiv.swap a b) (Equiv.refl Bool))
  value := Equiv.refl Unit
  test := Equiv.refl Unit

private theorem swap_opened {a b : Nat} (fixes : (swapName a b).names 0 = 0) (name : Nat) :
    (swapName a b).body (opened name) = opened ((swapName a b).names name) := by
  change Body.invoke (some ((swapName a b).names name, true))
    (fun _ => Body.invoke (some ((swapName a b).names 0, true)) (fun _ => .check () (.yield ()))) = _
  rw [fixes]
  rfl

private theorem swap_close {a b : Nat} (fixes : (swapName a b).names 0 = 0) : (swapName a b).body close = close := by
  change Body.fresh (fun name => (swapName a b).body (opened ((swapName a b).names.symm name))) (.yield ()) = close
  simp only [swap_opened fixes, Equiv.apply_symm_apply]
  rfl

private theorem uniform_swap {a b : Nat} (fixes : (swapName a b).names 0 = 0) : uniform.preserves (swapName a b) := by
  intro i
  refine ⟨?_, fun _ h => h⟩
  rintro (_ | ⟨name, localAssumption⟩) site body entered
  · change body = close at entered
    subst body
    exact swap_close fixes
  · obtain ⟨available, localFact, rfl⟩ := entered
    exact ⟨available, localFact, rfl⟩

private theorem uniform_supports : uniform.FinitelySupported := by
  rintro i (_ | ⟨name, localAssumption⟩) site body entered
  · change body = close at entered
    subst body
    refine .fresh ⟨[0], ?_⟩ (fun _ => .invoke (fun _ => .invoke (fun _ => .check (.yield ())))) (.yield ())
    intro a freshA b freshB
    have fixes : (swapName a b).names 0 = 0 := Equiv.swap_apply_of_ne_of_ne
      (fun same => freshA (by simp [← same])) (fun same => freshB (by simp [← same]))
    exact ⟨swapName a b, uniform_swap fixes, Equiv.swap_apply_left a b,
      (swap_opened fixes a).trans (congrArg opened (Equiv.swap_apply_left a b))⟩
  · obtain ⟨_, _, rfl⟩ := entered
    exact .yield ()

-- The later guard joins the earlier assumption-dependent premise in one stage.
example (name : Nat) :
    let child n : List (Event Query Unit Unit Unit) :=
      [.push (some (n, true)), .enter (), .yield (), .pop (),
       .push (some (0, true)), .enter (), .yield (), .pop (), .checked (), .yield ()]
    let trace := [.enter (), .fresh name (child name), .yield ()]
    Evaluation uniform.union (.call none) () trace ∧
      (∃ i, Evaluation (uniform.stage i) (.call none) () trace) ∧
      ¬ (uniform.stage 1).derivable none () := by
  dsimp only
  have localProof (n : Nat) : Evaluation (uniform.stage 2) (.call (some (n, true))) () [.enter (), .yield ()] :=
    .enter ⟨Nat.zero_lt_succ 1, rfl, rfl⟩ (.yield ())
  have branchProof (n : Nat) : Evaluation (uniform.stage 2) (.run (opened n)) ()
      [.push (some (n, true)), .enter (), .yield (), .pop (),
       .push (some (0, true)), .enter (), .yield (), .pop (), .checked (), .yield ()] :=
    .invoke (localProof n) (.invoke (localProof 0) (.check (show 1 < 2 by decide) (.yield ())))
  have proved := Evaluation.enter (P := uniform.stage 2) (q := none) (r := ()) (b := close) rfl
    (.fresh (name := name) (avoid := []) rfl (by simp) (fun n _ => branchProof n) (.yield ()))
  have atUnion := (uniform.intoUnion 2).evaluation proved
  refine ⟨atUnion, (uniform.evaluation_union_iff uniform_supports _ _ _).mp atUnion, ?_⟩
  intro tooSoon
  obtain ⟨avoid, each⟩ := root_openings (((uniform.stage 1).leastModel_iff_derivable _ _).mpr tooSoon)
  obtain ⟨name, fresh⟩ := Finset.exists_notMem avoid.toFinset
  exact (by decide : ¬ 1 < 1) (each name (by simpa using fresh)).2

-- With the same name and no local assumption, the premise remains unavailable.
example (name : Nat) : ¬ (uniform.stage 2).leastModel (some (name, false)) () :=
  fun h => Bool.false_ne_true (local_answer_only h).2

private def prefixes : DirectedPrograms Nat Query Unit Unit Unit :=
  increasingPrograms (fun i n => n < i) (fun _ => True)
    (by intro i j le n h; exact Nat.lt_of_lt_of_le h le) (fun _ _ _ h => h)

-- Cofinite proof branches without a common nominal support can first hold
-- at the union, even with no change to the meaning of the guards.
private theorem cofinite_without_uniform_support : prefixes.union.leastModel none () ∧
    ∀ i, ¬ (prefixes.stage i).leastModel none () := by
  have same : prefixes.union = controlProgram (fun _ => True) True := by
    have entries : prefixes.union.entry = (controlProgram (fun _ => True) True).entry := by
      funext q site body
      apply propext
      cases q with
      | none => exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
      | some argument =>
        obtain ⟨name, has⟩ := argument
        exact ⟨fun ⟨_, h⟩ => ⟨True.intro, h.2⟩, fun h => ⟨name + 1, Nat.lt_succ_self _, h.2⟩⟩
    have guards : prefixes.union.holds = (controlProgram (fun _ => True) True).holds := by
      funext guard
      exact propext ⟨fun _ => True.intro, fun h => ⟨0, h⟩⟩
    exact Program.mk.injEq .. |>.mpr ⟨entries, guards, rfl⟩
  refine ⟨same.symm ▸ root_answer (fun _ => True.intro) True.intro, fun i h => ?_⟩
  obtain ⟨avoid, each⟩ := root_openings h
  let name := (i :: avoid).foldr max 0 + 1
  have above (x : Nat) (member : x ∈ i :: avoid) : x < name :=
    Nat.lt_succ_of_le (List.le_max_of_le' 0 member le_rfl)
  exact (Nat.not_lt_of_ge (above i (by simp)).le)
    (each name (fun inside => Nat.lt_irrefl _ (above _ (by simp [inside])))).1

end Controls

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
