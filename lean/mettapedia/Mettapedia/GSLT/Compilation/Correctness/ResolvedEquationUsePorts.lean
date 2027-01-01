module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseReplay

/-! # Typed calls inside an equation guard

The presentation interpretation keeps the witness of each premise.
Each intermediate substitution is checked, each child selects an
actual formation, and a quantified body is checked once per member.
The witness list and the ordered visit list are preserved by replay.

The guard calls here use the presented values. They give conditional
firings at any available equality, by reflexivity. Conditional firing
alone permits a change of representatives and need not give such a
typed presentation witness.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedEquationExecution (Orientation orientedRule)
open ScopedPremiseCorrespondence
open EquationClosure (Theory)
open TypedOccurrences (Typing Sites)
open TypedFirings (compile Sequence portVisits)
open OpenTypingSearch (Test)

variable {notationLanguage l lang : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  (v : Visit notationLanguage R) (side : Orientation)
  (judge : Typing) (Γ : List TypeExpr) (s t : Pattern) (d : Receipt)

def frame (q : Equation) (dir : Orientation) :=
  EquationFormation.initial (orientedRule q dir) (EquationFirings.orient q dir .schematic)

/-- The guard always runs on the input assignment recorded in this
receipt and returns its middle assignment. The frame can depend on
which endpoint was matched. -/
theorem InstanceAt.guards {src : Conditions} {q dir depth s t d}
    (used : InstanceAt src q dir depth s t d) :
    src (frame q dir) q.premises d.initial d.final ∧
      ∀ alt : Conditions, alt (frame q dir) q.premises d.initial d.final →
        InstanceAt alt q dir depth s t d := by
  unfold InstanceAt at used ⊢
  unfold frame EquationFirings.orient
  dsimp only [EquationClosure.usable]
  dsimp only at used
  split
  · rename_i raw
    rw [ite_eq_left raw] at used
    cases d with
    | declared => contradiction
    | rule =>
      obtain ⟨hit,done,out⟩ := used
      simp only [ite_true,EquationFirings.ordinary,EquationFormation.initial,Receipt.initial,Receipt.final]
      rw [ScopedEquationExecution.orientedRule_premises] at *
      exact ⟨done,fun _ h => ⟨hit,h,out⟩⟩
  · rename_i raw
    rw [ite_eq_right raw] at used
    split
    · rename_i computed
      rw [ite_eq_left computed] at used
      cases d with
      | declared => contradiction
      | rule =>
        obtain ⟨hs,ht,hit,done,out⟩ := used
        simp only [EquationFormation.initial,Receipt.initial,Receipt.final]
        rw [ScopedEquationExecution.orientedRule_premises] at *
        exact ⟨done,fun _ h => ⟨hs,ht,hit,h,out⟩⟩
    · rename_i computed
      rw [ite_eq_right computed] at used
      cases bound : (orientedRule q dir).bindings with
      | none => rw [bound] at used; contradiction
      | some spec =>
        rw [bound] at used
        cases d with
        | rule => contradiction
        | declared =>
          obtain ⟨ok,hs,ht,hit,done,merged,out⟩ := used
          simp only [ok,ite_true,true_and,EquationFirings.declared,EquationFormation.initial,
            Receipt.initial,Receipt.final]
          rw [ScopedEquationExecution.orientedRule_premises] at *
          exact ⟨done,fun _ h => ⟨hs,ht,hit,h,merged,out⟩⟩

variable (env : Engine.RelationEnv) (sites : Sites lang) (ws : List Witness) (ids : List sites.Site)

/-- An actual source derivation for each operation in the guard, in
the order in which the caller obtains and uses the substitutions. -/
def Evidence (f : TypedOccurrences.Formation) : Conditions :=
  fun site ps initial final =>
    ∃ tr : TypedOccurrences.WithTyping.Ports env lang sites judge Γ site f.locals
      initial ps f.premises ws final, portVisits tr = ids

def Instructions (f : TypedOccurrences.Formation) : Tests :=
  fun ts initial final =>
    Sequence (compile env sites) judge Γ f.locals initial ts f.premises ws final ids

theorem ports_iff (f site ps initial final) :
    Evidence judge Γ env sites ws ids f site ps initial final ↔
      Instructions judge Γ env sites ws ids f
        (RequestInputs.tests .schematic site ps) initial final := by
  constructor
  · rintro ⟨tr,rfl⟩
    exact TypedFirings.issuePorts tr
  · intro step
    exact TypedFirings.recoverPorts step site ps rfl

abbrev Direct := Source v side judge Γ s t d (Evidence judge Γ env sites ws ids)

theorem direct_iff :
    Selected v side judge Γ s t d (Instructions judge Γ env sites ws ids) ↔
      Direct v side judge Γ s t d env sites ws ids :=
  selected_iff v side judge Γ s t d (ports_iff judge Γ env sites ws ids)

theorem Direct.ports (ok : Direct v side judge Γ s t d env sites ws ids) :
    ∃ f, formation v side = .ok f ∧
      Evidence judge Γ env sites ws ids f (frame v.law side) v.law.premises d.initial d.final := by
  obtain ⟨f,formed,_,used⟩ := ok
  exact ⟨f,formed,used.guards.1⟩

theorem Direct.order (ok : Direct v side judge Γ s t d env sites ws ids) :
    ids.map (fun i => (sites.index i).val) = AuthoredStages.RuleObservations.sequence ws ∧
      d.final = ModuleReplay.finish d.initial ws := by
  obtain ⟨_,_,tr,rfl⟩ := Direct.ports v side judge Γ s t d env sites ws ids ok
  exact ⟨AuthoredStages.RuleObservations.port_order tr,
    (ModuleReplay.sequence_data (TypedFirings.issuePorts tr)).2⟩

variable {judge} (inspect : Check judge)

def sequence (f ts ini last) :
    Test (Instructions judge Γ env sites ws ids f ts ini last) := by
  by_cases same : last = ModuleReplay.finish ini ws
  · subst last
    exact ModuleReplay.sequence inspect (compile env sites) Γ f.locals ini ts f.premises ws ids
  · exact .impossible (fun h => same (ModuleReplay.sequence_data h).2)

def replayDirect : Test (Direct v side judge Γ s t d env sites ws ids) :=
  (replayWith v side inspect Γ s t d (holds := Instructions judge Γ env sites ws ids)
    (sequence Γ env sites ws ids inspect)).via (direct_iff ..)

theorem direct_replay :
    (∃ n, (replayDirect v side Γ s t d env sites ws ids inspect).run n = true) ↔
      Direct v side judge Γ s t d env sites ws ids :=
  succeeds _

theorem materialized (rows : List RewriteRule) {origin : Nat → Nat}
    {A : Type} {read : Nat → Option A} {record : sites.Site → A}
    (present : sites.represented rows origin read record)
    (h : Direct v side judge Γ s t d env sites ws ids) (T : Theory) :
    Instance v side judge Γ s t d env {lang with rewrites := rows} T ∧
      ∃ vs, Inputs.PremisesValid .schematic env {lang with rewrites := rows}
        (frame v.law side) d.initial v.law.premises vs d.final (.equational T) ∧
        Witness.mapRulesList origin vs = ws ∧
        (AuthoredStages.RuleObservations.sequence vs).mapM read = some (ids.map record) := by
  obtain ⟨f,checked,values,used⟩ := h
  obtain ⟨⟨trace,rfl⟩,replace⟩ := used.guards
  obtain ⟨vs,ran,back,order⟩ := trace.projects present
  have good := premisesValid_equational_of_presentation T vs ran
  exact ⟨⟨_,checked,values,replace _ ⟨vs,good⟩⟩,vs,good,back,order⟩

theorem Direct.conditional (known : sites.direct)
    (ok : Direct v side judge Γ s t d env sites ws ids) (T : Theory) :
    Instance v side judge Γ s t d env lang T := by
  have rows : sites.represented lang.rewrites id some (fun i => (sites.index i).val) := fun i =>
    ⟨_,(List.getElem?_eq_getElem (sites.index i).isLt).trans (congrArg some (known i).symm),rfl,rfl⟩
  exact (materialized v side Γ s t d env sites ws ids _ rows ok T).1

/-! ## Intermediate substitutions under conditional equality -/

private theorem retained {eq : Pattern → Pattern → Bool} {bs more final : Bindings}
    (merged : mergeBindingsWith eq bs more = some final) : bs ⊆ final := by
  induction more generalizing bs with
  | nil => cases merged; exact List.Subset.refl _
  | cons pair tail ih =>
    obtain ⟨x,p⟩ := pair
    simp only [mergeBindingsWith,List.foldlM_cons] at merged
    cases h : bs.find? (fun row => row.1 == x) with
    | none =>
      rw [h] at merged
      exact fun _ m => ih (bs := (x,p)::bs) merged (List.mem_cons_of_mem _ m)
    | some row =>
      obtain ⟨y,a⟩ := row
      simp only [h] at merged
      split at merged
      · exact ih (bs := bs) merged
      · contradiction

private theorem extended {env lang site bs p w final T}
    (step : Inputs.PremiseValid .schematic env lang site bs p w final (.equational T)) :
    bs ⊆ final ∧ ModuleReplay.returned bs w = final := by
  cases step with
  | equationalFreshness holds =>
    rw [Guard.read_fresh,Guard.fresh] at holds
    split at holds
    · split at holds
      · cases List.mem_singleton.mp holds
        exact ⟨List.Subset.refl _,rfl⟩
      · contradiction
    · contradiction
  | equationalQuery read =>
    obtain ⟨_,_,_,_,_,_,merged⟩ := read
    exact ⟨retained (eq := (· == ·)) merged,rfl⟩
  | equationalStep _ _ _ _ _ _ solved =>
    obtain ⟨known,entered,merged⟩ := Option.bind_eq_some_iff.mp solved
    obtain ⟨extra,_,built⟩ := Option.bind_eq_some_iff.mp entered
    have first := retained (eq := (· == ·)) (more := extra) (bs := bs) built
    exact ⟨fun _ m => retained (eq := Inputs.schematic.equality) merged (first m),rfl⟩
  | equationalForAll => exact ⟨List.Subset.refl _,rfl⟩

theorem Assigned.restrict {judge Γ ctx initial final}
    (ok : Assigned judge Γ ctx final) (sub : initial ⊆ final) : Assigned judge Γ ctx initial := by
  constructor
  · intro p present
    obtain ⟨recorded,seen⟩ := ok.1 _ (sub present)
    refine ⟨recorded,?_⟩
    unfold Bindings.lookup
    cases h : initial.find? (fun row => row.1 == p.1) with
    | none => exact (List.find?_eq_none.mp h p present (beq_self_eq_true _)).elim
    | some row =>
      have key : row.1 = p.1 := by simpa using List.find?_some h
      have read := (ok.1 _ (sub (List.mem_of_find?_eq_some h))).2
      rw [key] at read
      exact read.symm.trans seen
  · intro x Δ a defined t read
    have member := List.mem_of_find?_eq_some (ScopedInputs.lookup_iff.mp read)
    exact ok.2 x Δ a defined t (ok.1 _ (sub member)).2

/-- Only new entries can be added to a threaded assignment. In a
quantified premise the temporary member bindings stay local. Thus
checking the returned assignment also checks every earlier prefix,
even if changing a representative was needed inside a condition. -/
theorem guard_history {judge Γ ctx env lang site initial ps ws final T}
    (typed : Assigned judge Γ ctx final)
    (ran : Inputs.PremisesValid .schematic env lang site initial ps ws final (.equational T)) :
    initial ⊆ final ∧ ModuleReplay.finish initial ws = final ∧
      ∀ k, Assigned judge Γ ctx (ModuleReplay.finish initial (ws.take k)) := by
  induction ws generalizing site initial ps with
  | nil =>
    cases ran
    exact ⟨List.Subset.refl _,rfl,fun _ => by rw [List.take_nil]; exact typed⟩
  | cons w tail ih =>
    cases ran with
    | equationalCons head rest =>
      obtain ⟨first,rfl⟩ := extended head
      obtain ⟨later,finish,accepted⟩ := ih rest
      have sub : initial ⊆ final := fun _ h => later (first h)
      exact ⟨sub,finish,fun k => by cases k <;> first | exact typed.restrict sub | exact accepted _⟩

theorem Instance.history (T : Theory) (ok : Instance v side judge Γ s t d env lang T) :
    ∃ f ws, formation v side = .ok f ∧
      Inputs.PremisesValid .schematic env lang (frame v.law side) d.initial v.law.premises ws d.final
        (.equational T) ∧ ModuleReplay.finish d.initial ws = d.final ∧
      ∀ k, Assigned judge Γ f.locals (ModuleReplay.finish d.initial (ws.take k)) := by
  obtain ⟨f,computed,⟨_,_,typed,_⟩,used⟩ := ok
  have last : Assigned judge Γ f.locals d.final := by
    cases d with
    | rule => exact typed.2
    | declared => exact typed.2.1
  obtain ⟨ws,ran⟩ := used.guards.1
  exact ⟨f,ws,computed,ran,(guard_history last ran).2⟩

#print axioms Instance.history
#print axioms InstanceAt.guards
#print axioms direct_iff
#print axioms Direct.order
#print axioms direct_replay
#print axioms materialized

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use
