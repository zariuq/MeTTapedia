module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Plain
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.EventMultiplicityRuns
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.EventMultiplicityRealization

/-!
# Realization by rule occurrences

A plain program uses its sites as the codes of its ambient rules. Each held
rule has its own occurrence identity and a code in the other summand. The
ordinary program obtained from these declarations has one site per ambient
site and one per held occurrence.

The held-rule step and the ordinary program have exactly the same admitted
choices at corresponding states. The realization retains the used occurrence,
the selected atoms, and the successor. This applies when different sites
carry equal rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.IndexedProgram

open Interface (Frames)

universe uO uT uH uE uOcc uR uZ uSite

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {O : Type uOcc} {R : Type uR} {Z : Type uZ}

section

variable (P : Program.{uO, uT, uSite} Tm) (held : Finset R) (rule : R → Rule Tm) (zone : R → Z)

/-- The site of every ambient rule and the identity of every persistent held rule. -/
def program : Program.{uO, uT, max uSite uR} Tm :=
  ⟨P.Site ⊕ {ρ : R // ρ ∈ held}, Sum.elim P.rule (rule ∘ Subtype.val)⟩

/-- Each ambient site names its own rule. Held rules use ordinary rule codes
in the other summand. -/
abbrev codes : Codes Tm (P.Site ⊕ Rule Tm) Z :=
  Codes.ofRules (Sum.elim P.rule id)

/-- Exactly the codes of the ambient sites are available as ambient rules. -/
abbrev ambient : Set (P.Site ⊕ Rule Tm) := Set.range Sum.inl

/-- Hold each named rule persistently and without captured arguments. -/
def state (s : State Tm O) : RState Tm O R (P.Site ⊕ Rule Tm) Z :=
  holding s held (Sum.inr ∘ rule) zone

theorem state_closed (s : State Tm O) : (state P held rule zone s).Closed :=
  closed_holding s held (Sum.inr ∘ rule) zone

def useAt : (program P held rule).Site → Use (P.Site ⊕ Rule Tm) R
  | .inl i => .ambient (.inl i)
  | .inr ρ => .held ρ.1

theorem useAt_available (s : State Tm O) (i : (program P held rule).Site) :
    (state P held rule zone s).Available (ambient P) (useAt P held rule i) := by
  cases i with
  | inl i => exact ⟨i, rfl⟩
  | inr ρ => exact ρ.2

def siteOfUse {s : State Tm O} (u : Use (P.Site ⊕ Rule Tm) R)
    (available : (state P held rule zone s).Available (ambient P) u) :
    (program P held rule).Site :=
  match u with
  | .ambient (.inl i) => .inl i
  | .ambient (.inr _) => False.elim (by
      obtain ⟨i, impossible⟩ := available
      cases impossible)
  | .held ρ => .inr ⟨ρ, available⟩

theorem ruleAt_siteOfUse {s : State Tm O} (u : Use (P.Site ⊕ Rule Tm) R)
    (available : (state P held rule zone s).Available (ambient P) u) :
    (program P held rule).rule (siteOfUse P held rule zone u available) =
      ((codes (Z := Z) P).unfold ((state P held rule zone s).codeOf u)).toRule := by
  rcases u with (i | r)| ρ
  · rfl
  · obtain ⟨i, bad⟩ := available
    cases bad
  · rfl

theorem ruleAt_useAt {s : State Tm O} (i : (program P held rule).Site) :
    ((codes (Z := Z) P).unfold ((state P held rule zone s).codeOf (useAt P held rule i))).toRule =
      (program P held rule).rule i := by
  cases i <;> rfl

abbrev FiringAt (E : Extensions.{uO,uH,uE} Hom) (s : State Tm O) :=
  RFiring O R E (codes P) (state P held rule zone s)

variable {E : Extensions.{uO,uH,uE} Hom} {s : State Tm O}

def project (f : FiringAt P held rule zone E s)
    (available : (state P held rule zone s).Available (ambient P) f.use) :
    Firing O E (program P held rule) s.frame :=
  ⟨f.spec.toRule, ⟨siteOfUse P held rule zone f.use available,
    ruleAt_siteOfUse P held rule zone f.use available⟩, f.ext, f.opening, f.selection, f.seen⟩

def lift (g : Firing O E (program P held rule) s.frame) :
    FiringAt P held rule zone E s :=
  let u := useAt P held rule g.site
  let same := (ruleAt_useAt P held rule zone (s := s) g.site).trans g.rule_site
  let opening := cast (congrArg (fun r : Rule Tm => Hom r.locals (E.target g.ext)) same.symm) g.opening
  ⟨u, g.ext, opening, g.selection, g.seen, [], [], [], []⟩

theorem project_lift (g : Firing O E (program P held rule) s.frame) :
    project P held rule zone (lift P held rule zone g)
      (useAt_available P held rule zone s g.site) = g := by
  obtain ⟨r, ⟨i, agrees⟩, ext, opening, selection, seen⟩ := g
  subst r
  cases i <;> rfl

variable (X : Frames Tm Hom) [DecidableEq O]

theorem project_admits (f : FiringAt P held rule zone E s) (h : f.Admits X (ambient P)) :
    (project P held rule zone f h.1.2.2.available).Admits X s := by
  have plain : f.spec.Plain := Spec.plain_ofRule _
  exact ((f.admits_plain X (state_closed P held rule zone s) plain _).mp h).1

theorem lift_admits (g : Firing O E (program P held rule) s.frame) (h : g.Admits X s) :
    (lift P held rule zone g).Admits X (ambient P) := by
  let f := lift P held rule zone g
  have plain : f.spec.Plain := Spec.plain_ofRule _
  apply (f.admits_plain X (state_closed P held rule zone s) plain _).mpr
  refine ⟨?_, ?_⟩
  · have admitted : (project P held rule zone f (useAt_available P held rule zone s g.site)).Admits X s :=
      (project_lift P held rule zone g).symm ▸ h
    exact admitted
  · exact (f.ruleShapes_iff_ofRules (state_closed P held rule zone s) (ambient P)).mpr
      ⟨useAt_available P held rule zone s g.site, rfl, rfl, rfl, rfl⟩

theorem lift_project (f : FiringAt P held rule zone E s) (h : f.Admits X (ambient P)) :
    lift P held rule zone (project P held rule zone f h.1.2.2.available) = f := by
  obtain ⟨available, made, installed, removed, published⟩ :=
    (f.ruleShapes_iff_ofRules (state_closed P held rule zone s) (ambient P)).mp h.1.2.2
  obtain ⟨use, ext, opening, selection, seen, makes, installs, removes, publishes⟩ := f
  simp only at made installed removed published
  subst makes installs removes publishes
  rcases use with (i | r)| ρ
  · rfl
  · obtain ⟨i, bad⟩ := available
    cases bad
  · rfl

/-- The bijection retains the chosen site and every other part of the firing. -/
def firingEquiv (s : State Tm O) :
    {g : Firing O E (program P held rule) s.frame // g.Admits X s} ≃
      {f : FiringAt P held rule zone E s // f.Admits X (ambient P)} where
  toFun g := ⟨lift P held rule zone g.1, lift_admits P held rule zone X g.1 g.2⟩
  invFun f := ⟨project P held rule zone f.1 f.2.1.2.2.available,
    project_admits P held rule zone X f.1 f.2⟩
  left_inv g := Subtype.ext (project_lift P held rule zone g.1)
  right_inv f := Subtype.ext (lift_project P held rule zone X f.1 f.2)

variable [DecidableEq R]

theorem lift_result (g : Firing O E (program P held rule) s.frame) :
    (lift P held rule zone g).result X = state P held rule zone (g.result X s) := by
  have projected := congrArg (fun (f : Firing O E (program P held rule) s.frame) => f.result X s)
    (project_lift P held rule zone g)
  exact (RFiring.result_holding X (lift P held rule zone g) rfl rfl).trans
    (congrArg (state P held rule zone) projected)

/-- Every plain program, with any persistent held rules, has its original
choices and successors on the held-rule step. The labels keep the identity
of each used occurrence. -/
def realization (E : Extensions.{uO,uH,uE} Hom) :
    Interface.EventMultiplicity.Realization
      ((step X O E (program P held rule)).toStep.eventSystem
        (fun {_} g => (useAt P held rule g.site, g.selection)))
      ((rstep X O R E (codes (Z := Z) P) (ambient P)).toStep.eventSystem
        (fun {_} f => (f.use, f.selection))) where
  state := state P held rule zone
  choices s := firingEquiv P held rule zone X s
  actions _ _ := rfl
  successors s g := (lift_result P held rule zone X (s := s) g.1).symm

end

#print axioms firingEquiv
#print axioms lift_result
#print axioms realization

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.IndexedProgram
