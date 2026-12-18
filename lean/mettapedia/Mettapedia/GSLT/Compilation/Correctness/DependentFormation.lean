module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls
public import Mettapedia.GSLT.LanguageDef.DependentSignatures
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveRuleReadout

/-!
# Ordered calls for a dependent signature

The dependent calculus already supplies the rules for formation,
abstraction, application and conversion. A declaration gives one
additional site for its fully applied form. The site first checks the
formation of the entire declaration, then checks each field in the
written order. Earlier actuals determine the dependent types of later
ones. The result is the declared type at exactly this substitution.

Judgments in an open context include a derivation of the context.
No particular family, index type or fixed arity is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentFormation

open Mettapedia.GSLT.LanguageDef.DependentSignatures (Profile)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitiveRuleSignature (Judgment judgment premiseCount hypothesis)
open Mettapedia.TypeTheory.JudgmentDerivation (Signature Derivation)

variable {H : Type} {n : Nat}

/-- All declaration sites are looked up in the same ambient theory. -/
structure Program (H : Type) where
  rules : Rules H
  profiles : List (DeclName × Profile H)
  registered : ∀ i : Fin profiles.length, rules.constantType (profiles.get i).1 =
    some (profiles.get i).2.type

abbrev Program.Index (P : Program H) := Fin P.profiles.length
abbrev Program.profile (P : Program H) (i : P.Index) := (P.profiles.get i).2
abbrev Program.name (P : Program H) (i : P.Index) := (P.profiles.get i).1

inductive Query (H : Type)
  | typing (j : Judgment H)
  | context {n : Nat} (Γ : Ctx H n)
  | check (j : Judgment H)

variable (P : Program H)

def Meaning : Query H → Prop
  | .typing j => FormationSensitive.Typing P.rules j.context j.subject j.type
  | .context Γ => FormationSensitive.ContextFormation P.rules Γ
  | .check j => FormationSensitive.Judgment P.rules j.context j.subject j.type

/-- The oldest argument is checked first. In the bound syntax that
argument is the last variable in the context. -/
def fields (p : Profile H) (Γ : Ctx H n) (σ : Sub H p.arity n) : List (Query H) :=
  List.ofFn fun i : Fin p.arity =>
    Query.typing (judgment Γ (σ i.rev) (subst σ (p.arguments.lookup i.rev)))

theorem fields_iff (p : Profile H) (Γ : Ctx H n) (σ : Sub H p.arity n) :
    (∀ q ∈ fields p Γ σ, Meaning P q) ↔ FormationSensitive.CtxMor P.rules p.arguments Γ σ := by
  constructor
  · intro checked j
    have entry := checked _ (List.mem_ofFn.mpr ⟨j.rev,rfl⟩)
    simpa only [Fin.rev_rev,Meaning,judgment] using entry
  · intro ready q member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
    exact ready i.rev

def root (i : P.Index) (Γ : Ctx H n) (σ : Sub H (P.profile i).arity n) : Query H :=
  .typing (judgment Γ ((P.profile i).apply (.const (P.name i)) σ) (subst σ (P.profile i).result))

def requirements (i : P.Index) (Γ : Ctx H n) (σ : Sub H (P.profile i).arity n)
    (level : H) : List (Query H) :=
  .typing (judgment .nil (P.profile i).type (.head level)) :: fields (P.profile i) Γ σ

theorem requirement_count (i : P.Index) (Γ : Ctx H n) (σ : Sub H (P.profile i).arity n)
    (level : H) : (requirements P i Γ σ level).length = (P.profile i).arity + 1 := by
  simp [requirements,fields]

/-- Every typing premise has a child. In particular the declaration's
formation is required even at a nullary use. -/
inductive Instruction : Query H → List (Query H) → Type
  | primitive {j : Judgment H} (r : FormationSensitiveRuleSignature.Rule P.rules j) :
      Instruction (.typing j) (List.ofFn fun i => Query.typing (hypothesis r i))
  | apply {n : Nat} (i : P.Index) (Γ : Ctx H n) (σ : Sub H (P.profile i).arity n)
      (u : H) (universeHead : P.rules.isUniverse u) :
      Instruction (root P i Γ σ) (requirements P i Γ σ u)
  | empty : Instruction (.context .nil) []
  | extend {n : Nat} {Γ : Ctx H n} {a : Tm H n} {u : H} (univ : P.rules.isUniverse u) :
      Instruction (.context (.snoc Γ a)) [.context Γ,.typing (judgment Γ a (.head u))]
  | check {j : Judgment H} : Instruction (.check j) [.context j.context,.typing j]

inductive Site
  | primitive (label : FormationSensitiveRuleReadout.Label)
  | declaration (position : P.Index)
  | empty
  | extend
  | check

def site {j ps} : Instruction P j ps → Site P
  | .primitive r => .primitive (FormationSensitiveRuleReadout.label r)
  | .apply i .. => .declaration i
  | .empty => .empty
  | .extend _ => .extend
  | .check => .check

def signature : Signature where
  Judgment := Query H
  Rule j := Σ ps, Instruction P j ps
  Premise r := Fin r.1.length
  hypothesis r i := r.1.get i

def layout : JudgmentCalls.Layout (signature P) where
  Site := Site P
  site r := site P r.2
  count r := r.1.length
  port _ := Equiv.refl _

abbrev Provable (q : Query H) := Nonempty (Derivation (signature P) q)
abbrev Answers (q : Query H) := ∃ proof, JudgmentCalls.returns (layout P) q proof

variable {P}

theorem Instruction.sound {j ps} (r : Instruction P j ps)
    (children : ∀ q ∈ ps, Meaning P q) : Meaning P j := by
  cases r with
  | primitive rule =>
    exact ((FormationSensitiveRuleSignature.typingAlgebra P.rules).conclude rule
      (fun i => ⟨children _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩)).down
  | apply i Γ σ u universeHead =>
    have formed := children _ (List.mem_cons_self ..)
    have typed := (fields_iff P _ _ _).mp (fun _ h => children _ (List.mem_cons_of_mem _ h))
    exact ((P.profile i).application σ (.constant (P.registered i) formed universeHead) typed).typing
  | empty => exact FormationSensitive.ContextFormation.nil
  | @extend n Γ a u univ =>
    exact FormationSensitive.ContextFormation.snoc (children (.context Γ) (by simp))
      (children (.typing (judgment Γ a (.head u))) (by simp)) univ
  | @check j =>
    exact FormationSensitive.Judgment.mk (children (.context j.context) (by simp))
      (children (.typing j) (by simp))

theorem sound {q} (h : Provable P q) : Meaning P q := by
  obtain ⟨d⟩ := h
  refine Derivation.rec (S := signature P) (motive := fun j _ => Meaning P j) ?_ d
  intro _ r _ ih
  exact r.2.sound (fun q mem => by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ih i)

theorem prove {q ps} (r : Instruction P q ps) (children : ∀ p ∈ ps, Provable P p) :
    Provable P q :=
  ⟨.node ⟨ps,r⟩ (fun i => Classical.choice (children _ (List.get_mem ps i)))⟩

theorem primitive {j : Judgment H} (d : FormationSensitiveRuleSignature.Tree P.rules j) :
    Provable P (.typing j) := by
  refine Derivation.rec (S := FormationSensitiveRuleSignature.signature P.rules)
    (motive := fun j _ => Provable P (.typing j)) ?_ d
  intro _ rule _ children
  refine prove (.primitive rule) ?_
  intro _ member
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  exact children i

theorem typing {Γ : Ctx H n} {t a} (h : FormationSensitive.Typing P.rules Γ t a) :
    Provable P (.typing (judgment Γ t a)) := by
  obtain ⟨tree⟩ := FormationSensitiveRuleSignature.complete h
  exact primitive tree

theorem context {Γ : Ctx H n} (h : FormationSensitive.ContextFormation P.rules Γ) :
    Provable P (.context Γ) := by
  induction h with
  | nil => exact prove .empty (by simp)
  | snoc _ formed univ ih =>
    refine prove (.extend univ) ?_
    intro _ member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ih
    · exact typing formed

theorem complete {q} (h : Meaning P q) : Provable P q := by
  cases q with
  | typing j => exact typing h
  | context Γ => exact context h
  | check j =>
    change FormationSensitive.Judgment P.rules j.context j.subject j.type at h
    refine prove .check ?_
    intro _ member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact context h.context
    · exact typing h.typing

theorem answers_iff (q : Query H) : Answers P q ↔ Meaning P q :=
  (JudgmentCalls.answers_iff (layout P) q).trans ⟨sound,complete⟩

theorem formation {Γ : Ctx H n} (t a : Tm H n) :
    Answers P (.check (judgment Γ t a)) ↔ FormationSensitive.Judgment P.rules Γ t a :=
  answers_iff _

theorem answers_node {S : Signature} (L : JudgmentCalls.Layout S)
    {j : S.Judgment} (r : S.Rule j) :
    (∃ children, JudgmentCalls.returns L j (.node j r children)) ↔
      ∀ p : S.Premise r, Nonempty (Derivation S (S.hypothesis r p)) := by
  constructor
  · rintro ⟨xs,answer⟩
    obtain ⟨d,emitted,_⟩ := (JudgmentCalls.returns_iff _ _ _).mp answer
    cases d with
    | node rule children =>
      rw [JudgmentCalls.emit_node] at emitted
      obtain ⟨_,same,_⟩ := JudgmentCalls.Tree.node.inj emitted
      obtain rfl := eq_of_heq same
      exact fun i => ⟨children i⟩
  · intro all
    let d := Derivation.node (S := S) r (fun i => Classical.choice (all i))
    have answer := (JudgmentCalls.returns_iff L j (JudgmentCalls.emit L d)).mpr
      ⟨d,rfl,fun _ e => JudgmentCalls.emit_injective _ e⟩
    unfold d at answer
    rw [JudgmentCalls.emit_node] at answer
    exact ⟨_,answer⟩

theorem at_instruction {q ps} (r : Instruction P q ps) :
    (∃ children, JudgmentCalls.returns (layout P) q (.node q ⟨ps,r⟩ children)) ↔
      ∀ p ∈ ps, Meaning P p := by
  refine (answers_node (layout P) (j := q) ⟨ps,r⟩).trans ?_
  constructor
  · intro all p member
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
    exact sound (all i)
  · intro all i
    exact complete (all _ (List.get_mem ps i))

/-- Each declaration yields a direct call with exactly its own children.
The returned proof retains the declaration position and substitution. -/
theorem application (i : P.Index) (Γ : Ctx H n) (σ : Sub H (P.profile i).arity n)
    {u : H} (universeHead : P.rules.isUniverse u) :
    (∃ children, JudgmentCalls.returns (layout P) (root P i Γ σ)
      (.node (root P i Γ σ)
        ⟨requirements P i Γ σ u,.apply i Γ σ u universeHead⟩ children)) ↔
      FormationSensitive.Typing P.rules .nil (P.profile i).type (.head u) ∧
        FormationSensitive.CtxMor P.rules (P.profile i).arguments Γ σ := by
  rw [at_instruction,requirements,List.forall_mem_cons,fields_iff]
  rfl

end Mettapedia.GSLT.Compilation.Correctness.DependentFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.formation
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.application
