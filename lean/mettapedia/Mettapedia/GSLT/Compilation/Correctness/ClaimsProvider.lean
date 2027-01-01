import Mettapedia.GSLT.Compilation.Correctness.FlatProviderExecution

/-!
# The derived judgment over one actual step

A finite list of offered witnesses gives an executable relation provider.
Every returned answer has a derivation. Every derivation in the model
with closed binder scope has some singleton offer yielding its answer.
The caller need not decide whether every failed search is exhaustive.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ClaimsProvider

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open FormationLaws.Patterns (Guards use)
open FlatRuleImage (M T)
open FlatRuleImage.Provider (Holds)
open CertifiedStages CertifiedStages.Partitions ModuleGrammar

def headers : List Declaration := [⟨"derived",[T,T],[],.ordinary⟩]
def rule : Inference :=
  ⟨"Proof",[("p",T),("q",T)],[.proving (.holds .step) T T (.fvar "p") (.fvar "q")],
    ⟨"derived",[.fvar "p",.fvar "q"]⟩⟩

set_option maxHeartbeats 1500000 in
theorem selected (a : ModuleAt files (request "Claims")) (hit : first "Claims" = some a) :
    FormationLaws.declarations a.family = headers ∧ a.family.inferences = [rule] := by
  have found := verified hit parsed
  rw [at_name] at found
  have sel : Proofs.select (chosen "Claims") = some a.family :=
    (Option.filter_eq_some_iff.mp found).1
  have expected : ((before inferInstance (chosen "Claims")).map fun t =>
      (t.2.flatMap Blocks.declarations,t.2.flatMap Blocks.inferences)) = some (headers,[rule]) := by
    unfold before Owned.instActionBlocks Lexical.statements Lexical.inference Lexical.occurrences
    rw [resolve_eq,uses_eq]
    kernel_reflexivity
  rw [input_of_selection sel,Option.map_some,Option.some.injEq,Prod.mk.injEq] at expected
  exact expected

variable (g : Guards)

def target (x y : Pattern) : Judgment (M g) headers := (⟨0,by decide⟩,[x,y])

def bind (x y : Pattern) : Assign Pattern := fun s =>
  if s = "p" then some (0,x) else if s = "q" then some (0,y) else none

theorem conclusion (a : Assign Pattern) :
    readCall (M g) headers [] a rule.conclusion =
      ((use 0 a "p").bind fun u => (use 0 a "q").map fun v => target g u v) := by
  simp [readCall,rule,headers,declIndex,places,readArgs,FlatRuleImage.M,FormationLaws.Patterns.model,
    FormationLaws.Patterns.read,target]
  change ((use 0 a "p").bind fun u => (use 0 a "q").bind fun v => some (0,[u,v])) = _
  cases use 0 a "p" <;> cases use 0 a "q" <;> rfl

theorem derived (x y : Pattern) :
    Holds g headers [rule] "derived" [x,y] ↔ g.holds .step T T x y := by
  constructor
  · rintro ⟨index,h,⟨d⟩⟩
    change some ⟨0,by decide⟩ = some index at h
    obtain rfl := Option.some.inj h
    match d with
    | .node r kids =>
      rcases r with hyp | ⟨⟨o, ho⟩,i⟩
      · nomatch hyp
      · match o,ho,i with
        | 0,_,i =>
          have found := (conclusion g i.assign).symm.trans i.concl
          obtain ⟨u,hp,rest⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨v,hq,eq⟩ := Option.map_eq_some_iff.mp rest
          have uv : [u,v] = [x,y] := congrArg Prod.snd eq
          obtain ⟨rfl,tail⟩ := List.cons.inj uv
          obtain ⟨rfl,_⟩ := List.cons.inj tail
          let c : Condition := ⟨[],.holds .step,T,T,.fvar "p",.fvar "q"⟩
          obtain ⟨m,n,hm,hn,holds⟩ := i.conditions c (by exact List.mem_cons_self)
          change use 0 i.assign "p" = some m at hm
          change use 0 i.assign "q" = some n at hn
          obtain rfl := Option.some.inj (hp.symm.trans hm)
          obtain rfl := Option.some.inj (hq.symm.trans hn)
          exact holds
        | o+1,h,_ => exact absurd h (by simp)
  · intro step
    have left : use 0 (bind x y) "p" = some x := congrArg some (FormationLaws.Patterns.ren_id x)
    have right : use 0 (bind x y) "q" = some y := congrArg some (FormationLaws.Patterns.ren_id y)
    let i : Instance (M g) headers rule (target g x y) := {
      assign := bind x y
      concl := by rw [conclusion,left,right]; rfl
      premises := fun _ h => (List.not_mem_nil h).elim
      facts := fun _ h => (List.not_mem_nil h).elim
      conditions := by
        intro c h
        change c ∈ [Condition.mk [] (.holds .step) T T (.fvar "p") (.fvar "q")] at h
        obtain rfl := List.mem_singleton.mp h
        exact ⟨x,y,left,right,step⟩ }
    exact ⟨⟨0,by decide⟩,rfl,⟨.node (.inr ⟨⟨0,by decide⟩,i⟩) (fun s => Fin.elim0 s)⟩⟩

/-- Claims uses an external step guard. Use presentation steps in the
installed language, on inputs with no dangling de Bruijn indices. -/
def guards (l : LanguageDef.Source) : Guards where
  holds r A B x y := A = T ∧ B = T ∧ x.isWellScopedAt 0 ∧ y.isWellScopedAt 0 ∧
    match r with
    | .step => Step .empty l x y
    | .equation => Equivalent .empty l x y
  stable := by
    intro r A B x y f h
    rw [FormationLaws.Patterns.closed h.2.2.1,FormationLaws.Patterns.closed h.2.2.2.1]
    exact h

def env (l : LanguageDef.Source) (offers : List Witness) : Engine.RelationEnv where
  tuples
    | "derived", [x,y] =>
      if x.isWellScopedAt 0 && y.isWellScopedAt 0 &&
          offers.any (fun w => checkStep .empty l x w == some y) then [[x,y]] else []
    | _,_ => []

theorem listed (l : LanguageDef.Source) (ws : List Witness) (x y : Pattern) :
    [x,y] ∈ (env l ws).tuples "derived" [x,y] ↔
      x.isWellScopedAt 0 ∧ y.isWellScopedAt 0 ∧ ∃ w ∈ ws, StepValid .empty l x w y := by
  change [x,y] ∈ (if _ then [[x,y]] else []) ↔ _
  split <;> simp_all [List.any_eq_true,checkStep_eq_some_iff,and_assoc]

theorem lookup (a : ModuleAt files (request "Claims")) (hit : first "Claims" = some a)
    (x y : Pattern) :
    (∃ w, [x,y] ∈ (env a.definition [w]).tuples "derived" [x,y]) ↔
      Holds (guards a.definition) (FormationLaws.declarations a.family)
        a.family.inferences "derived" [x,y] := by
  obtain ⟨h,r⟩ := selected a hit
  rw [h,r,derived]
  simp [listed,guards,Step,exists_and_left]


def citation (l : LanguageDef.Source) (i : Nat) :=
  (env l [proof i]).tuples "derived" [sourceTerm,original]

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem checks :
    ((statement "Claims").map fun d => (citation d.language 3,citation d.language 2)) =
      some ([[sourceTerm,original]],[]) := by
  rw [statement_eq claims_ready]
  kernel_reflexivity

end

theorem observed (a : ModuleAt files (request "Claims")) (hit : first "Claims" = some a)
    (order : Nat → Bool) :
    Holds (guards a.definition) (FormationLaws.declarations a.family) a.family.inferences
      "derived" [sourceTerm,original] ∧
    ScopedContexts.fires .presentation order (a.result .empty).program
      sourceTerm (proof 3) original ∧
    ¬ ScopedContexts.fires .presentation order (a.result .empty).program
      sourceTerm (proof 2) original := by
  have checked := checks
  rw [← first_entry,hit,Option.map_some,Option.map_some,Option.some.injEq] at checked
  obtain ⟨yes,no⟩ := Prod.mk.inj checked
  have member : [sourceTerm,original] ∈ citation a.definition 3 :=
    yes.symm ▸ List.mem_singleton_self _
  obtain ⟨sx,sy,w,here,step⟩ := (listed _ _ _ _).mp member
  obtain rfl := List.mem_singleton.mp here
  refine ⟨(lookup a hit _ _).mp ⟨proof 3,member⟩,
    (a.firings .empty .presentation order _ _ _).mpr step,?_⟩
  intro wrong
  have impossible : [sourceTerm,original] ∈ citation a.definition 2 :=
    (listed ..).mpr ⟨sx,sy,proof 2,List.mem_singleton_self _,(a.firings _ _ _ _ _ _).mp wrong⟩
  rw [show citation a.definition 2 = [] from no] at impossible
  exact List.not_mem_nil impossible

theorem derived_give :
    Holds (guards conditional.definition) (FormationLaws.declarations conditional.family)
      conditional.family.inferences "derived" [sourceTerm,original] :=
  (observed conditional (issued_eq "Claims" claims_installed) (fun _ => true)).1

end Mettapedia.GSLT.Compilation.Correctness.ClaimsProvider
