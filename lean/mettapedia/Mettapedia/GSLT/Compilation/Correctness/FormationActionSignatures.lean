module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionSites
public import Mettapedia.TypeTheory.JudgmentPresentationTransport

/-!
# Translation of supplied scoped derivations with ordered positions
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Mettapedia.TypeTheory.JudgmentDerivation (Signature SignatureMap Derivation)
open Mettapedia.TypeTheory.TelescopeJudgment (Var)
open Judgments.Meaning (Instance slots)

namespace Arrow

variable {P Q R : Stage} (f : Arrow P Q) (g : Arrow Q R)

def keeps {q : P.goal} : P.source.Rule q → Bool
  | .inl _ => true
  | .inr ⟨i,u⟩ => allowed f.symbols u.assign (P.rules.get i)

/-- Restrict only the actual instances whose apartness tests survive.
Every premise of such an instance is retained. -/
def domain : Signature where
  Judgment := P.goal
  Rule q := { r : P.source.Rule q // f.keeps r }
  Premise r := P.source.Premise r.val
  hypothesis r := P.source.hypothesis r.val

def originalMap : SignatureMap f.domain P.source where
  judgment := id
  rule r := r.val
  position _ := id
  hypothesis _ _ := rfl

def push : SignatureMap f.domain Q.source where
  judgment := f.goal
  rule {q} r :=
    match r with
    | ⟨.inl pos,_⟩ => .inl (pos.map f.value)
    | ⟨.inr ⟨i,u⟩,ok⟩ => .inr ⟨f.site i,f.send u ok⟩
  position {_} r t :=
    match r,t with
    | ⟨.inl _,_⟩,e => nomatch e
    | ⟨.inr ⟨i,_⟩,_⟩,k => f.port i k
  hypothesis {q} r k := by
    rcases r with ⟨pos | ⟨i,u⟩,ok⟩
    · exact nomatch k
    · exact f.child_goal q i u ok k

theorem keeps_comp {q : P.goal} (r : P.source.Rule q) :
    (f.comp g).keeps r ↔ ∃ h : f.keeps r,
      g.keeps (f.push.rule (j := q) ⟨r,h⟩) := by
  rcases r with pos | ⟨i,u⟩
  · exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  · change allowed (f.symbols.comp g.symbols) u.assign (P.rules.get i) ↔
      ∃ _ : allowed f.symbols u.assign (P.rules.get i),
        allowed g.symbols (assignment f.symbols u.assign) (Q.rules.get (f.site i))
    erw [allowed_comp f.symbols g.symbols f.operations,f.at_site]
    exact ⟨fun h => ⟨h.1,h.2⟩,fun ⟨a,b⟩ => ⟨a,b⟩⟩

def first : SignatureMap (f.comp g).domain f.domain where
  judgment := id
  rule r := ⟨r.val,((f.keeps_comp g _).mp r.property).choose⟩
  position _ := id
  hypothesis _ _ := rfl

def next : SignatureMap (f.comp g).domain g.domain where
  judgment := f.goal
  rule {j} r := ⟨f.push.rule (j := j) ((f.first g).rule r),
    ((f.keeps_comp g _).mp r.property).choose_spec⟩
  position r := f.push.position ((f.first g).rule r)
  hypothesis r := f.push.hypothesis ((f.first g).rule r)

abbrev code (P : Stage) := TelescopeCalls.Authored.compiled P.model P.heads P.rules

/-- Both returned trees are the emissions of the supplied derivation,
with its precise instances, hypothesis citations and ordered ports. -/
theorem executes {q : P.goal} (d : Derivation f.domain q) :
    JudgmentCalls.returns (code P) q
      (JudgmentCalls.emit (code P) (f.originalMap.translate d)) ∧
    JudgmentCalls.returns (code Q) (f.goal q)
      (JudgmentCalls.emit (code Q) (f.push.translate d)) := by
  constructor
  · exact (JudgmentCalls.returns_iff ..).mpr ⟨_,rfl,fun _ h =>
      JudgmentCalls.emit_injective _ h⟩
  · exact (JudgmentCalls.returns_iff ..).mpr ⟨_,rfl,fun _ h =>
      JudgmentCalls.emit_injective _ h⟩

#print axioms push
#print axioms keeps_comp
#print axioms executes

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
