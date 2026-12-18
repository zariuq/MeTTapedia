module

public import Mettapedia.Languages.Lean.KernelModule.DerivationControls
public import Mettapedia.Languages.Lean.Spec.AdmissionControls
meta import Mettapedia.Languages.Lean.KernelModule.Source

/-!
# Comparing literal values in the written kernel

The result of a derived comparison of two literals is fixed by their
values and the typing check for the matching case. The controls derive
the disagreement of zero with every positive binary numeral from the
source rules, with no facts about the host.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Returns

variable {h : Host} {facts : Facts} {k f c g a b w : KVal} {K : Setting}
  {fuel chain : ℕ} {Γ : List LocalDecl} {l r : Lean.Literal}
  (answer : Returns facts "chk.synthStep" [k,f,c,g,a,b] w)
  (host : HostOK (hostRelations h) facts)
  (setting : Read.kx h k = some K) (depth : Read.num f = some fuel)
  (bound : Read.num c = some chain) (context : Read.ctx h g = some Γ)
include answer host setting depth bound context

theorem synth_result {A B : Expr} (left : Read.expr h a = some A) (right : Read.expr h b = some B) :
    Read.res (Read.expr h) w = some
      (synthStep K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K fuel)
        (Step.tailAtK K fuel chain) Γ A B) := by
  have observed := answer.sound host
  rw [Step.Heads.chkSynthStep (S := specs h) (h := h) (F := formers h)] at observed
  exact observed K fuel chain Γ A B setting depth bound context left right

variable (left : Read.expr h a = some (.lit l)) (right : Read.expr h b = some (.lit r))
include left right

/-- Agreement still requests the specification's congruence judgment. -/
theorem synth_literals :
    Read.res (Read.expr h) w = some
      (if Expr.lit l = Expr.lit r then
        cong K.ext K.pg K.E K.U K.safety (Conv.runK K fuel) Γ (.lit l) (.lit l)
       else .no) := by
  rw [answer.synth_result host setting depth bound context left right,synthStep_literals]

/-- An unequal pair returns a refusal even with no chain steps left. -/
theorem literal_clash (distinct : l ≠ r) : w = .atom "res.no" := by
  apply (Read.res_eq_some_no (rd := Read.expr h)).mp
  rw [answer.synth_result host setting depth bound context left right,
    synthStep_literal_clash (ne := distinct)]

end Returns

namespace Controls

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem tag_numeral (n : T) : Der (mkApp "e.tag" [mkApp "e.nat" [n]]) (unary 7) := by
  use_kernel_row "E-TAG-NAT" [n] ⟨mkApp "e.tag" [mkApp "e.nat" [.var 0]],[],unary 7⟩

private theorem positive_ne_zero (p : T) :
    Der (mkApp "num.eq" [atom "num.zero",mkApp "num.pos" [p]]) (atom "bool.f") := by
  use_kernel_row "NUM-EQ" [atom "num.zero",mkApp "num.pos" [p],atom "cmp.lt",atom "bool.f"]
    ⟨mkApp "num.eq" [.var 0,.var 1],
      [.call (mkApp "num.cmp" [.var 0,.var 1]) (.var 2),
       .call (mkApp "cmp.isEq" [.var 2]) (.var 3)],.var 3⟩
  constructor
  · use_kernel_row "NUM-CMP-ZP" [p]
      ⟨mkApp "num.cmp" [atom "num.zero",mkApp "num.pos" [.var 0]],[],atom "cmp.lt"⟩
  · use_kernel_row "CMP-ISEQ-LT" []
      ⟨mkApp "cmp.isEq" [atom "cmp.lt"],[],atom "bool.f"⟩

private theorem unequal_numerals (p : T) :
    Der (mkApp "e.eqB" [mkApp "e.nat" [atom "num.zero"],mkApp "e.nat" [mkApp "num.pos" [p]]])
      (atom "bool.f") := by
  use_kernel_row "E-EQB" [mkApp "e.nat" [atom "num.zero"],mkApp "e.nat" [mkApp "num.pos" [p]],
      unary 7,unary 7,atom "bool.t",atom "bool.f"]
    ⟨mkApp "e.eqB" [.var 0,.var 1],
      [.call (mkApp "e.tag" [.var 0]) (.var 2),.call (mkApp "e.tag" [.var 1]) (.var 3),
       .call (mkApp "nat.eq" [.var 2,.var 3]) (.var 4),
       .call (mkApp "e.eqB.k" [.var 4,.var 0,.var 1]) (.var 5)],.var 5⟩
  refine ⟨tag_numeral _,tag_numeral _,nat_eq_same 7,?_⟩
  use_kernel_row "E-EQB-K-NAT" [atom "num.zero",mkApp "num.pos" [p],atom "bool.f"]
    ⟨mkApp "e.eqB.k" [atom "bool.t",mkApp "e.nat" [.var 0],mkApp "e.nat" [.var 1]],
      [.call (mkApp "num.eq" [.var 0,.var 1]) (.var 2)],.var 2⟩
  exact positive_ne_zero p

theorem numeral_literal (x : T) :
    Der (mkApp "e.literal" [mkApp "e.nat" [x]]) (atom "bool.t") := by
  use_kernel_row "E-LITERAL-NAT" [x] ⟨mkApp "e.literal" [mkApp "e.nat" [.var 0]],[],atom "bool.t"⟩

theorem string_literal (x : T) :
    Der (mkApp "e.literal" [mkApp "e.str" [x]]) (atom "bool.t") := by
  use_kernel_row "E-LITERAL-STR" [x] ⟨mkApp "e.literal" [mkApp "e.str" [.var 0]],[],atom "bool.t"⟩

theorem application_not_literal (f x : T) :
    Der (mkApp "e.literal" [mkApp "e.app" [f,x]]) (atom "bool.f") := by
  use_kernel_row "E-LITERAL-APP" [f,x]
    ⟨mkApp "e.literal" [mkApp "e.app" [.var 0,.var 1]],[],atom "bool.f"⟩

/-- Once structural equality fails, the two positive literal tests
suffice. There is no premise invoking reduction or further search. -/
theorem differing_literals (k f c g a b : T)
    (left : Der (mkApp "e.literal" [a]) (atom "bool.t"))
    (right : Der (mkApp "e.literal" [b]) (atom "bool.t")) :
    Der (mkApp "chk.synthStep.1" [atom "bool.f",k,f,c,g,a,b]) (atom "res.no") := by
  use_kernel_row "SYNTHSTEP-1-DIFF" [k,f,c,g,a,b,atom "bool.t",atom "bool.t",atom "bool.t",atom "res.no"]
    ⟨mkApp "chk.synthStep.1" [atom "bool.f",.var 0,.var 1,.var 2,.var 3,.var 4,.var 5],
      [.call (mkApp "e.literal" [.var 4]) (.var 6),
       .call (mkApp "e.literal" [.var 5]) (.var 7),
       .call (mkApp "bool.and" [.var 6,.var 7]) (.var 8),
       .call (mkApp "chk.synthStep.literals" [.var 8,.var 0,.var 1,.var 2,.var 3,.var 4,.var 5])
         (.var 9)],.var 9⟩
  refine ⟨left,right,?_,?_⟩
  · use_kernel_row "AND-T" [atom "bool.t"] ⟨mkApp "bool.and" [atom "bool.t",.var 0],[],.var 0⟩
  · use_kernel_row "SYNTHSTEP-LITERALS" [k,f,c,g,a,b]
      ⟨mkApp "chk.synthStep.literals" [atom "bool.t",.var 0,.var 1,.var 2,.var 3,.var 4,.var 5],
        [],atom "res.no"⟩

/-- The complete source call, including the comparison of the two values. -/
theorem zero_vs_positive (k f c g p : T) :
    Der (mkApp "chk.synthStep" [k,f,c,g,mkApp "e.nat" [atom "num.zero"],
      mkApp "e.nat" [mkApp "num.pos" [p]]]) (atom "res.no") := by
  use_kernel_row "SYNTHSTEP" [k,f,c,g,mkApp "e.nat" [atom "num.zero"],mkApp "e.nat" [mkApp "num.pos" [p]],
      atom "bool.f",atom "res.no"]
    ⟨mkApp "chk.synthStep" [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5],
      [.call (mkApp "e.eqB" [.var 4,.var 5]) (.var 6),
       .call (mkApp "chk.synthStep.1" [.var 6,.var 0,.var 1,.var 2,.var 3,.var 4,.var 5])
         (.var 7)],.var 7⟩
  exact ⟨unequal_numerals p,differing_literals k f c g _ _ (numeral_literal _) (numeral_literal _)⟩

def zeroOneInput : List KVal :=
  [KVal.spine "kx" [.atom "bool.t",.atom "pg.strictNeverZero",.atom "env.host",
      .atom "eqns.nil",.atom "ops.nil",.atom "nat.z",.atom "safety.safe"],
    .atom "num.zero",.atom "num.zero",.atom "lds.nil",
    KVal.spine "e.nat" [.atom "num.zero"],
    KVal.spine "e.nat" [KVal.spine "num.pos" [.atom "pos.one"]]]

/-- At zero premise fuel and chain budget the whole source call still
has a unique result. Existence uses the actual source derivation above. -/
theorem zero_one_iff (h : Host) (w : KVal) :
    Returns ∅ "chk.synthStep" zeroOneInput w ↔ w = .atom "res.no" := by
  constructor
  · intro result
    exact Returns.literal_clash (h := h)
      (K := ⟨true,.strictNeverZero,h.env,[],[],0,.safe⟩) (fuel := 0) (chain := 0) (Γ := [])
      (l := .natVal 0) (r := .natVal 1) result (fun _ m => by cases m)
      rfl rfl rfl rfl rfl rfl (by intro eq; cases eq)
  · rintro rfl
    let k := mkApp (L := Fin rows.length) "kx" [atom "bool.t",atom "pg.strictNeverZero",
      atom "env.host",atom "eqns.nil",atom "ops.nil",atom "nat.z",atom "safety.safe"]
    exact ⟨_,_,zero_vs_positive k (atom "num.zero") (atom "num.zero") (atom "lds.nil")
      (atom "pos.one"),rfl,rfl⟩

/-- Equal literals still require the declarations that give them a type. -/
theorem equal_zero :
    let compareAt := fun E => synthStep true .strictNeverZero E [] [] 0 .safe
      (run true .strictNeverZero E [] [] 0 .safe 3) (fun _ _ => .out) []
      (.lit (.natVal 0)) (.lit (.natVal 0))
    compareAt natEnvI = .ok (.const natName []) ∧ compareAt Env.empty = .no := by
  rw [natEnvI,Env.foldl_extend_empty]
  exact ⟨rfl,rfl⟩

end Controls

#print axioms Returns.synth_literals
#print axioms Returns.literal_clash
#print axioms Controls.zero_vs_positive
#print axioms Controls.zero_one_iff
#print axioms Controls.equal_zero

end Mettapedia.Languages.Lean.KernelModule
