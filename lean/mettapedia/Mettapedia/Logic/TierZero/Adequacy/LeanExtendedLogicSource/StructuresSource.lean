module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Examples

/-!
# The page on structures holds where they are declared

`LeanStructures.module` writes out what `And` and `Sigma` add to the extended page, in four inferences: equal elements
have equal fields (`AndLeft`, `SigmaSnd`), a field of a constructor application is its argument (`AndLeftIntro`), and
an element is the constructor applied to its fields (`AndEta`).

* `statements` says what the four state about the terms of the specification, whatever terms and levels their formals
  stand for. It is computed from the file.
* `left_holds`, `left_intro_holds`, `eta_holds` and `snd_holds` derive each of them from the inferences that an
  environment adds when it declares the structure (`Added`). `page_holds` says this of the file: in such an environment
  every inference of the page leads from derivable premises to a derivable conclusion.
* `pairsEnv` is such an environment. Lean admits the declarations of `And` and of `Sigma`, and it declares both.

On the page `P` is a type equal to `And a b` or `Sigma A B`, and `m` a term equal to the constructor application. The
inferences of `Added` name the type and the application themselves. Conversion leads from one to the other.

The page shows one inference of each kind. The others that an environment adds for the two structures, such as the one
for the second field of `And`, are not on it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.StructuresSource

section File

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

#judgment_module_file "../../../../../../../metta/gslt/module/LeanStructures.module"

end File

open Lean (DefinitionSafety Name)
open Lean4Lean (VLevel)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Call Inference)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Examples

/-- The page extends the one that `source` reads. -/
theorem imported_page :
    LeanStructures.library.lookup "LeanLogic.module" = some LeanLogicSource.LeanLogic.module := rfl

/-- The inferences of the page. -/
def inferences : List Inference := ((LeanStructures.judgments.lookup "Structures").map (·.inferences)).getD []

theorem inference_names : inferences.map (·.name) = ["AndLeft", "AndLeftIntro", "AndEta", "SigmaSnd"] := by
  decide +kernel

/-! ## What they state -/

section Reading

variable (t : String → Expr) (l : String → VLevel)

/-- The level that a pattern writes, when a formal `x` stands for `l x`. -/
def readLevel : Pattern → Option VLevel
  | .fvar x => some (l x)
  | .apply "lean:zero" [] => some .zero
  | .apply "lean:succ" [u] => return .succ (← readLevel u)
  | .apply "lean:max" [u, v] => return .max (← readLevel u) (← readLevel v)
  | _ => none

/-- The names that the page declares. -/
def readName : Pattern → Option Name
  | .apply "And" [] => some `And
  | .apply "And.intro" [] => some `And.intro
  | .apply "Sigma" [] => some `Sigma
  | _ => none

/-- The positions that the page declares. -/
def readPosition : Pattern → Option ℕ
  | .apply "0" [] => some 0
  | .apply "1" [] => some 1
  | _ => none

/-- The term that a pattern writes, when a formal `x` stands for `t x`. -/
def readTerm : Pattern → Option Expr
  | .fvar x => some (t x)
  | .apply "lean:sort" [u] => return .sort (← readLevel l u)
  | .apply "lean:const" [c, .collection .vec us none] => return .const (← readName c) (← us.mapM (readLevel l))
  | .apply "lean:app" [f, x] => return .app (← readTerm f) (← readTerm x)
  | .apply "lean:proj" [S, i, e] => return .proj (← readName S) (← readPosition i) (← readTerm e)
  | _ => none

/-- The judgment that a premise or a conclusion writes. -/
def readCall : Call → Option J
  | ⟨"eq", [e, e', A]⟩ => return eqJ (← readTerm t l e) (← readTerm t l e') (← readTerm t l A)
  | ⟨"level", [u, v]⟩ => return levelJ (← readLevel l u) (← readLevel l v)
  | _ => none

/-- The premises and the conclusion of an inference. -/
def readInference (r : Inference) : Option (List J × J) := do
  let premises ← r.premises.mapM fun
    | .call c => readCall t l c
    | _ => none
  return (premises, ← readCall t l r.conclusion)

/-- **The four inferences of the page**, whatever terms and levels their formals stand for. -/
theorem statements : inferences.map (readInference t l) =
    [some ([t "h" ≡ t "k" : t "P", typed (t "a") prop, and (t "a") (t "b") ≡ t "P" : prop],
        .proj `And 0 (t "h") ≡ .proj `And 0 (t "k") : t "a"),
      some ([typed (t "h") (t "a"), typed (t "k") (t "b"), typed (t "a") prop, typed (t "b") prop,
          and (t "a") (t "b") ≡ t "P" : prop, intro (t "a") (t "b") (t "h") (t "k") ≡ t "m" : t "P"],
        .proj `And 0 (t "m") ≡ t "h" : t "a"),
      some ([typed (t "h") (t "P"), and (t "a") (t "b") ≡ t "P" : prop,
          intro (t "a") (t "b") (.proj `And 0 (t "h")) (.proj `And 1 (t "h")) ≡ t "m" : t "P"],
        t "h" ≡ t "m" : t "P"),
      some ([levelJ (l "u") (l "u"), levelJ (l "v") (l "v"), t "p" ≡ t "q" : t "P",
          sigma (l "u") (l "v") (t "A") (t "B") ≡ t "P" : .sort (.succ (.max (l "u") (l "v"))),
          typed (.app (t "B") (.proj `Sigma 0 (t "p"))) (.sort (l "w"))],
        .proj `Sigma 1 (t "p") ≡ .proj `Sigma 1 (t "q") : .app (t "B") (.proj `Sigma 0 (t "p")))] := rfl

end Reading

/-! ## They hold where the structures are declared -/

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : ℕ} {safety : DefinitionSafety}

section Conjunction

variable {n : ℕ} {H : List J} {a b P h k m : Expr}

/-- Elements of a type that is equal to `And a b` are elements of `And a b`. -/
theorem at_and (same : Derives pg E eqs U safety n H (and a b ≡ P : prop))
    (equal : Derives pg E eqs U safety n H (h ≡ k : P)) : Derives pg E eqs U safety n H (h ≡ k : and a b) :=
  derives_core.conv (derives_core.symm same) equal

/-- `AndLeft`: equal proofs of `And a b` have equal first fields. -/
theorem left_holds (declared : And.DeclaredIn E) (equal : Derives pg E eqs U safety n H (h ≡ k : P))
    (ha : Derives pg E eqs U safety n H (typed a prop))
    (same : Derives pg E eqs U safety n H (and a b ≡ P : prop)) :
    Derives pg E eqs U safety n H (.proj `And 0 h ≡ .proj `And 0 k : a) :=
  derives_added (and_left declared a b h k) (List.forall_mem_cons.mpr
    ⟨derives_core.trans same (derives_core.symm same), List.forall_mem_cons.mpr
      ⟨at_and same equal, List.forall_mem_singleton.mpr ha⟩⟩)

/-- `AndLeftIntro`: the first field of `And.intro a b h k` is `h`. -/
theorem left_intro_holds (declared : And.DeclaredIn E) (hh : Derives pg E eqs U safety n H (typed h a))
    (hk : Derives pg E eqs U safety n H (typed k b)) (ha : Derives pg E eqs U safety n H (typed a prop))
    (hb : Derives pg E eqs U safety n H (typed b prop))
    (same : Derives pg E eqs U safety n H (and a b ≡ P : prop))
    (pair : Derives pg E eqs U safety n H (intro a b h k ≡ m : P)) :
    Derives pg E eqs U safety n H (.proj `And 0 m ≡ h : a) := by
  have first := left_holds declared pair ha same
  refine derives_core.trans (derives_core.symm first) (derives_added (and_left_intro declared a b h k) ?_)
  exact List.forall_mem_cons.mpr ⟨derives_core.trans first (derives_core.symm first), List.forall_mem_cons.mpr
    ⟨hh, List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr ⟨hb, List.forall_mem_cons.mpr
      ⟨hh, List.forall_mem_singleton.mpr hk⟩⟩⟩⟩⟩

/-- `AndEta`: a proof of `And a b` is `And.intro a b` applied to its two fields. -/
theorem eta_holds (declared : And.DeclaredIn E) (hh : Derives pg E eqs U safety n H (typed h P))
    (same : Derives pg E eqs U safety n H (and a b ≡ P : prop))
    (pair : Derives pg E eqs U safety n H (intro a b (.proj `And 0 h) (.proj `And 1 h) ≡ m : P)) :
    Derives pg E eqs U safety n H (h ≡ m : P) :=
  derives_core.trans (derives_core.conv same (derives_added (and_eta declared a b h) (List.forall_mem_cons.mpr
    ⟨at_and same hh, List.forall_mem_singleton.mpr
      (at_and same (derives_core.trans pair (derives_core.symm pair)))⟩))) pair

end Conjunction

/-- `SigmaSnd`: equal pairs have equal second fields, at the type `B` of the first field. -/
theorem snd_holds (declared : Sigma.DeclaredIn E) {Γ : List LocalDecl} {u v w : VLevel} {A B P p q : Expr}
    (hu : Derives pg E eqs U safety Γ.length (hyps Γ) (levelJ u u))
    (hv : Derives pg E eqs U safety Γ.length (hyps Γ) (levelJ v v))
    (equal : Derives pg E eqs U safety Γ.length (hyps Γ) (p ≡ q : P))
    (same : Derives pg E eqs U safety Γ.length (hyps Γ) (sigma u v A B ≡ P : .sort (.succ (.max u v))))
    (type : Derives pg E eqs U safety Γ.length (hyps Γ) (typed (.app B (.proj `Sigma 0 p)) (.sort w))) :
    Derives pg E eqs U safety Γ.length (hyps Γ)
      (.proj `Sigma 1 p ≡ .proj `Sigma 1 q : .app B (.proj `Sigma 0 p)) :=
  derives_added (sigma_snd A B (means_of_derivable hu : u.WF U ∧ u.WF U ∧ u ≈ u).1
    (means_of_derivable hv : v.WF U ∧ v.WF U ∧ v ≈ v).1 declared p q w) (List.forall_mem_cons.mpr
      ⟨derives_core.trans same (derives_core.symm same), List.forall_mem_cons.mpr
        ⟨derives_core.conv (derives_core.symm same) equal, List.forall_mem_singleton.mpr type⟩⟩)

/-- **The page holds where its structures are declared**: in every context, each of its inferences leads from derivable
premises to a derivable conclusion. -/
theorem page_holds (conjunction : And.DeclaredIn E) (pair : Sigma.DeclaredIn E) {r : Inference} (here : r ∈ inferences)
    {t : String → Expr} {l : String → VLevel} {ps : List J} {j : J} (read : readInference t l r = some (ps, j))
    {Γ : List LocalDecl} (premises : ∀ p ∈ ps, derives pg E eqs U safety source ⟨Γ.length, hyps Γ, p⟩) :
    derives pg E eqs U safety source ⟨Γ.length, hyps Γ, j⟩ := by
  have stated := List.mem_map_of_mem (f := readInference t l) here
  rw [statements, read] at stated
  simp only [List.mem_cons, Option.some.injEq, Prod.mk.injEq, List.not_mem_nil, or_false] at stated
  simp only [derives_source] at premises ⊢
  rcases stated with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at premises
  · exact left_holds conjunction premises.1 premises.2.1 premises.2.2
  · obtain ⟨hh, hk, ha, hb, same, pair⟩ := premises
    exact left_intro_holds conjunction hh hk ha hb same pair
  · exact eta_holds conjunction premises.1 premises.2.1 premises.2.2
  · obtain ⟨hu, hv, equal, same, type⟩ := premises
    exact snd_holds pair hu hv equal same type

/-! ## An environment that declares both -/

/-- The environment that the declarations of `And` and of `Sigma` build. -/
def pairsEnv : Env := (Block.blockInfos sigmaDecl false).foldl Env.extend andEnv

/-- Its equations. -/
def pairsEqs : Equation → Prop := fun q => andEqs q ∨ q ∈ Block.blockEqns sigmaDecl false

/-- With `And` declared, the declaration of `Sigma` passes the check of Lean's admission. -/
theorem pairs_checked : Block.checkB true andEnv ((Block.typeInfos sigmaDecl false).foldl Env.extend andEnv)
    .safe 8 sigmaDecl = true := by
  rw [andEnv, ← List.foldl_append, Env.foldl_extend_empty, Env.foldl_extend_empty]
  decide +kernel

theorem pairs_fresh : ∀ ci ∈ Block.blockInfos sigmaDecl false, andEnv.lookup ci.name = none := by
  rw [andEnv, Env.foldl_extend_empty]
  decide +kernel

/-- **The two declarations are admitted** from the empty environment, one after the other. -/
theorem pairs_admitted (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedEnvExt true pg policy (Env.empty, fun _ => False) (pairsEnv, pairsEqs) :=
  .step (.step (.refl _) (admit_and true pg policy))
    (.ofCheckB pairs_checked (by decide +kernel) nofun sigma_not_quotient pairs_fresh sigma_distinct)

/-- **Their environment declares both structures.** -/
theorem both_declared : And.DeclaredIn pairsEnv ∧ Sigma.DeclaredIn pairsEnv :=
  ⟨and_declared.mono (.foldl_extend pairs_fresh sigma_distinct), StructureDecl.declaredIn_block (d := 0)
    (Block.checkB_wf (pg := .strictNeverZero) (eqs := andEqs) pairs_checked fun _ => True) sigma_distinct
    (pairs_admitted .strictNeverZero {}).envClosed_of_empty rfl (by decide) rfl⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.StructuresSource
