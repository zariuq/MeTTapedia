module

public import Mettapedia.Languages.Lean.KernelModule.CheckedCallRules

/-!
# Reusing a settled call in a premise

A successful call at smaller fuel supplies its answer at every larger fuel.
The whole task, including its local context, and the whole checker setting
stay fixed. This is a law about answers. The proof can cite the earlier run.

The optional rule below applies this law inside a derivation. Its first
premise computes the predecessor from the requested fuel. Its second
premise uses the existing settlement judgment. The rule has no independent
authority to declare an answer or turn exhaustion into a result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule.SettledPremises

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule)

/-- An observed settlement at one target can serve another target, even
one below the first target, provided it covers the actual call. -/
theorem later {h : Host} {facts : CheckedCalls.SourceFacts} {k f g t w : KVal}
    {K : Setting} {F G N : ℕ} {T : Task}
    (host : HostOK (hostRelations h) facts)
    (answer : CheckedCalls.Observed facts "settled" [k,f,g,t] w)
    (hk : Read.kx h k = some K) (hf : Read.num f = some F)
    (hg : Read.num g = some G) (ht : Read.task h t = some T)
    (enough : F ≤ N) :
    Read.res (Read.expr h) w = some (Conv.runK K N T) ∧ Conv.runK K N T ≠ .out := by
  obtain ⟨le, final, result⟩ := CheckedCalls.settled_answer host answer hk hf hg ht
  have prior : Conv.runK K G T = Conv.runK K F T := run_mono le final
  have next : Conv.runK K N T = Conv.runK K F T := run_mono enough final
  rw [next]
  exact ⟨result.trans (congrArg some prior), final⟩

/-- A success may be cited one level above the computation that established it. -/
def fromPredecessor : RewriteRule where
  name := "RunFromPredecessor"
  typeContext := [("k", .base "Kx"), ("g", .base "Num"), ("t", .base "Task"),
    ("f", .base "Num"), ("a", .base "Expr")]
  premises := [
    .congruence (.apply "num.pred" [.fvar "g"]) (.fvar "f"),
    .congruence (.apply "settled" [.fvar "k", .fvar "f", .fvar "g", .fvar "t"])
      (.apply "res.ok" [.fvar "a"])]
  left := .apply "chk.run" [.fvar "k", .fvar "g", .fvar "t"]
  right := .apply "res.ok" [.fvar "a"]

theorem predecessor_sound (h : Host) :
    ValSoundW (CheckedCalls.meanings h) (hostRelations h) fromPredecessor := by
  intro σ premises
  change (specs h "num.pred" [σ "g"] (σ "f") ∧
    CheckedCalls.settled h [σ "k", σ "f", σ "g", σ "t"]
      (.app (.atom "res.ok") (σ "a")) ∧ True) at premises
  change specs h "chk.run" [σ "k", σ "g", σ "t"] (.app (.atom "res.ok") (σ "a"))
  rw [Data.Heads.numPred (S := specs h)] at premises
  rw [Conv.Heads.chkRun (S := specs h) (h := h) (F := formers h)]
  intro K G T hk hg ht
  exact (premises.2.1 K (G - 1) G T hk (premises.1 G hg) hg ht).2.2

/-- Keep all the original rules and allow the abbreviation at any call. -/
def withPredecessor := CheckedCalls.program ++ [fromPredecessor]

private theorem valid :
    rowsShapeB withPredecessor = true ∧ allRangeRestrictedBool withPredecessor = true := by
  rw [withPredecessor, CheckedCalls.program, List.append_assoc]
  exact checked_append (fun r => r.premises.all callsAppW) rows
    (CheckedCalls.additions ++ [fromPredecessor])
    KernelModule.source_shape KernelModule.source_restricted
    (show rowsShapeB (CheckedCalls.additions ++ [fromPredecessor]) = true by decide +kernel)
    (show allRangeRestrictedBool (CheckedCalls.additions ++ [fromPredecessor]) = true by decide +kernel)

private theorem all_rules (h : Host) :
    ∀ r ∈ withPredecessor, ValSoundW (CheckedCalls.meanings h) (hostRelations h) r := by
  intro r hr
  rcases List.mem_append.mp hr with prior | extra
  · exact CheckedCalls.all_rules h r prior
  · obtain rfl := List.mem_singleton.mp extra
    exact predecessor_sound h

/-- Soundness even when a premise cites a proof that already used this rule. -/
theorem source_sound (h : Host) {facts : Set (FAtom (Fin withPredecessor.length))}
    (host : HostOK (hostRelations h) facts) {call answer : FTerm (Fin withPredecessor.length)}
    (proof : Derives (rowRule withPredecessor) facts call answer) :
    CallSound kEval (strictHS (CheckedCalls.meanings h)) call answer :=
  derives_sound_of_rows
    (rowSound_of_written host valid.1 valid.2 (all_rules h)) proof

/-- Reusing settled calls internally preserves the typed extension justified
by a successful declaration at the observed environment. -/
theorem admission_sound {h : Host} {facts : Set (FAtom (Fin withPredecessor.length))}
    (host : HostOK (hostRelations h) facts)
    {ext pg e eqL ops l p q d w : KVal} {x g E old ar u D} {eqs : Equation → Prop}
    {ts : List (FTerm (Fin withPredecessor.length))} {answer : FTerm (Fin withPredecessor.length)}
    (proof : Derives (rowRule withPredecessor) facts (mkApp "judge.safe" ts) answer)
    (inputs : sequenceOption (ts.map (evalTerm kEval)) = some [ext, pg, e, eqL, ops, l, p, q, d])
    (output : evalTerm kEval answer = some w)
    (hx : Read.bool ext = some x) (hg : Read.pg pg = some g)
    (he : Read.env h e = some E) (hd : Read.eqns h eqL = some old)
    (ha : Read.ops ops = some ar) (hl : Read.level l = some u)
    (left : CheckedCalls.Formed h p) (right : CheckedCalls.Formed h q)
    (decl : Read.decl h d = some D) (policy : AxiomPolicy)
    (rules : ∀ df ∈ old, eqs df) (licensed : ∀ U s, ∀ op ∈ ar, op.Family x g E eqs U s) :
    w = .atom "yes" ∧ TypedDeclStep x g policy (E, eqs) (D.env E, D.eqs eqs) := by
  have observed := (callSound_mkApp_iff _ _ _ _ _).mp (source_sound h host proof) _ inputs
  rw [output, strictHS_some] at observed
  change CheckedCalls.admission h [ext, pg, e, eqL, ops, l, p, q, d] w at observed
  exact ⟨observed.1,
    observed.2 x g E old ar u D hx hg he hd ha hl left right decl eqs policy rules licensed⟩

/-- Synthesis of the innermost bound variable in its actual context. -/
def variableTask (Γ : List LocalDecl) : Task := .synth Γ (.bvar 0) (.bvar 0)

/-- At any positive fuel the same variable test succeeds in one scope
and is refused in the empty scope. Zero fuel settles neither question. -/
theorem context_matters (K : Setting) (n : ℕ) :
    Conv.runK K (n + 1) (variableTask [.cdecl (.sort .zero)]) = .ok (.sort .zero) ∧
    Conv.runK K (n + 1) (variableTask []) = .no ∧
    Conv.runK K 0 (variableTask [.cdecl (.sort .zero)]) = .out ∧
    Conv.runK K 0 (variableTask []) = .out := by
  have yes : Conv.runK K 1 (variableTask [.cdecl (.sort .zero)]) = .ok (.sort .zero) := by rfl
  have no : Conv.runK K 1 (variableTask []) = .no := by rfl
  have le : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  refine ⟨?_, ?_, rfl, rfl⟩
  · refine Eq.trans ?_ yes
    exact run_mono le (show Conv.runK K 1 (variableTask [.cdecl (.sort .zero)]) ≠ .out by simp [yes])
  · refine Eq.trans ?_ no
    exact run_mono le (show Conv.runK K 1 (variableTask []) ≠ .out by simp [no])

#print axioms later
#print axioms predecessor_sound
#print axioms source_sound
#print axioms admission_sound
#print axioms context_matters

end Mettapedia.Languages.Lean.KernelModule.SettledPremises
