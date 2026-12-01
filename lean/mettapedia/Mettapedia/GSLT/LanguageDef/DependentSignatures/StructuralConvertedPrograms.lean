import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenGuards

/-! # Fixed dependent root programs at a requested display

The requested type occupies an independent Transform unknown. The same
unknown occurs in the input and the output. A receipt checks conversion
from the rule's principal type to that requested display; the condition
returns only argument transports needed by the structural result.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralConvertedPrograms

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (appTerm inst_appTerm)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (inst inst_congr)
open RuleSyntax.ComputedConditions
open StructuralOpenGuards (schema ready needed table match_iff inst_eq_of_same_fields)
open StructuralOpenPrograms (lowerAt transport inst_lower)
private abbrev Row := RuleSyntax.Presentation.Schematic.Tm

/-- The fresh tag number depends only on the two lowered templates. -/
def tag (l r : Row) := (l.freeVars ∪ r.freeVars).sup id + 1

theorem tag_fresh (l r : Row) : tag l r ∉ l.freeVars ∧ tag l r ∉ r.freeVars := by
  have absent : tag l r ∉ (l.freeVars ∪ r.freeVars) := by
    intro used
    have upper := Finset.le_sup (s := l.freeVars ∪ r.freeVars) (f := id) used
    exact (Nat.not_succ_le_self _) upper
  exact ⟨fun h => absent (Finset.mem_union_left _ h),fun h => absent (Finset.mem_union_right _ h)⟩

private def subject (l r : Row) := appTerm (.var (tag l r)) l
private def result (l r : Row) := appTerm (.var (tag l r)) r

/-- The returned transport table never contains the display itself:
the left row already binds that field. -/
theorem tag_not_requested (l r : Row) : tag l r ∉ needed (subject l r) (result l r) := by
  simp [needed,subject,Compilation.RootRewritesOnTheStep.unknowns_appTerm,RuleSyntax.Machines.unknowns]

/-- Extend the slot/depth assignment with the requested encoded type. -/
private def tagged (l r : Row) (sort : Expr) (assignment : Nat → Expr) (x : Nat) : Expr :=
  if x = tag l r then sort else assignment x

private theorem tagged_lhs (l r : Row) (sort : Expr) (θ : Nat → Expr) :
    inst (tagged l r sort θ) (subject l r) = .app sort (inst θ l) := by
  have stable : inst (tagged l r sort θ) l = inst θ l := inst_congr l (fun x used => by
    have ne : x ≠ tag l r := fun eq => (tag_fresh l r).1 (eq ▸ used)
    simp [tagged,ne])
  change Expr.app (tagged l r sort θ (tag l r)) (inst _ l) = _
  simp [tagged,stable]

private theorem tagged_rhs (l r : Row) (sort : Expr) (θ : Nat → Expr) :
    inst (tagged l r sort θ) (result l r) = .app sort (inst θ r) := by
  have stable : inst (tagged l r sort θ) r = inst θ r := inst_congr r (fun x used => by
    have ne : x ≠ tag l r := fun eq => (tag_fresh l r).2 (eq ▸ used)
    simp [tagged,ne])
  change Expr.app (tagged l r sort θ (tag l r)) (inst _ r) = _
  simp [tagged,stable]

variable {H : Type} {n : Nat} {R : Rules H} (codec : KernelAuthority.Checker.PartialCodec H Pattern)
variable (scalars : PatternCodec.ScalarCodecs) (D : StructuralConversionCode.RootDecoder R.computation)
variable (P : List (Schema H)) (Γ : Ctx H n)
abbrev wire := InferredRootPrograms.typedEncoding (Hosting.termEncoding codec n scalars)

private abbrev lpat (s : Schema H) := lowerAt codec scalars 0 s.left
private abbrev rpat (s : Schema H) := lowerAt codec scalars 0 s.right
private abbrev lhs (s : Schema H) := subject (lpat codec scalars s) (rpat codec scalars s)
private abbrev rhs (s : Schema H) := result (lpat codec scalars s) (rpat codec scalars s)

def emitted := (List.finRange P.length).map fun (i : Fin P.length) =>
  schema i (lhs codec scalars P[i]) (rhs codec scalars P[i])

private abbrev θfor (c : Receipts.Instance D P Γ) (a : Tm H n) :=
  tagged (lpat codec scalars P[c.index]) (rpat codec scalars P[c.index])
    ((Hosting.termEncoding codec n scalars).store a) (transport codec scalars c.assignment)

private theorem inst_subject (c : Receipts.Instance D P Γ) (a : Tm H n) :
    inst (θfor codec scalars D P Γ c a) (lhs codec scalars P[c.index]) =
      (wire codec scalars).store (a,subst c.assignment P[c.index].left) := by
  rw [θfor,lhs,tagged_lhs, lpat,inst_lower]
  rfl

private theorem inst_result (c : Receipts.Instance D P Γ) (a : Tm H n) :
    inst (θfor codec scalars D P Γ c a) (rhs codec scalars P[c.index]) =
      (wire codec scalars).store (a,subst c.assignment P[c.index].right) := by
  rw [θfor,rhs,tagged_rhs,rpat,inst_lower]
  rfl

variable [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

/-- The Boolean tests in the existing receipt checker, evaluated without
constructing its endpoint pair. -/
def accepts (a : Tm H n) (c : Receipts.Instance D P Γ) : Bool :=
  c.arguments.check D && c.conversion.check R.headEq D.decode (subst c.assignment P[c.index].leftType) a

theorem endpoints_iff (a s t : Tm H n) (c : Receipts.Instance D P Γ) :
    c.endpoints D a = some (s,t) ↔ accepts D P Γ a c = true ∧
      subst c.assignment P[c.index].left = s ∧ subst c.assignment P[c.index].right = t := by
  unfold Receipts.Instance.endpoints
  change (if accepts D P Γ a c then some _ else none) = some _ ↔ _
  cases ok : accepts D P Γ a c <;> simp

private def answer (a : Tm H n) (c : Receipts.Instance D P Γ) : Expr :=
  inst (θfor codec scalars D P Γ c a) (table (needed (lhs codec scalars P[c.index]) (rhs codec scalars P[c.index])))

/-- The supplied receipt chooses an assignment but may authorize only
the actual encoded subject and requested display. The answer consists
of the missing argument fields. -/
def hooks (supply : StructuralOpenGuards.Supply D P Γ) : Executable.Builtins
  | id,[x] => match (wire codec scalars (n := n)).read x with
    | some (a,_) => (supply id x).filterMap fun c =>
      if c.index.val == id && (wire codec scalars).store (a,subst c.assignment P[c.index].left) == x &&
        accepts D P Γ a c then some (answer codec scalars D P Γ a c) else none
    | none => []
  | _,_ => []

private theorem mem_hooks (supply : StructuralOpenGuards.Supply D P Γ) (i : Fin P.length)
    (a s : Tm H n) (z : Expr) :
    let x := (wire codec scalars).store (a,s)
    z ∈ hooks codec scalars D P Γ supply i [x] ↔ ∃ c ∈ supply i x,
      c.index = i ∧ accepts D P Γ a c = true ∧ subst c.assignment P[c.index].left = s ∧
      answer codec scalars D P Γ a c = z := by
  dsimp only
  rw [hooks,(wire codec scalars).read_store,List.mem_filterMap]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  split
  next cond =>
    obtain ⟨⟨idx,src⟩,good⟩ := (Bool.and_eq_true_iff.mp cond).imp_left Bool.and_eq_true_iff.mp
    have eq := congrArg Prod.snd ((wire codec scalars).injective (beq_iff_eq.mp src))
    change subst c.assignment P[c.index].left = s at eq
    exact ⟨fun field => ⟨Fin.ext (beq_iff_eq.mp idx),good,eq,Option.some.inj field⟩,
      fun witness => congrArg some witness.2.2.2⟩
  next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,Fin.val_eq_val] at h
    simp only [reduceCtorEq,false_iff]
    rintro ⟨index,valid,src,_⟩
    exact h ⟨⟨index,by rw [src]⟩,valid⟩

theorem schema_exact (supply : StructuralOpenGuards.Supply D P Γ) (i : Fin P.length) (a s : Tm H n) (out : Expr) :
    let x := (wire codec scalars).store (a,s)
    out ∈ (schema i (lhs codec scalars P[i]) (rhs codec scalars P[i])).successors
      (hooks codec scalars D P Γ supply) x ↔
      ∃ c ∈ supply i x, c.index = i ∧ ∃ t, c.endpoints D a = some (s,t) ∧ (wire codec scalars).store (a,t) = out := by
  dsimp only
  rw [match_iff]
  constructor
  · rintro ⟨θ,read,hit,made⟩
    obtain ⟨c,offered,id,ok,src,fields⟩ := (mem_hooks codec scalars D P Γ supply i a s _).mp hit
    subst i
    have expected := inst_subject codec scalars D P Γ c a
    rw [src] at expected
    have same := inst_eq_of_same_fields (lhs codec scalars P[c.index]) (rhs codec scalars P[c.index]) θ
      (θfor codec scalars D P Γ c a) (read.trans expected.symm) fields.symm
    exact ⟨c,offered,rfl,_,(endpoints_iff D P Γ a _ _ c).mpr ⟨ok,src,rfl⟩,
      (inst_result codec scalars D P Γ c a).symm.trans (same.symm.trans made)⟩
  · rintro ⟨c,offered,id,t,checked,made⟩
    subst i
    obtain ⟨ok,src,dst⟩ := (endpoints_iff D P Γ a _ _ c).mp checked
    have first := inst_subject codec scalars D P Γ c a
    have last := inst_result codec scalars D P Γ c a
    rw [src] at first
    rw [dst] at last
    exact ⟨θfor codec scalars D P Γ c a,first,(mem_hooks codec scalars D P Γ supply c.index a s _).mpr
      ⟨c,offered,rfl,ok,src,rfl⟩,last.trans made⟩

/-- The same finite program applies at every display admitted by the
original receipt checker. Both endpoints retain the exact supplied tag. -/
theorem program_exact (supply : StructuralOpenGuards.Supply D P Γ) (a s : Tm H n) (out : Expr) :
    let x := (wire codec scalars).store (a,s)
    out ∈ Executable.successors (hooks codec scalars D P Γ supply) (emitted codec scalars P) x ↔
      ∃ i : Fin P.length, ∃ c ∈ supply i x, c.index = i ∧
        ∃ t, c.endpoints D a = some (s,t) ∧ (wire codec scalars).store (a,t) = out := by
  dsimp only
  simp only [Executable.successors,emitted,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨i,_,rfl⟩,h⟩
    exact ⟨i,(schema_exact codec scalars D P Γ supply i a s out).mp h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,⟨i,List.mem_finRange i,rfl⟩,(schema_exact codec scalars D P Γ supply i a s out).mpr h⟩

private theorem has_source (supply : StructuralOpenGuards.Supply D P Γ) (id : Nat) (x ans : Expr)
    (found : ans ∈ hooks codec scalars D P Γ supply id [x]) :
    ∃ (a s : Tm H n), (wire codec scalars).store (a,s) = x := by
  rw [hooks] at found
  split at found
  next a s entry =>
    obtain ⟨c,_,ok⟩ := List.mem_filterMap.mp found
    split at ok
    next condition =>
      have eq := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp condition).1).2
      exact ⟨a,_,beq_iff_eq.mp eq⟩
    next => cases ok
  next => cases found

/-- A firing on an arbitrary Transform row requires the entire input to be
the canonical encoding of a display and a subject. This also rules out
extra representations which a partial decoder might accept. -/
theorem canonical_input (supply : StructuralOpenGuards.Supply D P Γ) (x out : Expr)
    (hit : out ∈ Executable.successors (hooks codec scalars D P Γ supply) (emitted codec scalars P) x) :
    ∃ (a s : Tm H n), (wire codec scalars).store (a,s) = x := by
  obtain ⟨rule,listed,returned⟩ := List.mem_flatMap.mp hit
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show rule ∈ emitted codec scalars P from listed)
  obtain ⟨_,_,fields,_⟩ := (match_iff _ _ _ _ _ _).mp returned
  exact has_source codec scalars D P Γ supply i x _ fields

/-- A successful firing cannot change its displayed sort. -/
theorem keeps_display (supply : StructuralOpenGuards.Supply D P Γ) (a b s t : Tm H n)
    (hit : (wire codec scalars).store (b,t) ∈ Executable.successors
      (hooks codec scalars D P Γ supply) (emitted codec scalars P) ((wire codec scalars).store (a,s))) : a = b := by
  obtain ⟨_,_,_,_,_,_,eq⟩ := (program_exact codec scalars D P Γ supply a s _).mp hit
  exact congrArg Prod.fst ((wire codec scalars).injective eq)

theorem transform_firing (supply : StructuralOpenGuards.Supply D P Γ) (a s : Tm H n) (out : Expr) :
    let x := (wire codec scalars).store (a,s)
    (∃ r ∈ emitted codec scalars P, RelationStep (hooks codec scalars D P Γ supply).relates r.rule {x} {out}) ↔
      ∃ i : Fin P.length, ∃ c ∈ supply i x, c.index = i ∧
        ∃ t, c.endpoints D a = some (s,t) ∧ (wire codec scalars).store (a,t) = out := by
  have modes : ∀ r ∈ emitted codec scalars P, Executable.Ready r.right [r.left] r.conditions := by
    intro r listed
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
    exact ready i _ _
  exact (Executable.mem_program_successors _ _ modes _ out).symm.trans (program_exact codec scalars D P Γ supply a s out)

/-- Characterization of all admitted root instances with an arbitrary
display, including displays different from their principal expression.
Completeness quantifies over finite checked evidence supplies. -/
theorem source_iff (formed : FormationSensitive.ContextFormation R Γ) (a s t : Tm H n) :
    InstanceAt R (fun r => r ∈ P) Γ a s t ↔ ∃ supply : StructuralOpenGuards.Supply D P Γ,
      (wire codec scalars).store (a,t) ∈ Executable.successors (hooks codec scalars D P Γ supply) (emitted codec scalars P)
        ((wire codec scalars).store (a,s)) := by
  rw [Receipts.instance_iff D P formed]
  constructor
  · rintro ⟨c,ok⟩
    let supply : StructuralOpenGuards.Supply D P Γ := fun _ _ => [c]
    exact ⟨supply,(program_exact codec scalars D P Γ supply a s _).mpr ⟨c.index,c,.head _,rfl,t,ok,rfl⟩⟩
  · rintro ⟨supply,hit⟩
    obtain ⟨_,c,_,_,u,ok,same⟩ := (program_exact codec scalars D P Γ supply a s _).mp hit
    obtain rfl : u = t := congrArg Prod.snd ((wire codec scalars).injective same)
    exact ⟨c,ok⟩

/-- Principal-display instances are admitted by the same converted rule. -/
theorem principal (formed : FormationSensitive.ContextFormation R Γ) (i : Fin P.length)
    (σ : Sub H P[i].arity n) (typed : FormationSensitive.CtxMor R P[i].telescope Γ σ) :
    ∃ supply : StructuralOpenGuards.Supply D P Γ, (wire codec scalars).store (subst σ P[i].leftType,subst σ P[i].right) ∈
      Executable.successors (hooks codec scalars D P Γ supply) (emitted codec scalars P)
        ((wire codec scalars).store (subst σ P[i].leftType,subst σ P[i].left)) :=
  (source_iff codec scalars D P Γ formed _ _ _).mp ⟨P[i],List.getElem_mem _,σ,typed,rfl,rfl,.refl _⟩

/-- Recover the assignment from the supplied subject and request a
conversion to its supplied display. Proposals are rechecked by the gate. -/
def discover (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat) :
    StructuralOpenGuards.Supply D P Γ :=
  fun id row => (do
    if hi : id < P.length then
      let i : Fin P.length := ⟨id,hi⟩
      let (sort,source) ← (wire codec scalars (n := n)).read row
      let σ ← Matching.recover P[i].left source
      Hosting.propose D P (Γ := Γ) sort choices fuel i σ
    else none).toList

omit [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
  [DecidableRel R.cumulative] [DecidableRel R.headEq] in
private theorem proposal_index (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (a : Tm H n) (i : Fin P.length) (σ : Sub H P[i].arity n) (c : Receipts.Instance D P Γ)
    (built : Hosting.propose D P a choices fuel i σ = some c) : c.index = i := by
  simp only [Hosting.propose,Option.bind_eq_bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,rest⟩ := built
  split at rest
  next =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rfl
  next => cases rest

theorem discovered_instance (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (a : Tm H n) (i : Fin P.length) (σ : Sub H P[i].arity n) (covered : Matching.covered P[i].left = true)
    (checked : (Hosting.propose D P (Γ := Γ) a choices fuel i σ).bind (fun c => c.endpoints D a) =
      some (subst σ P[i].left,subst σ P[i].right)) :
    (wire codec scalars).store (a,subst σ P[i].right) ∈ Executable.successors
      (hooks codec scalars D P Γ (discover codec scalars D P Γ choices fuel)) (emitted codec scalars P)
      ((wire codec scalars).store (a,subst σ P[i].left)) := by
  obtain ⟨c,built,valid⟩ := Option.bind_eq_some_iff.mp checked
  apply (program_exact codec scalars D P Γ _ a _ _).mpr
  refine ⟨i,c,?_,proposal_index D P Γ choices fuel a i σ c built,_,valid,rfl⟩
  simp [discover,i.isLt,(wire codec scalars).read_store]
  change ((Matching.recover P[i].left (subst σ P[i].left)).bind fun val =>
    Hosting.propose D P a choices fuel i val) = some c
  rw [Matching.recover_instance _ covered σ]
  exact built

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralConvertedPrograms
