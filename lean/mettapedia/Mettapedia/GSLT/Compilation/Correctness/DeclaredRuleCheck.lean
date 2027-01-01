module

public import Mettapedia.GSLT.Compilation.Correctness.IntrinsicRuleExecution
public import Mettapedia.GSLT.LanguageDef.AppliedBindingCheck

/-!
# A decision at each typed result position

The declaration and the final bindings determine the stored pattern,
its abstraction and the arguments of the use. The caller supplies the
two ordered telescopes from the typing of the binding and use sites.
In particular two people of one sort are still two different binders.

This decision checks a single position without executing the result
template. A term slot accepts a symbolic collection. A splice needs a
sequence, including the possibility of a genuinely empty sequence.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedTemplate

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open DeclaredInstantiation (bindingArguments?)
open Mettapedia.GSLT.LanguageDef WellSorted TypedSlots
open ScopedPatterns

namespace Check

variable {l : LanguageDef.Source} {f : FreeTypeContext} {A Δ Γ : List TypeExpr}
    {s : TypeExpr} {bs : Bindings} {r : RewriteRule} {b : RuleBindingSpec}
    {x : String} {path : List ℕ} {kind : Option CollType}

def shaped (c : Cell l f A Γ s) : Option CollType → Bool
  | none => true
  | some k =>
    match s with
    | .collection actual _ => actual == k && (closedElements k c.output.val).isSome
    | _ => false

theorem shaped_iff (c : Cell l f A Γ s) (kind : Option CollType) :
    shaped c kind ↔ c.Exposes kind := by
  cases kind with
  | none => exact ⟨fun _ => c.exposes_term, fun _ => rfl⟩
  | some k =>
    cases s with
    | collection actual t =>
      by_cases eq : actual = k
      · subst actual
        rw [Cell.exposes_iff]
        simp only [shaped,beq_self_eq_true,Bool.true_and,Cell.output,
          CollectionRun.closedElements_eq,Option.isSome_map,CollectionRun.atUse]
      · simp [shaped,eq,Cell.Exposes]
    | _ => simp [shaped,Cell.Exposes]

def enough (r : RewriteRule) (b : RuleBindingSpec) (bs : Bindings) (c : Cell l f A Γ s) : Bool :=
  computedResult r b ||
    decide (extraScope Γ.length c.inputs ≤ support (depths (Inputs.schematic.sites r)) bs)

theorem enough_iff (c : Cell l f A Γ s) : enough r b bs c ↔ Room r b bs c := by
  cases h : computedResult r b <;> simp [enough,Room,h]

def read (l : LanguageDef.Source) (f : FreeTypeContext) (A Δ : List TypeExpr)
    (r : RewriteRule) (b : RuleBindingSpec) (bs : Bindings) (x : String) (path : List ℕ)
    (Γ : List TypeExpr) (s : TypeExpr) (kind : Option CollType) : Option (Cell l f A Γ s) := do
  let value ← bs.lookup x
  let depth ← captureDepth x 0 (Inputs.schematic.sites r)
  if depth != Δ.length then none else
    let ds ← dependencies? b x
    let xs ← bindingArguments? r b depth x
    let ys ← resultArgs r b bs x path Γ.length
    let c ← TypedSlots.Check.cell l f A Δ Γ s ds xs ys value
    if enough r b bs c && shaped c kind then some c else none

theorem read_iff (c : Cell l f A Γ s) :
    read l f A Δ r b bs x path Γ s kind = some c ↔
      Δ = c.origin ∧ Origin c r b bs x ∧ resultArgs r b bs x path Γ.length = some c.inputs ∧
        Room r b bs c ∧ c.Exposes kind := by
  constructor
  · intro h
    simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨value,found,depth,here,h⟩ := h
    split at h
    · contradiction
    · rename_i same
      have depthEq : depth = Δ.length := by simpa using same
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨ds,domains,xs,spine,ys,args,w,checked,h⟩ := h
      split at h
      · cases h
        rename_i accepted
        rw [Bool.and_eq_true,enough_iff,shaped_iff] at accepted
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := TypedSlots.Check.cell_read _ checked
        subst depth
        exact ⟨rfl,⟨found,here,domains,spine⟩,args,accepted⟩
      · contradiction
  · rintro ⟨rfl,origin,args,room,shape⟩
    simp only [read,origin.found,origin.scope,Option.bind_eq_bind,Option.bind_some,bne_self_eq_false,
      Bool.false_eq_true,ite_false,origin.domains,origin.spine,args,TypedSlots.Check.cell_complete,
      (enough_iff c).mpr room,(shaped_iff c kind).mpr shape,Bool.and_self,ite_true]

def accepts (l : LanguageDef.Source) (f : FreeTypeContext) (A Δ : List TypeExpr)
    (r : RewriteRule) (b : RuleBindingSpec) (bs : Bindings) (x : String) (path : List ℕ)
    (Γ : List TypeExpr) (s : TypeExpr) (kind : Option CollType) : Bool :=
  (read l f A Δ r b bs x path Γ s kind).isSome

theorem accepts_iff :
    accepts l f A Δ r b bs x path Γ s kind ↔
      ∃ c : Cell l f A Γ s, Δ = c.origin ∧ Origin c r b bs x ∧
        resultArgs r b bs x path Γ.length = some c.inputs ∧ Room r b bs c ∧ c.Exposes kind := by
  simp only [accepts,Option.isSome_iff_exists,read_iff]

/-- Every checked occurrence supplies an intrinsic witness. -/
def Entries (l : LanguageDef.Source) (f : FreeTypeContext) (A : List TypeExpr)
    (origins : String → List TypeExpr) (r : RewriteRule) (b : RuleBindingSpec) (bs : Bindings) : Test :=
  fun x pos Γ t k => accepts l f A (origins x) r b bs x pos Γ t k

theorem applies {origins : String → List TypeExpr}
    (checked : Covers l (FreeTypeContext.ofList r.typeContext) (Entries l f A origins r b bs)
      [] [] r.right s) :
    Covers l (FreeTypeContext.ofList r.typeContext) (Declared l f A r b bs) [] [] r.right s := by
  refine checked.map ?_
  intro name pos locals sort k ok
  obtain ⟨c,_,cell⟩ := accepts_iff.mp ok
  exact ⟨c,cell⟩

end Check

end Mettapedia.GSLT.Compilation.Correctness.TypedTemplate
