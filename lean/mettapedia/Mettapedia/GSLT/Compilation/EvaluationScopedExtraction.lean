module

public import Mettapedia.GSLT.Compilation.EvaluationScopedRootRule

/-! # Discovering a typed contextual rule from its two intrinsic schema terms

Constructor ports determine the paths. At the two metavariable heads the
indices of the intrinsic syntax give the result sort, formal parameters,
two actual binder contexts and both spines. A successful selection retains
the original source template and every rigid sibling on the output side.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedExtraction
open Mettapedia.OSLF.Binding
open ContextualFamily (support supportArgs)
open ScopedEncoding (BindingContext fillContext)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph

variable {S : Signature} {V : Type} {d : V → MetaArity S}
abbrev Ext (S : Signature) {V : Type} (d : V → MetaArity S) := ScopedRuleUse.Ext S d

mutual
def sites (p : List Nat) : {Γ : Ctx S} → {s : S.Srt} → Term (Ext S d) Γ s → List (V × List Nat)
  | _,_,.var _ => []
  | _,_,.op (.inl _) xs => argSites p 0 xs
  | _,_,.op (.inr (.mk x)) xs => (x,p) :: argSites p 0 xs
def argSites (p : List Nat) (i : Nat) : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args (Ext S d) as Γ → List (V × List Nat)
  | _,_,.nil => []
  | _,_,.cons a as => sites (p ++ [i]) a ++ argSites p (i+1) as
end

mutual
theorem sites_support (p : List Nat) : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (Ext S d) Γ s),
    (sites p t).map Prod.fst = support t
  | _,_,.var _ => rfl
  | _,_,.op (.inl _) xs => argSites_support p 0 xs
  | _,_,.op (.inr (.mk x)) xs => congrArg (List.cons x) (argSites_support p 0 xs)
theorem argSites_support (p : List Nat) (i : Nat) : ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    (xs : Args (Ext S d) as Γ), (argSites p i xs).map Prod.fst = supportArgs xs
  | _,_,.nil => rfl
  | _,_,.cons a as => by simp only [argSites,List.map_append,sites_support _ a,argSites_support _ _ as,supportArgs]
end

structure Focus {S : Signature} {V : Type} (d : V → MetaArity S) (x : V) (A : Ctx S) (i : S.Srt) where
  bound : Ctx S
  context : BindingContext (Ext S d) (bound,(d x).2) (A,i)
  args : PartTransfer.Spine (Ext S d) (d x).1 bound

def call? [DecidableEq V] (x : V) {A : Ctx S} {i : S.Srt} :
    (z : PartTransfer.Located (Ext S d) (A,i)) →
    Option {a : Focus d x A i // fillContext a.context (.op (.inr (.mk x)) a.args) = fillContext z.context z.value}
  | ⟨(Γ,_),.op (.inr (.mk y)) xs,ctx⟩ =>
    if h : y = x then by subst y; exact some ⟨⟨Γ,ctx,xs⟩,rfl⟩ else none
  | _ => none

def focus? [DecidableEq V] (x : V) {A : Ctx S} {i : S.Srt} (t : Term (Ext S d) A i) (path : List Nat) :=
  (PartTransfer.locate t path).bind fun z => (call? x z).map Subtype.val

structure Generated {S : Signature} {V : Type} (d : V → MetaArity S) (A : Ctx S) (i : S.Srt) where
  identity : V
  inputScope : Ctx S
  outputScope : Ctx S
  rule : EvaluationScopedRootRule.Rule d identity A inputScope outputScope i

variable [DecidableEq S.Srt] [DecidableEq V] {A : Ctx S} {i : S.Srt}

def assemble (x : V) (left : Term (Ext S d) A i) (p : List Nat) (a b : Focus d x A i) : Generated d A i :=
  ⟨x,a.bound,b.bound,⟨left,p,b.context,a.args,b.args⟩⟩

/-- Only one input occurrence and one use may be removed from their
surrounding skeletons. Occurrences inside the supplied arguments count.
The output application may itself be the root of the result. -/
def extract? (left right : Term (Ext S d) A i) : Option (Generated d A i) := do
  let [(x,p)] := sites [] left | none
  let [(y,q)] := sites [] right | none
  guard (x = y)
  let a ← focus? x left p
  let b ← focus? x right q
  guard (EvaluationScopedRootRule.proper a.context)
  guard (recognizeVariableArguments a.args).isSome
  return assemble x left p a b

omit [DecidableEq S.Srt] in
/-- The selected source and output calls each reconstruct their entire
original side with the original occurrence and actual arguments. -/
theorem focus_readback (x : V) {t : Term (Ext S d) A i} {p : List Nat} {a : Focus d x A i}
    (found : focus? x t p = some a) :
    fillContext a.context (.op (.inr (.mk x)) a.args) = t := by
  obtain ⟨z,at_,selected⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp selected
  exact a.property.trans (PartTransfer.locate_readback t p z at_)

/-- Characterize the executable selection by occurrence words and the
two original typed cuts. The selection step never inspects a target store. -/
theorem extract_iff {left right : Term (Ext S d) A i} {g : Generated d A i} :
    extract? left right = some g ↔ ∃ x p q, ∃ a b : Focus d x A i,
      sites [] left = [(x,p)] ∧ sites [] right = [(x,q)] ∧
      focus? x left p = some a ∧ focus? x right q = some b ∧ EvaluationScopedRootRule.proper a.context = true ∧
      (∃ sel, recognizeVariableArguments a.args = some sel) ∧ g = assemble x left p a b := by
  constructor
  · intro ok
    unfold extract? at ok
    split at ok
    · split at ok
      · rename_i _ x p hl _ y q hr
        by_cases same : x = y
        · subst y
          cases ha : focus? x left p with
          | none => simp [guard,ha] at ok
          | some a =>
            cases hb : focus? x right q with
            | none => simp [guard,ha,hb] at ok
            | some b =>
              cases hp : EvaluationScopedRootRule.proper a.context <;>
                cases hv : recognizeVariableArguments a.args <;>
                simp_all [guard]
        · simp [guard,same] at ok
      · contradiction
    · contradiction
  · rintro ⟨x,p,q,a,b,l,r,fa,fb,proper,⟨sel,h⟩,rfl⟩
    simp [extract?,l,r,fa,fb,proper,h,guard]

end Mettapedia.GSLT.Compilation.EvaluationScopedExtraction
