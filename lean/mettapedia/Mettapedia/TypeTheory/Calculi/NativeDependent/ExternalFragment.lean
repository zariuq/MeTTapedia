module

public import Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalSyntax
public import Mettapedia.TypeTheory.Calculi.NativeDependent.RefinementSyntax

/-!
# The external syntax inside refinement syntax

The two grammars share primitive type and term symbols, dependent products,
and dependent sums. Their shared constructors retain the ambient arity and
the order of every argument. Reading back refuses proposition types,
refinements, and assumed premises, including occurrences in annotations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragment

universe u

abbrev symbols (S : Refinement.Symbols.{u}) : External.Symbols.{u} :=
  ⟨S.TypeSymbol, S.TermSymbol, S.typeArity, S.termArity⟩

variable {S : Refinement.Symbols.{u}}

mutual

def includeType : {n : Nat} → External.TypeExpr (symbols S) n → Refinement.TypeExpr S n
  | _, .family symbol arguments => .family symbol fun i => includeTerm (arguments i)
  | _, .pi domain body => .pi (includeType domain) (includeType body)
  | _, .sigma domain body => .sigma (includeType domain) (includeType body)

def includeTerm : {n : Nat} → External.TermExpr (symbols S) n → Refinement.TermExpr S n
  | _, .var index => .var index
  | _, .primitive symbol arguments => .primitive symbol fun i => includeTerm (arguments i)
  | _, .lam domain codomain body => .lam (includeType domain) (includeType codomain) (includeTerm body)
  | _, .app domain body function argument =>
      .app (includeType domain) (includeType body) (includeTerm function) (includeTerm argument)
  | _, .pair domain body first second =>
      .pair (includeType domain) (includeType body) (includeTerm first) (includeTerm second)
  | _, .fst domain body pair => .fst (includeType domain) (includeType body) (includeTerm pair)
  | _, .snd domain body pair => .snd (includeType domain) (includeType body) (includeTerm pair)
  | _, .sigmaElim domain body motive branch pair =>
      .sigmaElim (includeType domain) (includeType body) (includeType motive) (includeTerm branch)
        (includeTerm pair)

end

def includeContext : {n : Nat} → External.ContextExpr (symbols S) n → Refinement.ContextExpr S n
  | _, .nil => .nil
  | _, .snoc prior type => .snoc (includeContext prior) (includeType type)

/-- Read the primitive arguments in their authored order. A refused
argument refuses the complete tuple. -/
def traverseArguments {α : Type u} : {size : Nat} → (Fin size → Option α) → Option (Fin size → α)
  | 0, _ => some Fin.elim0
  | n + 1, arguments => do
      let first ← arguments 0
      let rest ← traverseArguments (fun i : Fin n => arguments i.succ)
      return Fin.cases first rest

theorem traverseArguments_some {α : Type u} {size : Nat} (arguments : Fin size → α) :
    traverseArguments (fun i => some (arguments i)) = some arguments := by
  induction size with
  | zero =>
      apply congrArg some
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      simp only [traverseArguments, Option.bind_eq_bind, Option.bind_some, ih, Option.pure_def, Option.some.injEq]
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

theorem traverseArguments_at {α : Type u} {size : Nat} {arguments : Fin size → Option α}
    {values : Fin size → α} (found : traverseArguments arguments = some values) (index : Fin size) :
    arguments index = some (values index) := by
  induction size with
  | zero => exact Fin.elim0 index
  | succ n ih =>
      cases first : arguments 0 with
      | none => simp [traverseArguments, first] at found
      | some head =>
          cases rest : traverseArguments (fun i : Fin n => arguments i.succ) with
          | none => simp [traverseArguments, first, rest] at found
          | some tail =>
              have same : Fin.cases head tail = values := by
                simpa [traverseArguments, first, rest] using found
              subst values
              exact Fin.cases first (ih rest) index

mutual

def projectType : {n : Nat} → Refinement.TypeExpr S n → Option (External.TypeExpr (symbols S) n)
  | n, .family symbol arguments =>
      (traverseArguments fun i => projectTerm (arguments i)).map
        (@External.TypeExpr.family (symbols S) n symbol)
  | _, .pi domain body => do return .pi (← projectType domain) (← projectType body)
  | _, .sigma domain body => do return .sigma (← projectType domain) (← projectType body)
  | _, .propositions | _, .comprehension _ _ => none

def projectTerm : {n : Nat} → Refinement.TermExpr S n → Option (External.TermExpr (symbols S) n)
  | _, .var index => some (.var index)
  | n, .primitive symbol arguments =>
      (traverseArguments fun i => projectTerm (arguments i)).map
        (@External.TermExpr.primitive (symbols S) n symbol)
  | _, .lam domain codomain body => do
      return .lam (← projectType domain) (← projectType codomain) (← projectTerm body)
  | _, .app domain body function argument => do
      return .app (← projectType domain) (← projectType body) (← projectTerm function) (← projectTerm argument)
  | _, .pair domain body first second => do
      return .pair (← projectType domain) (← projectType body) (← projectTerm first) (← projectTerm second)
  | _, .fst domain body pair => do return .fst (← projectType domain) (← projectType body) (← projectTerm pair)
  | _, .snd domain body pair => do return .snd (← projectType domain) (← projectType body) (← projectTerm pair)
  | _, .sigmaElim domain body motive branch pair => do
      return .sigmaElim (← projectType domain) (← projectType body) (← projectType motive) (← projectTerm branch)
        (← projectTerm pair)
  | _, .quote _ | _, .refine _ _ _ | _, .forget _ _ _ => none

end

def projectContext : {n : Nat} → Refinement.ContextExpr S n → Option (External.ContextExpr (symbols S) n)
  | _, .nil => some .nil
  | _, .snoc prior type => do return .snoc (← projectContext prior) (← projectType type)
  | _, .assume _ _ => none

mutual

theorem project_includeType : {n : Nat} → (code : External.TypeExpr (symbols S) n) →
    projectType (includeType code) = some code
  | n, .family symbol arguments => by
      change (traverseArguments fun i => projectTerm (includeTerm (arguments i))).map
        (@External.TypeExpr.family (symbols S) n symbol) =
          some (@External.TypeExpr.family (symbols S) n symbol arguments)
      rw [show (fun i => projectTerm (includeTerm (arguments i))) = fun i => some (arguments i) from
        funext fun i => project_includeTerm (arguments i), traverseArguments_some]
      rfl
  | _, .pi domain body => by simp [includeType, projectType, project_includeType domain, project_includeType body]
  | _, .sigma domain body => by simp [includeType, projectType, project_includeType domain, project_includeType body]

theorem project_includeTerm : {n : Nat} → (code : External.TermExpr (symbols S) n) →
    projectTerm (includeTerm code) = some code
  | _, .var _ => rfl
  | n, .primitive symbol arguments => by
      change (traverseArguments fun i => projectTerm (includeTerm (arguments i))).map
        (@External.TermExpr.primitive (symbols S) n symbol) =
          some (@External.TermExpr.primitive (symbols S) n symbol arguments)
      rw [show (fun i => projectTerm (includeTerm (arguments i))) = fun i => some (arguments i) from
        funext fun i => project_includeTerm (arguments i), traverseArguments_some]
      rfl
  | _, .lam domain codomain body => by
      simp [includeTerm, projectTerm, project_includeType domain, project_includeType codomain, project_includeTerm body]
  | _, .app domain body function argument => by
      simp [includeTerm, projectTerm, project_includeType domain, project_includeType body,
        project_includeTerm function, project_includeTerm argument]
  | _, .pair domain body first second => by
      simp [includeTerm, projectTerm, project_includeType domain, project_includeType body,
        project_includeTerm first, project_includeTerm second]
  | _, .fst domain body pair => by
      simp [includeTerm, projectTerm, project_includeType domain, project_includeType body, project_includeTerm pair]
  | _, .snd domain body pair => by
      simp [includeTerm, projectTerm, project_includeType domain, project_includeType body, project_includeTerm pair]
  | _, .sigmaElim domain body motive branch pair => by
      simp [includeTerm, projectTerm, project_includeType domain, project_includeType body, project_includeType motive,
        project_includeTerm branch, project_includeTerm pair]

end

theorem project_includeContext : {n : Nat} → (context : External.ContextExpr (symbols S) n) →
    projectContext (includeContext context) = some context
  | _, .nil => rfl
  | _, .snoc prior type => by
      simp [includeContext, projectContext, project_includeContext prior, project_includeType type]

mutual

theorem include_projectType : {n : Nat} → (code : Refinement.TypeExpr S n) →
    {plain : External.TypeExpr (symbols S) n} → projectType code = some plain → includeType plain = code
  | n, .family symbol arguments, _, found => by
      change (traverseArguments fun i => projectTerm (arguments i)).map
        (@External.TypeExpr.family (symbols S) n symbol) = _ at found
      obtain ⟨parts, matched, rfl⟩ := Option.map_eq_some_iff.mp found
      apply congrArg (@Refinement.TypeExpr.family S n symbol)
      funext i
      exact include_projectTerm (arguments i) (traverseArguments_at matched i)
  | _, .pi domain body, _, found => by
      simp only [projectType, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨_, first, _, second, rfl⟩ := found
      simp only [includeType, include_projectType domain first, include_projectType body second]
  | _, .sigma domain body, _, found => by
      simp only [projectType, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨_, first, _, second, rfl⟩ := found
      simp only [includeType, include_projectType domain first, include_projectType body second]
  | _, .propositions, _, found | _, .comprehension _ _, _, found => by simp [projectType] at found

theorem include_projectTerm : {n : Nat} → (code : Refinement.TermExpr S n) →
    {plain : External.TermExpr (symbols S) n} → projectTerm code = some plain → includeTerm plain = code
  | _, .var _, plain, found => by
      simp only [projectTerm, Option.some.injEq] at found
      subst plain
      rfl
  | n, .primitive symbol arguments, _, found => by
      change (traverseArguments fun i => projectTerm (arguments i)).map
        (@External.TermExpr.primitive (symbols S) n symbol) = _ at found
      obtain ⟨parts, matched, rfl⟩ := Option.map_eq_some_iff.mp found
      apply congrArg (@Refinement.TermExpr.primitive S n symbol)
      funext i
      exact include_projectTerm (arguments i) (traverseArguments_at matched i)
  | _, .lam domain codomain body, _, found => by
      simp only [projectTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨_, first, _, second, _, third, rfl⟩ := found
      simp only [includeTerm, include_projectType domain first, include_projectType codomain second,
        include_projectTerm body third]
  | _, .app domain body function argument, _, found => by
      simp only [projectTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨_, first, _, second, _, third, _, fourth, rfl⟩ := found
      simp only [includeTerm, include_projectType domain first, include_projectType body second,
        include_projectTerm function third, include_projectTerm argument fourth]
  | _, .pair domain body first second, _, found => by
      simp only [projectTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨_, domainRead, _, bodyRead, _, firstRead, _, secondRead, rfl⟩ := found
      simp only [includeTerm, include_projectType domain domainRead, include_projectType body bodyRead,
        include_projectTerm first firstRead, include_projectTerm second secondRead]
  | _, .fst domain body pair, _, found => by
      simp only [projectTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨_, first, _, second, _, third, rfl⟩ := found
      simp only [includeTerm, include_projectType domain first, include_projectType body second,
        include_projectTerm pair third]
  | _, .snd domain body pair, _, found => by
      simp only [projectTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨_, first, _, second, _, third, rfl⟩ := found
      simp only [includeTerm, include_projectType domain first, include_projectType body second,
        include_projectTerm pair third]
  | _, .sigmaElim domain body motive branch pair, _, found => by
      simp only [projectTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨_, first, _, second, _, third, _, fourth, _, fifth, rfl⟩ := found
      simp only [includeTerm, include_projectType domain first, include_projectType body second,
        include_projectType motive third, include_projectTerm branch fourth, include_projectTerm pair fifth]
  | _, .quote _, _, found | _, .refine _ _ _, _, found | _, .forget _ _ _, _, found => by
      simp [projectTerm] at found

end

theorem include_projectContext : {n : Nat} → (context : Refinement.ContextExpr S n) →
    {plain : External.ContextExpr (symbols S) n} →
      projectContext context = some plain → includeContext plain = context
  | _, .nil, plain, found => by
      simp only [projectContext, Option.some.injEq] at found
      subst plain
      rfl
  | _, .snoc prior type, _, found => by
      simp only [projectContext, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨_, first, _, second, rfl⟩ := found
      simp only [includeContext, include_projectContext prior first, include_projectType type second]
  | _, .assume _ _, _, found => by simp [projectContext] at found

theorem projectContext_eq_some_iff {n : Nat} {context : Refinement.ContextExpr S n}
    {plain : External.ContextExpr (symbols S) n} :
    projectContext context = some plain ↔ includeContext plain = context :=
  ⟨include_projectContext context, fun same => same ▸ project_includeContext plain⟩

theorem includeType_injective {n : Nat} : Function.Injective (includeType (S := S) (n := n)) := by
  intro left right same
  simpa only [project_includeType, Option.some.injEq] using congrArg (projectType (S := S) (n := n)) same

theorem includeTerm_injective {n : Nat} : Function.Injective (includeTerm (S := S) (n := n)) := by
  intro left right same
  simpa only [project_includeTerm, Option.some.injEq] using congrArg (projectTerm (S := S) (n := n)) same

theorem includeContext_injective {n : Nat} : Function.Injective (includeContext (S := S) (n := n)) := by
  intro left right same
  simpa only [project_includeContext, Option.some.injEq] using congrArg (projectContext (S := S) (n := n)) same

example (type : External.TypeExpr (symbols S) 0) :
    projectContext (includeContext (.snoc .nil type)) = some (.snoc .nil type) :=
  project_includeContext _

example : projectType (.pi .propositions .propositions : Refinement.TypeExpr S 0) = none := rfl

example : projectContext (.assume .nil .truth : Refinement.ContextExpr S 0) = none := rfl

end Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragment
