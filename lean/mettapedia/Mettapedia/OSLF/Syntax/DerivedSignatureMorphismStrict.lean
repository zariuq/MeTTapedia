module

public import Mettapedia.OSLF.Syntax.DerivedSignatureMorphism

/-!
# Strict signature morphisms as derived ones

A strict signature morphism (`SigMor`) sends each operation to one operation with the same binding
structure. Read as a derived signature morphism (`SigMor.toDerived`), each operation's template is its
image operation applied to the **generic arguments** (`DerivedSigMor.genericArgs`): each argument
slot's metavariable applied to the variables it binds, under its binders.

Filling the generic arguments with the slots of an argument list gives back that list
(`DerivedSigMor.fillArgs_genericArgs`), so arguments placed into generic templates are their own images
(`DerivedSigMor.applyArgs_genericArgs`). On an operation, the derived action of a strict morphism is
head-to-head (`SigMor.mapTerm_toDerived`): the image operation, applied to the images of the arguments.
On every term it is the strict action (`SigMor.mapTerm_toDerived_eq`) of the morphism extended to the
declared metavariables, each going to itself (`SigMor.withFamily`). Strict morphisms are the special
case of derived ones whose templates are single operations on their generic arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding

variable {S T : Signature}

namespace DerivedSigMor

section Generic

variable {U : Signature}

/-- The template of a first slot: its metavariable applied to the variables it binds, under its
binders. -/
def headSlot (slot : MetaArity U) (rest : List (MetaArity U)) :
    Term (withMetas U (slot :: rest)) (slot.1 ++ []) slot.2 :=
  .op (.inr (MetaOp.mk (M := slot :: rest) ⟨0, Nat.succ_pos _⟩))
    (prefixArgs (T := withMetas U (slot :: rest)) (Γ := []) slot.1)

mutual
/-- A template over the slots `rest`, read over `slot :: rest`: each slot moves up by one. -/
def shiftSlots {slot : MetaArity U} {rest : List (MetaArity U)} :
    {Ξ : Ctx U} → {sort : U.Srt} → Term (withMetas U rest) Ξ sort →
      Term (withMetas U (slot :: rest)) Ξ sort
  | _, _, .var index => .var index
  | _, _, .op (.inl operation) arguments => .op (.inl operation) (shiftSlotsArgs arguments)
  | _, _, .op (.inr (.mk index)) arguments =>
      .op (.inr (MetaOp.mk (M := slot :: rest) index.succ)) (shiftSlotsArgs arguments)

/-- Templates of arguments over the slots `rest`, read over `slot :: rest`. -/
def shiftSlotsArgs {slot : MetaArity U} {rest : List (MetaArity U)} :
    {arities : List (MetaArity U)} → {Ξ : Ctx U} → Args (withMetas U rest) arities Ξ →
      Args (withMetas U (slot :: rest)) arities Ξ
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (shiftSlots head) (shiftSlotsArgs tail)
end

/-- **The generic arguments** of a list of slots: each slot's metavariable applied to the variables it
binds, under its binders. -/
def genericArgs : (arities : List (MetaArity U)) → Args (withMetas U arities) arities []
  | [] => .nil
  | slot :: rest => .cons (headSlot slot rest) (shiftSlotsArgs (genericArgs rest))

theorem argsToSub_relabelArgs {W : Type} (declaration : W → MetaArity U)
    {slotArities : List (MetaArity U)} {Ξ : Ctx U} :
    ∀ (binders : Ctx U)
      (arguments : Args (withMetas U slotArities) (binders.map fun binder => ([], binder)) Ξ)
      (sort : U.Srt) (index : Var binders sort),
      argsToSub (relabelArgs declaration arguments) sort index =
        relabel declaration (argsToSub arguments sort index)
  | [], _, _, index => nomatch index
  | _ :: _, .cons _ _, _, .zero => rfl
  | _ :: binders, .cons _ tail, sort, .succ index =>
      argsToSub_relabelArgs declaration binders tail sort index

/-- Injecting a prefix variable does not depend on the operations of the signature. -/
theorem injPrefix_withMetas (slotArities : List (MetaArity U)) {Γ : Ctx U} :
    ∀ (binders : Ctx U) {sort : U.Srt} (index : Var binders sort),
      injPrefix (S := withMetas U slotArities) (Γ := Γ) binders index =
        injPrefix (S := U) (Γ := Γ) binders index
  | [], _, index => nomatch index
  | _ :: _, _, .zero => rfl
  | _ :: binders, _, .succ index => congrArg Var.succ (injPrefix_withMetas slotArities binders index)

/-- Injecting a prefix variable in a family's signature is injecting it in the base signature. -/
theorem injPrefix_signature {W : Type} (declaration : W → MetaArity U) {Γ : Ctx U} :
    ∀ (binders : Ctx U) {sort : U.Srt} (index : Var binders sort),
      injPrefix (S := ContextualFamily.signature U declaration) (Γ := Γ) binders index =
        injPrefix (S := U) (Γ := Γ) binders index
  | [], _, index => nomatch index
  | _ :: _, _, .zero => rfl
  | _ :: binders, _, .succ index => congrArg Var.succ (injPrefix_signature declaration binders index)

/-- Joining the variables of a prefix with the weakened variables of the rest gives every variable. -/
theorem joinSub_injPrefix_weakenVar {V : Signature} {Δ : Ctx V} :
    ∀ (binders : Ctx V) {Θ : Ctx V} (rho : Ren V (binders ++ Δ) Θ),
      ContextualAssignment.joinSub (S := V)
          (fun sort index => Term.var (rho sort (injPrefix binders index)))
          (fun sort index => Term.var (rho sort (weakenVar binders index))) =
        fun sort index => Term.var (S := V) (rho sort index)
  | [], _, _ => rfl
  | _ :: binders, _, rho => by
      funext sort index
      cases index with
      | zero => rfl
      | succ index =>
          exact congrFun (congrFun
            (joinSub_injPrefix_weakenVar binders fun sort' index' => rho sort' (.succ index')) sort) index

/-- **The first slot's template, filled, is the first slot's value.** -/
theorem instantiate_relabel_headSlot {W : Type} (declaration : W → MetaArity U) (slot : MetaArity U)
    (rest : List (MetaArity U)) {Δ : Ctx U}
    (values : ContextualAssignment (ContextualFamily.signature U declaration) (slot :: rest) Δ) :
    ContextualAssignment.instantiate values
        (ContextualAssignment.weakenSub (S := ContextualFamily.signature U declaration) slot.1
          (fun _ index => .var index))
        (liftSub (emptySub (U := ContextualFamily.signature U declaration) (Δ := Δ)) slot.1)
        (relabel declaration (headSlot slot rest)) = values ⟨0, Nat.succ_pos _⟩ := by
  have parameters : argsToSub (ContextualAssignment.instantiateArgs values
        (ContextualAssignment.weakenSub (S := ContextualFamily.signature U declaration) slot.1
          (fun _ index => .var index))
        (liftSub (emptySub (U := ContextualFamily.signature U declaration) (Δ := Δ)) slot.1)
        (relabelArgs declaration (prefixArgs (T := withMetas U (slot :: rest)) (Γ := []) slot.1))) =
      fun _ index => Term.var (S := ContextualFamily.signature U declaration)
        (injPrefix (S := ContextualFamily.signature U declaration) (Γ := Δ) slot.1 index) := by
    funext sort index
    rw [ContextualAssignment.argsToSub_instantiateArgs, argsToSub_relabelArgs, argsToSub_prefixArgs]
    exact (congrArg (liftSub (emptySub (U := ContextualFamily.signature U declaration) (Δ := Δ)) slot.1 sort)
        ((injPrefix_withMetas (slot :: rest) slot.1 index).trans
          (injPrefix_signature declaration slot.1 index).symm)).trans
      (liftSub_injPrefix (emptySub (U := ContextualFamily.signature U declaration) (Δ := Δ)) slot.1 index)
  exact (congrArg (fun arguments => bind (ContextualAssignment.joinSub arguments
      (fun _ index => Term.var (S := ContextualFamily.signature U declaration)
        (weakenVar (S := ContextualFamily.signature U declaration) slot.1 index)))
      (values ⟨0, Nat.succ_pos _⟩)) parameters).trans
    ((congrArg (fun substitution => bind substitution (values ⟨0, Nat.succ_pos _⟩))
      (joinSub_injPrefix_weakenVar (V := ContextualFamily.signature U declaration) (Δ := Δ) slot.1
        fun _ index => index)).trans (bind_id _))

mutual
/-- Filling a template read over one more slot in front skips the first value. -/
theorem instantiate_relabel_shiftSlots {W : Type} (declaration : W → MetaArity U) {slot : MetaArity U}
    {rest : List (MetaArity U)} {Θ : Ctx U}
    (values : ContextualAssignment (ContextualFamily.signature U declaration) (slot :: rest) Θ) :
    ∀ {Ξ Γ : Ctx U} {sort : U.Srt} (ambient : Sub (ContextualFamily.signature U declaration) Θ Γ)
      (valuation : Sub (ContextualFamily.signature U declaration) Ξ Γ)
      (template : Term (withMetas U rest) Ξ sort),
      ContextualAssignment.instantiate values ambient valuation
          (relabel declaration (shiftSlots (slot := slot) template)) =
        ContextualAssignment.instantiate (S := ContextualFamily.signature U declaration) (M := rest)
          (fun index => values index.succ) ambient valuation (relabel declaration template)
  | _, _, _, _, _, .var _ => rfl
  | _, _, _, ambient, valuation, .op (.inl operation) arguments =>
      congrArg (Term.op (S := ContextualFamily.signature U declaration) (Sum.inl operation))
        (instantiateArgs_relabel_shiftSlotsArgs declaration values ambient valuation arguments)
  | _, _, _, ambient, valuation, .op (.inr (.mk index)) arguments =>
      congrArg (fun arguments' => ContextualAssignment.apply values index.succ
          (argsToSub (S := ContextualFamily.signature U declaration) arguments') ambient)
        (instantiateArgs_relabel_shiftSlotsArgs declaration values ambient valuation arguments)

/-- Filling templates of arguments read over one more slot in front skips the first value. -/
theorem instantiateArgs_relabel_shiftSlotsArgs {W : Type} (declaration : W → MetaArity U)
    {slot : MetaArity U} {rest : List (MetaArity U)} {Θ : Ctx U}
    (values : ContextualAssignment (ContextualFamily.signature U declaration) (slot :: rest) Θ) :
    ∀ {arities : List (MetaArity U)} {Ξ Γ : Ctx U}
      (ambient : Sub (ContextualFamily.signature U declaration) Θ Γ)
      (valuation : Sub (ContextualFamily.signature U declaration) Ξ Γ)
      (templates : Args (withMetas U rest) arities Ξ),
      ContextualAssignment.instantiateArgs values ambient valuation
          (relabelArgs declaration (shiftSlotsArgs (slot := slot) templates)) =
        ContextualAssignment.instantiateArgs (S := ContextualFamily.signature U declaration) (M := rest)
          (fun index => values index.succ) ambient valuation (relabelArgs declaration templates)
  | _, _, _, _, _, .nil => rfl
  | _, _, _, ambient, valuation, .cons (bs := binders) head tail =>
      congrArg₂ Args.cons
        (instantiate_relabel_shiftSlots declaration values
          (ContextualAssignment.weakenSub (S := ContextualFamily.signature U declaration) binders ambient)
          (liftSub valuation binders) head)
        (instantiateArgs_relabel_shiftSlotsArgs declaration values ambient valuation tail)
end

/-- **Filling the generic arguments with the slots of an argument list gives back the list.** -/
theorem fillArgs_genericArgs {W : Type} (declaration : W → MetaArity U) {Δ : Ctx U} :
    ∀ {arities : List (MetaArity U)}
      (arguments : Args (ContextualFamily.signature U declaration) arities Δ),
      fillArgs (slots arguments) (relabelArgs declaration (genericArgs arities)) = arguments
  | [], .nil => rfl
  | _ :: rest, .cons head tail =>
      congrArg₂ Args.cons
        (instantiate_relabel_headSlot declaration _ rest (slots (.cons head tail)))
        ((instantiateArgs_relabel_shiftSlotsArgs declaration (slots (.cons head tail))
            (fun _ index => .var index) emptySub (genericArgs rest)).trans
          (fillArgs_genericArgs declaration tail))

theorem relabelArgs_castArgsArity {W : Type} (declaration : W → MetaArity U)
    {slotArities : List (MetaArity U)} {as bs : List (MetaArity U)} (same : as = bs) {Ξ : Ctx U}
    (templates : Args (withMetas U slotArities) as Ξ) :
    relabelArgs declaration (castArgsArity (T := withMetas U slotArities) same templates) =
      castArgsArity (T := withMetas (ContextualFamily.signature U declaration) slotArities) same
        (relabelArgs declaration templates) := by
  subst same
  rfl

theorem fillArgs_castArgsArity {slotArities : List (MetaArity U)} {Δ : Ctx U}
    (values : ContextualAssignment U slotArities Δ) {as bs : List (MetaArity U)} (same : as = bs)
    (templates : Args (withMetas U slotArities) as []) :
    fillArgs values (castArgsArity (T := withMetas U slotArities) same templates) =
      castArgsArity (T := U) same (fillArgs values templates) := by
  subst same
  rfl

end Generic

/-- **Generic templates apply as the arguments themselves**: arguments placed into the generic
templates, cast to another list of arities, are their images, cast alike. -/
theorem applyArgs_genericArgs (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S)
    {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ) {slotArities : List (MetaArity S)}
    (arguments : Args (ContextualFamily.signature S declaration) slotArities Γ)
    {arities : List (MetaArity T)} (same : mapArities F.sortMap slotArities = arities) :
    F.applyArgs declaration ν arguments
        (castArgsArity (T := withMetas T (mapArities F.sortMap slotArities)) same
          (genericArgs (mapArities F.sortMap slotArities))) =
      castArgsArity (T := ContextualFamily.signature T (F.mapDeclaration declaration)) same
        (F.mapArgs declaration ν arguments) := by
  unfold applyArgs
  rw [relabelArgs_castArgsArity, fillArgs_castArgsArity]
  exact congrArg (castArgsArity (T := ContextualFamily.signature T (F.mapDeclaration declaration)) same)
    (fillArgs_genericArgs (F.mapDeclaration declaration) (F.mapArgs declaration ν arguments))

end DerivedSigMor

namespace SigMor

/-- **A strict signature morphism, read as a derived one**: each operation's template is its image
operation applied to the generic arguments. -/
abbrev toDerived (F : SigMor S T) : DerivedSigMor S T where
  sortMap := F.sortMap
  template := fun operation => .op (.inl (F.opMap operation))
    (castArgsArity (T := Binding.withMetas T (mapArities F.sortMap (S.arity operation)))
      (F.carriesArity operation).symm (DerivedSigMor.genericArgs (mapArities F.sortMap (S.arity operation))))

/-- **The head-to-head case**: read as a derived morphism, a strict morphism sends an operation to its
image operation, applied to the images of its arguments. -/
theorem mapTerm_toDerived (F : SigMor S T) {V : Type} (declaration : V → MetaArity S) {Γ : Ctx S}
    {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ) {sort : S.Srt} (operation : S.Op sort)
    (arguments : Args (ContextualFamily.signature S declaration) (S.arity operation) Γ) :
    F.toDerived.mapTerm declaration ν (.op (.inl operation) arguments) =
      .op (.inl (F.opMap operation))
        (castArgsArity (T := ContextualFamily.signature T (F.toDerived.mapDeclaration declaration))
          (F.carriesArity operation).symm (F.toDerived.mapArgs declaration ν arguments)) :=
  congrArg (Term.op (S := ContextualFamily.signature T (F.toDerived.mapDeclaration declaration))
      (Sum.inl (F.opMap operation)))
    (F.toDerived.applyArgs_genericArgs declaration ν arguments (F.carriesArity operation).symm)

/-- **A strict morphism with a family of declared metavariables**: operations go as the morphism sends
them, each declared metavariable to itself, with its parameters and sort carried along the sort map. -/
def withFamily (F : SigMor S T) {V : Type} (declaration : V → MetaArity S) :
    SigMor (ContextualFamily.signature S declaration)
      (ContextualFamily.signature T (F.toDerived.mapDeclaration declaration)) where
  sortMap := F.sortMap
  opMap := fun {sort} operation => match sort, operation with
    | _, .inl operation => .inl (F.opMap operation)
    | _, .inr (.mk identity) => .inr (.mk identity)
  carriesArity := fun {sort} operation => match sort, operation with
    | _, .inl operation => F.carriesArity operation
    | _, .inr (.mk identity) => (mapFlatArity F.sortMap (declaration identity).1).symm

mutual
/-- **Read as a derived morphism, a strict morphism acts as itself**: the action through templates is
the strict action, on every term. -/
theorem mapTerm_toDerived_eq (F : SigMor S T) {V : Type} (declaration : V → MetaArity S) :
    ∀ {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ) {sort : S.Srt}
      (term : Term (ContextualFamily.signature S declaration) Γ sort),
      F.toDerived.mapTerm declaration ν term = Binding.mapTerm (F.withFamily declaration) ν term
  | _, _, _, _, .var _ => rfl
  | _, _, ν, _, .op (.inl operation) arguments =>
      (F.mapTerm_toDerived declaration ν operation arguments).trans
        (congrArg (fun arguments' =>
            Term.op (S := ContextualFamily.signature T (F.toDerived.mapDeclaration declaration))
              (Sum.inl (F.opMap operation))
              (castArgsArity (T := ContextualFamily.signature T (F.toDerived.mapDeclaration declaration))
                (F.carriesArity operation).symm arguments'))
          (mapArgs_toDerived_eq F declaration ν arguments))
  | _, _, ν, _, .op (.inr (.mk identity)) arguments =>
      congrArg (fun arguments' =>
          Term.op (S := ContextualFamily.signature T (F.toDerived.mapDeclaration declaration))
            (Sum.inr (.mk identity))
            (castArgsArity (T := ContextualFamily.signature T (F.toDerived.mapDeclaration declaration))
              (mapFlatArity F.sortMap (declaration identity).1) arguments'))
        (mapArgs_toDerived_eq F declaration ν arguments)

/-- Read as a derived morphism, a strict morphism acts as itself on arguments. -/
theorem mapArgs_toDerived_eq (F : SigMor S T) {V : Type} (declaration : V → MetaArity S) :
    ∀ {arities : List (MetaArity S)} {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ)
      (arguments : Args (ContextualFamily.signature S declaration) arities Γ),
      F.toDerived.mapArgs declaration ν arguments = Binding.mapArgs (F.withFamily declaration) ν arguments
  | _, _, _, _, .nil => rfl
  | _, _, _, ν, .cons (bs := binders) head tail =>
      congrArg₂ Args.cons (mapTerm_toDerived_eq F declaration (liftVarMap F.sortMap ν binders) head)
        (mapArgs_toDerived_eq F declaration ν tail)
end

end SigMor

end Mettapedia.OSLF.Binding

#print axioms Mettapedia.OSLF.Binding.DerivedSigMor.fillArgs_genericArgs
#print axioms Mettapedia.OSLF.Binding.DerivedSigMor.applyArgs_genericArgs
#print axioms Mettapedia.OSLF.Binding.SigMor.mapTerm_toDerived
#print axioms Mettapedia.OSLF.Binding.SigMor.mapTerm_toDerived_eq
