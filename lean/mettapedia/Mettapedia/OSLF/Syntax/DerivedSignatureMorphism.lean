module

public import Mettapedia.OSLF.Syntax.ContextualFamily
public import Mettapedia.OSLF.Syntax.ContextualMetavariableAssignment
public import Mettapedia.OSLF.Syntax.SignatureMorphismMetas

/-!
# Derived signature morphisms

A derived signature morphism (`DerivedSigMor`) sends each sort to a sort and each operation to a
**template**: a term over the target operations whose metavariables are the operation's argument slots,
each slot with its binders and its sort carried along the sort map. A template can be one operation
applied to its slots, or any derived operation: several operations, repeated or unused slots, slots under
binders of the target.

The action on terms (`DerivedSigMor.mapTerm`) is defined over a contextual family of declared
metavariables. An operation becomes its template, filled with the images of its arguments (`fill`) by the
ambient contextual instantiation of `ContextualAssignment`; variables, binders and the declared
metavariables are carried as they are. Arguments placed into templates of other arities (`applyArgs`)
give the action on the arguments of a judgment.

**The theorems.** The action absorbs renamings on both sides (`mapTerm_rename`, `rename_mapTerm`),
commutes with substitution (`mapTerm_bind`) and with the instantiation of declared metavariables
(`instantiate_mapTerm`, `instantiateArgs_applyArgs`). Formation is carried by typing: each template is a
well-sorted term over the target operations at its operation's declared arity, so the image of a
well-sorted term is well-sorted. Sorts may be identified; nothing is inverted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding

variable {S T : Signature}

/-- **A derived signature morphism**: a sort map and, for each operation, a template over the target
operations whose metavariables are the operation's argument slots, carried along the sort map. -/
structure DerivedSigMor (S T : Signature) where
  sortMap : S.Srt → T.Srt
  template : {sort : S.Srt} → (operation : S.Op sort) →
    Term (withMetas T (mapArities sortMap (S.arity operation))) [] (sortMap sort)

namespace DerivedSigMor

/-! ## Filling templates -/

section Fill

variable {U : Signature}

/-- The substitution out of the empty context. -/
def emptySub {Δ : Ctx U} : Sub U [] Δ := fun _ index => nomatch index

theorem emptySub_unique {Δ : Ctx U} (substitution : Sub U [] Δ) : substitution = emptySub :=
  funext fun _ => funext fun index => nomatch index

/-- The values of a template's slots, read off an argument list in the order of the slots. -/
def slots {Δ : Ctx U} : {slotArities : List (MetaArity U)} → Args U slotArities Δ →
    ContextualAssignment U slotArities Δ
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons head _, ⟨0, _⟩ => head
  | _ :: _, .cons _ tail, ⟨n + 1, bound⟩ => slots tail ⟨n, Nat.lt_of_succ_lt_succ bound⟩

/-- A template filled with slot values, in the values' ambient context. -/
def fill {slotArities : List (MetaArity U)} {Δ : Ctx U} (values : ContextualAssignment U slotArities Δ)
    {sort : U.Srt} (template : Term (withMetas U slotArities) [] sort) : Term U Δ sort :=
  ContextualAssignment.instantiate values (fun _ index => .var index) emptySub template

/-- Templates of arguments filled with slot values. -/
def fillArgs {slotArities : List (MetaArity U)} {Δ : Ctx U}
    (values : ContextualAssignment U slotArities Δ) {arities : List (MetaArity U)}
    (templates : Args (withMetas U slotArities) arities []) : Args U arities Δ :=
  ContextualAssignment.instantiateArgs values (fun _ index => .var index) emptySub templates

theorem slots_bindArgs {Δ Δ' : Ctx U} (substitution : Sub U Δ Δ') :
    ∀ {slotArities : List (MetaArity U)} (arguments : Args U slotArities Δ)
      (index : Fin slotArities.length),
      slots (bindArgs substitution arguments) index =
        bind (liftSub substitution (slotArities.get index).1) (slots arguments index)
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ tail, ⟨n + 1, bound⟩ =>
      slots_bindArgs substitution tail ⟨n, Nat.lt_of_succ_lt_succ bound⟩

theorem slots_bindArgs_fun {slotArities : List (MetaArity U)} {Δ Δ' : Ctx U}
    (substitution : Sub U Δ Δ') (arguments : Args U slotArities Δ) :
    slots (bindArgs substitution arguments) = ContextualAssignment.mapSub substitution (slots arguments) :=
  funext fun index => slots_bindArgs substitution arguments index

theorem slots_renameArgs {Δ Δ' : Ctx U} (rho : Ren U Δ Δ') :
    ∀ {slotArities : List (MetaArity U)} (arguments : Args U slotArities Δ)
      (index : Fin slotArities.length),
      slots (renameArgs rho arguments) index =
        rename (liftRen rho (slotArities.get index).1) (slots arguments index)
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ tail, ⟨n + 1, bound⟩ =>
      slots_renameArgs rho tail ⟨n, Nat.lt_of_succ_lt_succ bound⟩

theorem slots_renameArgs_fun {slotArities : List (MetaArity U)} {Δ Δ' : Ctx U}
    (rho : Ren U Δ Δ') (arguments : Args U slotArities Δ) :
    slots (renameArgs rho arguments) = ContextualAssignment.mapRen rho (slots arguments) :=
  funext fun index => slots_renameArgs rho arguments index

/-- Substitution into a filled template substitutes into its slot values. -/
theorem bind_fill {slotArities : List (MetaArity U)} {Δ Δ' : Ctx U}
    (values : ContextualAssignment U slotArities Δ) (substitution : Sub U Δ Δ') {sort : U.Srt}
    (template : Term (withMetas U slotArities) [] sort) :
    bind substitution (fill values template) =
      fill (ContextualAssignment.mapSub substitution values) template := by
  unfold fill
  rw [ContextualAssignment.bind_instantiate, ContextualAssignment.instantiate_mapSub]
  have ambient : (fun sort index => bind (fun _ index' => Term.var index') (substitution sort index)) =
      substitution := funext fun sort => funext fun index => bind_id (substitution sort index)
  rw [ambient, emptySub_unique (fun sort index => bind substitution (emptySub (U := U) sort index))]
  rfl

/-- Renaming a filled template renames its slot values. -/
theorem rename_fill {slotArities : List (MetaArity U)} {Δ Δ' : Ctx U}
    (values : ContextualAssignment U slotArities Δ) (rho : Ren U Δ Δ') {sort : U.Srt}
    (template : Term (withMetas U slotArities) [] sort) :
    rename rho (fill values template) =
      fill (ContextualAssignment.mapRen rho values) template := by
  rw [← ContextualAssignment.mapSub_var, ← bind_fill, bind_var_eq_rename]

end Fill

/-! ## Templates over a contextual family -/

section Relabel

variable {U : Signature}

mutual
/-- A template over a signature, read over the signature extended by a family of declared
metavariables. -/
def relabel {W : Type} (declaration : W → MetaArity U) {slotArities : List (MetaArity U)} :
    {Ξ : Ctx U} → {sort : U.Srt} → Term (withMetas U slotArities) Ξ sort →
      Term (withMetas (ContextualFamily.signature U declaration) slotArities) Ξ sort
  | _, _, .var index => .var index
  | _, _, .op (.inl operation) arguments =>
      .op (.inl (.inl operation)) (relabelArgs declaration arguments)
  | _, _, .op (.inr (.mk slot)) arguments =>
      .op (.inr (MetaOp.mk (S := ContextualFamily.signature U declaration) slot))
        (relabelArgs declaration arguments)

/-- Templates of arguments read over a contextual family. -/
def relabelArgs {W : Type} (declaration : W → MetaArity U) {slotArities : List (MetaArity U)} :
    {arities : List (MetaArity U)} → {Ξ : Ctx U} → Args (withMetas U slotArities) arities Ξ →
      Args (withMetas (ContextualFamily.signature U declaration) slotArities) arities Ξ
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (relabel declaration head) (relabelArgs declaration tail)
end

/-- Weakening a variable in a family's signature is weakening it in the base signature. -/
theorem weakenVar_signature {X : Type} (declaration : X → MetaArity U) {Γ : Ctx U} {sort : U.Srt} :
    ∀ (binders : Ctx U) (index : Var Γ sort),
      weakenVar (S := ContextualFamily.signature U declaration) binders index =
        weakenVar (S := U) binders index
  | [], _ => rfl
  | _ :: binders, index => congrArg Var.succ (weakenVar_signature declaration binders index)

variable {V W : Type} {source : V → MetaArity U} {target : W → MetaArity U}
  (assignment : ContextualFamily.Assignment source target)

theorem slots_instantiateArgs {Δ : Ctx U} :
    ∀ {slotArities : List (MetaArity U)}
      (arguments : Args (ContextualFamily.signature U source) slotArities Δ)
      (index : Fin slotArities.length),
      slots (ContextualFamily.instantiateArgs assignment arguments) index =
        ContextualFamily.instantiate assignment (slots arguments index)
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ tail, ⟨n + 1, bound⟩ =>
      slots_instantiateArgs tail ⟨n, Nat.lt_of_succ_lt_succ bound⟩

theorem slots_instantiateArgs_fun {slotArities : List (MetaArity U)} {Δ : Ctx U}
    (arguments : Args (ContextualFamily.signature U source) slotArities Δ) :
    slots (ContextualFamily.instantiateArgs assignment arguments) =
      fun index => ContextualFamily.instantiate assignment (slots arguments index) :=
  funext fun index => slots_instantiateArgs assignment arguments index

theorem instantiate_weakenSub {Γ Δ : Ctx U} (binders : Ctx U)
    (ambient : Sub (ContextualFamily.signature U source) Γ Δ) :
    (fun sort index => ContextualFamily.instantiate assignment
        (ContextualAssignment.weakenSub (S := ContextualFamily.signature U source) binders ambient sort
          index)) =
      ContextualAssignment.weakenSub (S := ContextualFamily.signature U target) binders
        (fun sort index => ContextualFamily.instantiate assignment (ambient sort index)) :=
  funext fun _ => funext fun index =>
    (ContextualFamily.instantiate_rename assignment _ (ambient _ index)).trans
      (congrArg (fun rho => rename (S := ContextualFamily.signature U target) rho
          (ContextualFamily.instantiate assignment (ambient _ index)))
        (funext fun _ => funext fun position =>
          (weakenVar_signature source binders position).trans
            (weakenVar_signature target binders position).symm))

theorem instantiate_liftSub_fun {Γ Δ : Ctx U}
    (substitution : Sub (ContextualFamily.signature U source) Γ Δ) (binders : Ctx U) :
    (fun sort index => ContextualFamily.instantiate assignment (liftSub substitution binders sort index)) =
      liftSub (fun sort index => ContextualFamily.instantiate assignment (substitution sort index)) binders :=
  funext fun sort => funext fun index =>
    ContextualFamily.instantiate_liftSub assignment substitution binders sort index

theorem instantiate_joinSub {Γ Δ : Ctx U} :
    ∀ (dependencies : Ctx U) (arguments : Sub (ContextualFamily.signature U source) dependencies Δ)
      (ambient : Sub (ContextualFamily.signature U source) Γ Δ),
      (fun sort index => ContextualFamily.instantiate assignment
          (ContextualAssignment.joinSub arguments ambient sort index)) =
        ContextualAssignment.joinSub
          (fun sort index => ContextualFamily.instantiate assignment (arguments sort index))
          (fun sort index => ContextualFamily.instantiate assignment (ambient sort index))
  | [], _, _ => rfl
  | _ :: dependencies, arguments, ambient => by
      funext sort index
      cases index with
      | zero => rfl
      | succ index =>
          exact congrFun (congrFun
            (instantiate_joinSub dependencies (fun r v => arguments r (.succ v)) ambient) sort) index

mutual
/-- **Instantiating declared metavariables passes through a filled template**: the template mentions
none of them, so only its slot values, its ambient values and its valuation are instantiated. -/
theorem instantiate_instantiate_relabel {slotArities : List (MetaArity U)} {Θ : Ctx U}
    (values : ContextualAssignment (ContextualFamily.signature U source) slotArities Θ) :
    ∀ {Ξ Γ : Ctx U} {sort : U.Srt} (ambient : Sub (ContextualFamily.signature U source) Θ Γ)
      (valuation : Sub (ContextualFamily.signature U source) Ξ Γ)
      (template : Term (withMetas U slotArities) Ξ sort),
      ContextualFamily.instantiate assignment
          (ContextualAssignment.instantiate values ambient valuation (relabel source template)) =
        ContextualAssignment.instantiate
          (fun slot => ContextualFamily.instantiate assignment (values slot))
          (fun sort index => ContextualFamily.instantiate assignment (ambient sort index))
          (fun sort index => ContextualFamily.instantiate assignment (valuation sort index))
          (relabel target template)
  | _, _, _, _, _, .var _ => rfl
  | _, _, _, ambient, valuation, .op (.inl operation) arguments =>
      congrArg (Term.op (S := ContextualFamily.signature U target) (Sum.inl operation))
        (instantiateArgs_instantiateArgs_relabel values ambient valuation arguments)
  | _, _, _, ambient, valuation, .op (.inr (.mk slot)) arguments =>
      have spine : (fun sort index => ContextualFamily.instantiate assignment
            (argsToSub (ContextualAssignment.instantiateArgs values ambient valuation
              (relabelArgs source arguments)) sort index)) =
          argsToSub (ContextualAssignment.instantiateArgs
            (fun slot => ContextualFamily.instantiate assignment (values slot))
            (fun sort index => ContextualFamily.instantiate assignment (ambient sort index))
            (fun sort index => ContextualFamily.instantiate assignment (valuation sort index))
            (relabelArgs target arguments)) :=
        funext fun sort => funext fun index =>
          (ContextualFamily.argsToSub_instantiateArgs assignment _ _ sort index).symm.trans
            (congrArg (fun arguments' => argsToSub (S := ContextualFamily.signature U target) arguments' sort index)
              (instantiateArgs_instantiateArgs_relabel values ambient valuation arguments))
      (ContextualFamily.instantiate_bind assignment _ (values slot)).trans
        (congrArg (fun environment => bind environment (ContextualFamily.instantiate assignment (values slot)))
          ((instantiate_joinSub assignment _ _ ambient).trans
            (congrArg (fun arguments' => ContextualAssignment.joinSub arguments'
                (fun sort index => ContextualFamily.instantiate assignment (ambient sort index)))
              spine)))

theorem instantiateArgs_instantiateArgs_relabel {slotArities : List (MetaArity U)} {Θ : Ctx U}
    (values : ContextualAssignment (ContextualFamily.signature U source) slotArities Θ) :
    ∀ {arities : List (MetaArity U)} {Ξ Γ : Ctx U}
      (ambient : Sub (ContextualFamily.signature U source) Θ Γ)
      (valuation : Sub (ContextualFamily.signature U source) Ξ Γ)
      (templates : Args (withMetas U slotArities) arities Ξ),
      ContextualFamily.instantiateArgs assignment
          (ContextualAssignment.instantiateArgs values ambient valuation (relabelArgs source templates)) =
        ContextualAssignment.instantiateArgs
          (fun slot => ContextualFamily.instantiate assignment (values slot))
          (fun sort index => ContextualFamily.instantiate assignment (ambient sort index))
          (fun sort index => ContextualFamily.instantiate assignment (valuation sort index))
          (relabelArgs target templates)
  | _, _, _, _, _, .nil => rfl
  | _, _, _, ambient, valuation, .cons (bs := binders) head tail =>
      congrArg₂ Args.cons
        ((instantiate_instantiate_relabel values
            (ContextualAssignment.weakenSub (S := ContextualFamily.signature U source) binders ambient)
            (liftSub valuation binders) head).trans
          (congrArg₂ (fun ambient' valuation' => ContextualAssignment.instantiate
              (fun slot => ContextualFamily.instantiate assignment (values slot)) ambient' valuation'
              (relabel target head))
            (instantiate_weakenSub assignment binders ambient)
            (instantiate_liftSub_fun assignment valuation binders)))
        (instantiateArgs_instantiateArgs_relabel values ambient valuation tail)
end

/-- Instantiating declared metavariables in a filled template instantiates its slot values. -/
theorem instantiate_fill {slotArities : List (MetaArity U)} {Δ : Ctx U}
    (values : ContextualAssignment (ContextualFamily.signature U source) slotArities Δ) {sort : U.Srt}
    (template : Term (withMetas U slotArities) [] sort) :
    ContextualFamily.instantiate assignment (fill values (relabel source template)) =
      fill (fun slot => ContextualFamily.instantiate assignment (values slot)) (relabel target template) :=
  (instantiate_instantiate_relabel assignment values (fun _ index => .var index) emptySub template).trans
    (congrArg (fun valuation => ContextualAssignment.instantiate
        (fun slot => ContextualFamily.instantiate assignment (values slot)) (fun _ index => .var index)
        valuation (relabel target template))
      (emptySub_unique (fun sort index => ContextualFamily.instantiate assignment
        (emptySub (U := ContextualFamily.signature U source) (Δ := Δ) sort index))))

/-- Instantiating declared metavariables in filled argument templates instantiates their slot values. -/
theorem instantiateArgs_fillArgs {slotArities : List (MetaArity U)} {Δ : Ctx U}
    (values : ContextualAssignment (ContextualFamily.signature U source) slotArities Δ)
    {arities : List (MetaArity U)} (templates : Args (withMetas U slotArities) arities []) :
    ContextualFamily.instantiateArgs assignment (fillArgs values (relabelArgs source templates)) =
      fillArgs (fun slot => ContextualFamily.instantiate assignment (values slot))
        (relabelArgs target templates) :=
  (instantiateArgs_instantiateArgs_relabel assignment values (fun _ index => .var index) emptySub
      templates).trans
    (congrArg (fun valuation => ContextualAssignment.instantiateArgs
        (fun slot => ContextualFamily.instantiate assignment (values slot)) (fun _ index => .var index)
        valuation (relabelArgs target templates))
      (emptySub_unique (fun sort index => ContextualFamily.instantiate assignment
        (emptySub (U := ContextualFamily.signature U source) (Δ := Δ) sort index))))

theorem instantiateArgs_castArgsArity {as bs : List (MetaArity U)} (same : as = bs) {Γ : Ctx U}
    (arguments : Args (ContextualFamily.signature U source) as Γ) :
    ContextualFamily.instantiateArgs assignment
        (castArgsArity (T := ContextualFamily.signature U source) same arguments) =
      castArgsArity (T := ContextualFamily.signature U target) same
        (ContextualFamily.instantiateArgs assignment arguments) := by
  subst same
  rfl

end Relabel

/-! ## The action on terms -/

/-- The declarations of a family, with parameters and sorts carried along the sort map. -/
abbrev mapDeclaration (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) :
    V → MetaArity T :=
  fun identity => ((declaration identity).1.map F.sortMap, F.sortMap (declaration identity).2)

mutual
/-- **The action on terms.** An operation becomes its template, filled with the images of its
arguments; variables, binders and declared metavariables are carried as they are. -/
def mapTerm (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) :
    {Γ : Ctx S} → {Δ : Ctx T} → VarMap F.sortMap Γ Δ → {sort : S.Srt} →
      Term (ContextualFamily.signature S declaration) Γ sort →
        Term (ContextualFamily.signature T (F.mapDeclaration declaration)) Δ (F.sortMap sort)
  | _, _, ν, _, .var index => .var (ν _ index)
  | _, _, ν, _, .op (.inl operation) arguments =>
      fill (slots (mapArgs F declaration ν arguments))
        (relabel (F.mapDeclaration declaration) (F.template operation))
  | _, _, ν, _, .op (.inr (.mk identity)) arguments =>
      .op (.inr (.mk identity))
        (castArgsArity (T := ContextualFamily.signature T (F.mapDeclaration declaration))
          (mapFlatArity F.sortMap (declaration identity).1) (mapArgs F declaration ν arguments))

/-- The action on arguments, each under its own binders. -/
def mapArgs (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) :
    {arities : List (MetaArity S)} → {Γ : Ctx S} → {Δ : Ctx T} → VarMap F.sortMap Γ Δ →
      Args (ContextualFamily.signature S declaration) arities Γ →
        Args (ContextualFamily.signature T (F.mapDeclaration declaration)) (mapArities F.sortMap arities) Δ
  | _, _, _, _, .nil => .nil
  | _, _, _, ν, .cons (bs := binders) head tail =>
      .cons (mapTerm F declaration (liftVarMap F.sortMap ν binders) head) (mapArgs F declaration ν tail)
end

/-- **Arguments placed into templates** of other arities: the images of the arguments fill the
templates' slots. -/
def applyArgs (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) {Γ : Ctx S} {Δ : Ctx T}
    (ν : VarMap F.sortMap Γ Δ) {slotArities : List (MetaArity S)}
    (arguments : Args (ContextualFamily.signature S declaration) slotArities Γ)
    {arities : List (MetaArity T)}
    (templates : Args (withMetas T (mapArities F.sortMap slotArities)) arities []) :
    Args (ContextualFamily.signature T (F.mapDeclaration declaration)) arities Δ :=
  fillArgs (slots (F.mapArgs declaration ν arguments)) (relabelArgs (F.mapDeclaration declaration) templates)

/-- The images of an assignment's values, each at its metavariable's mapped parameters. -/
def mapAssignment (F : DerivedSigMor S T) {V W : Type} {source : V → MetaArity S}
    {target : W → MetaArity S} (assignment : ContextualFamily.Assignment source target) :
    ContextualFamily.Assignment (F.mapDeclaration source) (F.mapDeclaration target) :=
  fun identity => F.mapTerm target (mapVar F.sortMap) (assignment identity)

/-! ## Renaming travels -/

mutual
theorem mapTerm_rename (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) :
    ∀ {Γ Γ' : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ' Δ) (rho : Ren S Γ Γ')
      {sort : S.Srt} (term : Term (ContextualFamily.signature S declaration) Γ sort),
      F.mapTerm declaration ν (rename rho term) =
        F.mapTerm declaration (fun r y => ν r (rho r y)) term
  | _, _, _, _, _, _, .var _ => rfl
  | _, _, _, ν, rho, _, .op (.inl _) arguments => by
      simp only [rename, mapTerm]
      rw [mapArgs_rename F declaration ν rho arguments]
  | _, _, _, ν, rho, _, .op (.inr (.mk _)) arguments => by
      simp only [rename, mapTerm]
      rw [mapArgs_rename F declaration ν rho arguments]

theorem mapArgs_rename (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) :
    ∀ {Γ Γ' : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ' Δ) (rho : Ren S Γ Γ')
      {arities : List (MetaArity S)} (arguments : Args (ContextualFamily.signature S declaration) arities Γ),
      F.mapArgs declaration ν (renameArgs rho arguments) =
        F.mapArgs declaration (fun r y => ν r (rho r y)) arguments
  | _, _, _, _, _, _, .nil => rfl
  | _, _, _, ν, rho, _, .cons (bs := binders) head tail =>
      congrArg₂ Args.cons
        ((mapTerm_rename F declaration (liftVarMap F.sortMap ν binders) (liftRen rho binders) head).trans
          (congrArg (fun ν' => F.mapTerm declaration ν' head)
            (funext fun r => funext fun y => liftVarMap_liftRen F.sortMap ν rho binders r y)))
        (mapArgs_rename F declaration ν rho tail)
end

mutual
theorem rename_mapTerm (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) :
    ∀ {Γ : Ctx S} {Δ Δ' : Ctx T} (ν : VarMap F.sortMap Γ Δ) (rho : Ren T Δ Δ')
      {sort : S.Srt} (term : Term (ContextualFamily.signature S declaration) Γ sort),
      rename (S := ContextualFamily.signature T (F.mapDeclaration declaration)) rho
          (F.mapTerm declaration ν term) =
        F.mapTerm declaration (fun r y => rho (F.sortMap r) (ν r y)) term
  | _, _, _, _, _, _, .var _ => rfl
  | _, _, _, ν, rho, _, .op (.inl _) arguments => by
      simp only [mapTerm]
      rw [rename_fill, ← renameArgs_mapArgs F declaration ν rho arguments, slots_renameArgs_fun]
  | _, _, _, ν, rho, _, .op (.inr (.mk _)) arguments => by
      simp only [mapTerm, rename]
      rw [renameArgs_castArgsArity, renameArgs_mapArgs F declaration ν rho arguments]

theorem renameArgs_mapArgs (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) :
    ∀ {Γ : Ctx S} {Δ Δ' : Ctx T} (ν : VarMap F.sortMap Γ Δ) (rho : Ren T Δ Δ')
      {arities : List (MetaArity S)} (arguments : Args (ContextualFamily.signature S declaration) arities Γ),
      renameArgs (S := ContextualFamily.signature T (F.mapDeclaration declaration)) rho
          (F.mapArgs declaration ν arguments) =
        F.mapArgs declaration (fun r y => rho (F.sortMap r) (ν r y)) arguments
  | _, _, _, _, _, _, .nil => rfl
  | _, _, _, ν, rho, _, .cons (bs := binders) head tail =>
      congrArg₂ Args.cons
        ((rename_mapTerm F declaration (liftVarMap F.sortMap ν binders)
            (liftRen rho (binders.map F.sortMap)) head).trans
          (congrArg (fun ν' => F.mapTerm declaration ν' head)
            (funext fun r => funext fun y => liftRen_liftVarMap F.sortMap ν rho binders r y)))
        (renameArgs_mapArgs F declaration ν rho tail)
end

/-! ## Substitution travels -/

theorem liftSub_compat (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S)
    {Γ Γ' : Ctx S} {Δ Δ' : Ctx T} (ν : VarMap F.sortMap Γ Δ') (ν' : VarMap F.sortMap Γ' Δ)
    (substitution : Sub (ContextualFamily.signature S declaration) Γ Γ')
    (substitution' : Sub (ContextualFamily.signature T (F.mapDeclaration declaration)) Δ' Δ)
    (compatible : ∀ (sort : S.Srt) (index : Var Γ sort),
      substitution' (F.sortMap sort) (ν sort index) = F.mapTerm declaration ν' (substitution sort index)) :
    ∀ (binders : List S.Srt) (sort : S.Srt) (index : Var (binders ++ Γ) sort),
      liftSub substitution' (binders.map F.sortMap) (F.sortMap sort)
          (liftVarMap F.sortMap ν binders sort index) =
        F.mapTerm declaration (liftVarMap F.sortMap ν' binders) (liftSub substitution binders sort index)
  | [], sort, index => compatible sort index
  | binder :: binders, sort, index => by
      cases index with
      | zero => rfl
      | succ index =>
          show weaken (liftSub substitution' (binders.map F.sortMap) (F.sortMap sort)
              (liftVarMap F.sortMap ν binders sort index)) = _
          rw [liftSub_compat F declaration ν ν' substitution substitution' compatible binders sort index]
          show rename (fun _ v => Var.succ v)
              (F.mapTerm declaration (liftVarMap F.sortMap ν' binders) (liftSub substitution binders sort index)) =
            F.mapTerm declaration (liftVarMap F.sortMap ν' (binder :: binders))
              (rename (fun _ v => Var.succ v) (liftSub substitution binders sort index))
          rw [F.rename_mapTerm declaration, F.mapTerm_rename declaration]
          rfl

mutual
/-- **Substitution commutes with the action**, along any substitution downstream that agrees with it
on the translated variables. -/
theorem mapTerm_bind (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) :
    ∀ {Γ Γ' : Ctx S} {Δ Δ' : Ctx T} (ν : VarMap F.sortMap Γ Δ') (ν' : VarMap F.sortMap Γ' Δ)
      (substitution : Sub (ContextualFamily.signature S declaration) Γ Γ')
      (substitution' : Sub (ContextualFamily.signature T (F.mapDeclaration declaration)) Δ' Δ)
      (_ : ∀ (sort : S.Srt) (index : Var Γ sort),
        substitution' (F.sortMap sort) (ν sort index) = F.mapTerm declaration ν' (substitution sort index))
      {sort : S.Srt} (term : Term (ContextualFamily.signature S declaration) Γ sort),
      F.mapTerm declaration ν' (bind substitution term) = bind substitution' (F.mapTerm declaration ν term)
  | _, _, _, _, _, _, _, _, compatible, _, .var index => (compatible _ index).symm
  | _, _, _, _, ν, ν', substitution, substitution', compatible, _, .op (.inl _) arguments => by
      simp only [bind, mapTerm]
      rw [mapArgs_bind F declaration ν ν' substitution substitution' compatible arguments, bind_fill,
        slots_bindArgs_fun]
  | _, _, _, _, ν, ν', substitution, substitution', compatible, _, .op (.inr (.mk _)) arguments => by
      simp only [bind, mapTerm]
      rw [mapArgs_bind F declaration ν ν' substitution substitution' compatible arguments,
        bindArgs_castArgsArity]

theorem mapArgs_bind (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) :
    ∀ {Γ Γ' : Ctx S} {Δ Δ' : Ctx T} (ν : VarMap F.sortMap Γ Δ') (ν' : VarMap F.sortMap Γ' Δ)
      (substitution : Sub (ContextualFamily.signature S declaration) Γ Γ')
      (substitution' : Sub (ContextualFamily.signature T (F.mapDeclaration declaration)) Δ' Δ)
      (_ : ∀ (sort : S.Srt) (index : Var Γ sort),
        substitution' (F.sortMap sort) (ν sort index) = F.mapTerm declaration ν' (substitution sort index))
      {arities : List (MetaArity S)} (arguments : Args (ContextualFamily.signature S declaration) arities Γ),
      F.mapArgs declaration ν' (bindArgs substitution arguments) =
        bindArgs substitution' (F.mapArgs declaration ν arguments)
  | _, _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, ν, ν', substitution, substitution', compatible, _, .cons (bs := binders) head tail =>
      congrArg₂ Args.cons
        (mapTerm_bind F declaration (liftVarMap F.sortMap ν binders) (liftVarMap F.sortMap ν' binders)
          (liftSub substitution binders) (liftSub substitution' (binders.map F.sortMap))
          (liftSub_compat F declaration ν ν' substitution substitution' compatible binders) head)
        (mapArgs_bind F declaration ν ν' substitution substitution' compatible tail)
end

theorem mapArgs_flat_cons (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S)
    {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ) {binders : List S.Srt} {sort : S.Srt}
    (head : Term (ContextualFamily.signature S declaration) Γ sort)
    (tail : Args (ContextualFamily.signature S declaration) (binders.map (fun b => ([], b))) Γ) :
    castArgsArity (T := ContextualFamily.signature T (F.mapDeclaration declaration))
        (mapFlatArity F.sortMap (sort :: binders))
        (F.mapArgs declaration ν (.cons (bs := []) head tail)) =
      .cons (bs := []) (F.mapTerm declaration ν head)
        (castArgsArity (T := ContextualFamily.signature T (F.mapDeclaration declaration))
          (mapFlatArity F.sortMap binders) (F.mapArgs declaration ν tail)) :=
  castArgsArity_cons (T := ContextualFamily.signature T (F.mapDeclaration declaration)) rfl
    (mapFlatArity F.sortMap binders) _ _

/-- The parameters of a declared metavariable, read off its mapped arguments. -/
theorem argsToSub_mapArgs (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S)
    {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ) :
    ∀ {binders : List S.Srt}
      (arguments : Args (ContextualFamily.signature S declaration) (binders.map (fun b => ([], b))) Γ)
      (sort : S.Srt) (index : Var binders sort),
      argsToSub (castArgsArity (T := ContextualFamily.signature T (F.mapDeclaration declaration))
          (mapFlatArity F.sortMap binders) (F.mapArgs declaration ν arguments))
          (F.sortMap sort) (mapVar F.sortMap sort index) =
        F.mapTerm declaration ν (argsToSub arguments sort index)
  | [], _, _, index => nomatch index
  | _ :: _, .cons head tail, _, .zero => by
      rw [mapArgs_flat_cons]
      rfl
  | _ :: _, .cons head tail, _, .succ index => by
      rw [mapArgs_flat_cons]
      exact argsToSub_mapArgs F declaration ν tail _ index

/-! ## Instantiation travels -/

mutual
/-- **Instantiation commutes with the action**: instantiating the image with the images of an
assignment's values is the image of the instance. -/
theorem instantiate_mapTerm (F : DerivedSigMor S T) {V W : Type} {source : V → MetaArity S}
    {target : W → MetaArity S} (assignment : ContextualFamily.Assignment source target) :
    ∀ {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ) {sort : S.Srt}
      (term : Term (ContextualFamily.signature S source) Γ sort),
      ContextualFamily.instantiate (F.mapAssignment assignment) (F.mapTerm source ν term) =
        F.mapTerm target ν (ContextualFamily.instantiate assignment term)
  | _, _, _, _, .var _ => rfl
  | _, _, ν, _, .op (.inl _) arguments => by
      simp only [mapTerm, ContextualFamily.instantiate]
      rw [instantiate_fill, ← instantiateArgs_mapArgs F assignment ν arguments, slots_instantiateArgs_fun]
  | _, _, ν, _, .op (.inr (.mk identity)) arguments => by
      simp only [mapTerm, ContextualFamily.instantiate]
      rw [instantiateArgs_castArgsArity, instantiateArgs_mapArgs F assignment ν arguments]
      exact (F.mapTerm_bind target (mapVar F.sortMap) ν
        (argsToSub (ContextualFamily.instantiateArgs assignment arguments))
        (argsToSub (castArgsArity (T := ContextualFamily.signature T (F.mapDeclaration target))
          (mapFlatArity F.sortMap (source identity).1)
          (F.mapArgs target ν (ContextualFamily.instantiateArgs assignment arguments))))
        (F.argsToSub_mapArgs target ν (ContextualFamily.instantiateArgs assignment arguments))
        (assignment identity)).symm

theorem instantiateArgs_mapArgs (F : DerivedSigMor S T) {V W : Type} {source : V → MetaArity S}
    {target : W → MetaArity S} (assignment : ContextualFamily.Assignment source target) :
    ∀ {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ) {arities : List (MetaArity S)}
      (arguments : Args (ContextualFamily.signature S source) arities Γ),
      ContextualFamily.instantiateArgs (F.mapAssignment assignment) (F.mapArgs source ν arguments) =
        F.mapArgs target ν (ContextualFamily.instantiateArgs assignment arguments)
  | _, _, _, _, .nil => rfl
  | _, _, ν, _, .cons (bs := binders) head tail =>
      congrArg₂ Args.cons (instantiate_mapTerm F assignment (liftVarMap F.sortMap ν binders) head)
        (instantiateArgs_mapArgs F assignment ν tail)
end

/-- **Instantiation commutes with arguments placed into templates.** -/
theorem instantiateArgs_applyArgs (F : DerivedSigMor S T) {V W : Type} {source : V → MetaArity S}
    {target : W → MetaArity S} (assignment : ContextualFamily.Assignment source target)
    {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ) {slotArities : List (MetaArity S)}
    (arguments : Args (ContextualFamily.signature S source) slotArities Γ) {arities : List (MetaArity T)}
    (templates : Args (withMetas T (mapArities F.sortMap slotArities)) arities []) :
    ContextualFamily.instantiateArgs (F.mapAssignment assignment) (F.applyArgs source ν arguments templates) =
      F.applyArgs target ν (ContextualFamily.instantiateArgs assignment arguments) templates := by
  unfold applyArgs
  rw [instantiateArgs_fillArgs, ← instantiateArgs_mapArgs F assignment ν arguments,
    slots_instantiateArgs_fun]

end DerivedSigMor

end Mettapedia.OSLF.Binding

#print axioms Mettapedia.OSLF.Binding.DerivedSigMor.bind_fill
#print axioms Mettapedia.OSLF.Binding.DerivedSigMor.instantiate_fill
#print axioms Mettapedia.OSLF.Binding.DerivedSigMor.mapTerm_bind
#print axioms Mettapedia.OSLF.Binding.DerivedSigMor.instantiate_mapTerm
#print axioms Mettapedia.OSLF.Binding.DerivedSigMor.instantiateArgs_applyArgs
