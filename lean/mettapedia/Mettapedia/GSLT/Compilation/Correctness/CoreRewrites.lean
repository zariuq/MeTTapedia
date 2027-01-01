module

public import Mettapedia.GSLT.Compilation.Correctness.Presentation
public import Mettapedia.GSLT.Compilation.ScopedStepInference
public import Mettapedia.OSLF.Syntax.ContextualRigidTerms

/-!
# The core's rewrite rules on the transform step

The scoped-step elaboration reads each rewrite rule of a language's core, at a result type, as a
contextual inference over step judgments with two endpoints (`ScopedStepInference.Authored.read`,
`Authored.inference`), and at every ambient object context as the same inference with its schema extended by
that context (`Authored.inferenceAt`). As a presentation, with one site per rule and result type that reads and
per ambient context, the core compiles to the transform step correctly: the transform step answers exactly the
least closure of the rules' instances (`transform_iff_holds`), with one transform rule per site, reading back to
the rule's inference at its context (`one_to_one`), and with equal call traces (`traces`). Nothing chooses among
rules, instances or premise citations.

**Premises under binders.** A premise whose step is under local binders is a judgment at those binders followed
by the ambient context, derived by the rules read at that extended context: congruence under binders and premises
under binders are one construction. Contextual bodies at an ambient context assign the extended metavariables
(`liftBodies`), and every object assignment arises so (`liftBodies_surjective_at`); at them a rule's judgments
are the claims between the contextual instances of its schemas, with the binders a premise opens in front of the
ambient variables, hence fresh (`instantiate_extendAmbient`, `conclusionAt_instance`, `premiseAt_instance`). A
claim at a context is concluded only by rules read there (`holds_cases`). At the empty context the instances are
the closed rule's (`extendAmbientJudgment_nil_instance`, `liftBodies_surjective`), so closed claims are derived by
closed rule instances (`holds_closed`, `holds_closed_induction`).

This is the compilation half for the core. Its adequacy against the pattern-level step is in
`CoreRewritesAdequacy`: for rules without premises, the presentation derives a claim from a canonical source
exactly when the reference step (`ReferenceStep`) steps the source's erasure to the target's, up to erasure.
`CoreRewritesPremises` extends it to congruence rules, whose premises step one bare metavariable to another
with no local binders: the presentation derives exactly the reference steps. Adequacy for premises under
binders, and for premises with compound endpoints, is not covered by these two modules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoreRewrites

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source TypeExpr)
open Mettapedia.GSLT.LanguageDef.BindingSyntax (signatureOf)
open Mettapedia.GSLT.Compilation.ScopedStepInference (Authored Claims stepArity)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn (OrderedRuleSystem)
open Mettapedia.OSLF.Binding (Ctx)

/-! ## Instances of a rule at an ambient object context

`Authored.inferenceAt` reads a rule at a caller's object context by extending its schema
(`ContextualFamily.extendAmbient`): every metavariable also depends on the ambient variables, after its own
parameters. Contextual bodies at the ambient context assign the extended metavariables (`liftBodies`), and at
them the extended schema instantiates to the contextual instance of the original schema
(`instantiate_extendAmbient`). The local variables of a judgment, the binders its premise opens among them, stay
in front of the ambient ones: the opened variables are fresh by construction. -/

section AmbientInstances

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator instantiate_generator
  ambientMetas ambientSignature includeSignature ambientGenerators extendAmbient)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm includeArgs)

variable {S : Signature}

section Casts

variable {V W : Type} {source : V → MetaArity S} {target : W → MetaArity S}

theorem instantiateArgs_castArgsArity (assignment : Assignment source target)
    {arities arities' : List (List S.Srt × S.Srt)} (same : arities = arities') {Γ : Ctx S}
    (arguments : Args (signature S source) arities Γ) :
    ContextualFamily.instantiateArgs assignment (castArgsArity (T := signature S source) same arguments) =
      castArgsArity (T := signature S target) same (ContextualFamily.instantiateArgs assignment arguments) := by
  subst same
  rfl

theorem instantiate_castMetaBody (assignment : Assignment source target)
    {first second : MetaArity (signature S source)}
    (same : first = second) (term : Term (signature S source) first.1 first.2) :
    ContextualFamily.instantiate assignment (castMetaBody (V := signature S source) same term) =
      castMetaBody (V := signature S target) same (ContextualFamily.instantiate assignment term) := by
  subst same
  rfl

theorem instantiate_castContextualMetaBody (assignment : Assignment source target)
    {first second : MetaArity (signature S source)} (same : first = second) {Θ : Ctx S}
    (term : Term (signature S source) (first.1 ++ Θ) first.2) :
    ContextualFamily.instantiate assignment (castContextualMetaBody (V := signature S source) same term) =
      castContextualMetaBody (V := signature S target) same (ContextualFamily.instantiate assignment term) := by
  subst same
  rfl

/-- Contextual instantiation commutes with joining dependency arguments to an ambient environment. -/
theorem instantiate_joinSub (assignment : Assignment source target) {Θ Δ : Ctx S}
    (ambient : Sub (signature S source) Θ Δ) :
    ∀ (dependencies : Ctx S) (arguments : Sub (signature S source) dependencies Δ) (sort : S.Srt)
      (position : Var (dependencies ++ Θ) sort),
      ContextualFamily.instantiate assignment (ContextualAssignment.joinSub arguments ambient sort position) =
        ContextualAssignment.joinSub
          (fun sort position => ContextualFamily.instantiate assignment (arguments sort position))
          (fun sort position => ContextualFamily.instantiate assignment (ambient sort position)) sort position
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: dependencies, arguments, sort, .succ position =>
      instantiate_joinSub assignment ambient dependencies
        (fun sort position => arguments sort (.succ position)) sort position

/-- Joining instantiated dependency arguments is instantiating the joined substitution. -/
theorem joinSub_argsToSub_instantiate (assignment : Assignment source target) {parameters Θ Δ : Ctx S}
    (arguments : Args (signature S source) (parameters.map (fun sort => ([], sort))) Δ)
    (ambient : Sub (signature S source) Θ Δ) :
    (fun sort position => ContextualFamily.instantiate assignment
        (ContextualAssignment.joinSub (argsToSub arguments) ambient sort position)) =
      ContextualAssignment.joinSub (argsToSub (ContextualFamily.instantiateArgs assignment arguments))
        (fun sort position => ContextualFamily.instantiate assignment (ambient sort position)) := by
  have instantiated : (fun sort position => ContextualFamily.instantiate assignment (argsToSub arguments sort position)) =
      argsToSub (ContextualFamily.instantiateArgs assignment arguments) :=
    funext fun sort => funext fun position =>
      (ContextualFamily.argsToSub_instantiateArgs assignment parameters arguments sort position).symm
  funext sort position
  rw [instantiate_joinSub, instantiated]

/-- Weakening does not read the operators of the signature. -/
theorem weakenVar_family (declaration : V → MetaArity S) :
    ∀ (binders : List S.Srt) {Θ : Ctx S} {sort : S.Srt} (position : Var Θ sort),
      weakenVar (S := signature S declaration) binders position = weakenVar (S := S) binders position
  | [], _, _, _ => rfl
  | _ :: binders, _, _, position =>
      congrArg (fun position => Var.succ position) (weakenVar_family declaration binders position)

/-- Prefix injection does not read the operators of the signature. -/
theorem injPrefix_family (declaration : V → MetaArity S) :
    ∀ (binders : List S.Srt) {Θ : Ctx S} {sort : S.Srt} (position : Var binders sort),
      injPrefix (S := signature S declaration) binders (Γ := Θ) position = injPrefix (S := S) binders position
  | [], _, _, position => nomatch position
  | _ :: _, _, _, .zero => rfl
  | _ :: binders, _, _, .succ position =>
      congrArg (fun position => Var.succ position) (injPrefix_family declaration binders position)

theorem castMetaBody_heq {T : Signature} {first second : MetaArity T} (same : first = second)
    (term : Term T first.1 first.2) : HEq (castMetaBody same term) term := by
  subst same
  rfl

theorem castContextualMetaBody_heq {T : Signature} {first second : MetaArity T} (same : first = second)
    {Θ : Ctx T} (term : Term T (first.1 ++ Θ) first.2) : HEq (castContextualMetaBody same term) term := by
  subst same
  rfl

theorem castTermCtx_heq {T : Signature} {Γ Δ : Ctx T} (same : Γ = Δ) {sort : T.Srt} (term : Term T Γ sort) :
    HEq (castTermCtx same term) term := by
  subst same
  rfl

end Casts

section Rigid

variable {V : Type}

/-- **The inclusion of a binding signature into its extension by a declaration family**: every operator keeps
its binding arity. -/
@[reducible] def includeInto (declaration : V → MetaArity S) : SigMor S (signature S declaration) where
  sortMap := fun sort => sort
  opMap := .inl
  carriesArity := fun operator => (mapArities_id (S.arity operator)).symm

theorem include_castTermCtx (declaration : V → MetaArity S) {Γ Δ : Ctx S} (same : Γ = Δ) {sort : S.Srt}
    (term : Term S Γ sort) :
    includeTerm declaration (castTermCtx (T := S) same term) =
      castTermCtx (T := signature S declaration) same (includeTerm declaration term) := by
  subst same
  rfl

theorem includeTerm_heq (declaration : V → MetaArity S) {Γ Δ : Ctx S} {sort : S.Srt} (same : Γ = Δ)
    {term : Term S Γ sort} {term' : Term S Δ sort} (equal : HEq term term') :
    HEq (includeTerm declaration term) (includeTerm declaration term') := by
  subst same
  cases equal
  rfl

mutual
/-- Mapping along the inclusion includes the renamed term. -/
theorem mapTerm_includeInto (declaration : V → MetaArity S) :
    ∀ {Γ Δ : Ctx S} (ν : Ren S Γ Δ) {sort : S.Srt} (term : Term S Γ sort),
      mapTerm (includeInto declaration) ν term = includeTerm declaration (rename ν term)
  | _, _, _, _, .var _ => rfl
  | _, _, ν, _, .op operator arguments => by
      rw [show mapTerm (includeInto declaration) ν (Term.op operator arguments) =
          Term.op (S := signature S declaration) (.inl operator)
            (castArgsArity (T := signature S declaration) ((includeInto declaration).carriesArity operator).symm
              (mapArgs (includeInto declaration) ν arguments)) from rfl,
        mapArgs_includeInto declaration ν arguments, castArgsArity_trans, castArgsArity_self]
      rfl

theorem mapArgs_includeInto (declaration : V → MetaArity S) :
    ∀ {arities : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (ν : Ren S Γ Δ) (arguments : Args S arities Γ),
      mapArgs (includeInto declaration) ν arguments =
        castArgsArity (T := signature S declaration) (mapArities_id arities).symm
          (includeArgs declaration (renameArgs ν arguments))
  | _, _, _, _, .nil => rfl
  | _, _, _, ν, .cons (bs := binders) head tail => by
      rw [show mapArgs (includeInto declaration) ν (Args.cons head tail) =
          Args.cons (mapTerm (includeInto declaration) (liftVarMap (fun sort => sort) ν binders) head)
            (mapArgs (includeInto declaration) ν tail) from rfl,
        mapTerm_congr (includeInto declaration) _ _ (liftVarMap_ident ν binders) head,
        mapTerm_includeInto declaration _ head, rename_castVarCtx, include_castTermCtx,
        mapArgs_includeInto declaration ν tail]
      show _ = castArgsArity (T := signature S declaration) (mapArities_id _).symm
        (Args.cons (includeTerm declaration (rename (liftRen ν binders) head))
          (includeArgs declaration (renameArgs ν tail)))
      exact (castArgsArity_cons (T := signature S declaration) (mapSorts_id binders).symm
        (mapArities_id _).symm _ _).symm
end

/-- Renaming along the lift of the identity under binders is a transport of context. -/
theorem rename_liftVarMap_heq {Θ : Ctx S} (binders : List S.Srt) {sort : S.Srt}
    (term : Term S (binders ++ Θ) sort) :
    HEq (rename (liftVarMap (fun sort : S.Srt => sort) (fun _ (position : Var Θ _) => position) binders) term)
      term := by
  have renamed : rename (liftVarMap (fun sort : S.Srt => sort) (fun _ (position : Var Θ _) => position) binders)
        term =
      castTermCtx (T := S) (congrArg (fun l => l ++ Θ) (mapSorts_id binders).symm)
        (rename (fun _ position => position) term) := by
    rw [← rename_castVarCtx]
    congr 1
    funext sort position
    rw [liftVarMap_ident, liftRen_id]
  rw [renamed, rename_id]
  exact castTermCtx_heq _ term

end Rigid

section Push

variable {V : Type} {Γ : Ctx S} {M : List (MetaArity S)}

mutual
/-- **Assigning the ambient metavariables commutes with contextual instantiation** of a schema over the
original operators: the bodies, the ambient environment and the ordinary substitution are assigned alike. -/
theorem instantiate_contextualInstantiate (declaration : V → MetaArity S)
    (assignment : Assignment (ambientMetas Γ M).get declaration) {Θ : Ctx S}
    (body : ContextualAssignment (ambientSignature Γ M) ((includeSignature S (ambientMetas Γ M)).mapMetas M) Θ)
    (body' : ContextualAssignment (signature S declaration) ((includeInto declaration).mapMetas M) Θ)
    (bodies : ∀ j, body' j = ContextualFamily.instantiate assignment (body j)) :
    ∀ {Ξ Ξ' : Ctx S} (μ : VarMap (fun sort : S.Srt => sort) Ξ Ξ') {Δ : Ctx S}
      (ambient : Sub (ambientSignature Γ M) Θ Δ) (ambient' : Sub (signature S declaration) Θ Δ)
      (ordinary : Sub (ambientSignature Γ M) Ξ' Δ) (ordinary' : Sub (signature S declaration) Ξ' Δ)
      (_ : ∀ sort position,
        ambient' sort position = ContextualFamily.instantiate assignment (ambient sort position))
      (_ : ∀ sort position,
        ordinary' sort position = ContextualFamily.instantiate assignment (ordinary sort position))
      {sort : S.Srt} (term : Term (withMetas S M) Ξ sort),
      ContextualAssignment.instantiate body' ambient' ordinary'
          (mapTerm ((includeInto declaration).withMetas M) μ term) =
        ContextualFamily.instantiate assignment (ContextualAssignment.instantiate body ambient ordinary
          (mapTerm ((includeSignature S (ambientMetas Γ M)).withMetas M) μ term))
  | _, _, μ, _, _, _, _, _, _, sameOrdinary, _, .var position => sameOrdinary _ (μ _ position)
  | _, _, μ, _, ambient, ambient', ordinary, ordinary', sameAmbient, sameOrdinary, _,
      .op (.inl operator) arguments => by
      change Term.op (S := signature S declaration) ((includeInto declaration).opMap operator)
          (ContextualAssignment.instantiateArgs body' ambient' ordinary'
            (castArgsArity (T := withMetas (signature S declaration) ((includeInto declaration).mapMetas M))
              ((includeInto declaration).carriesArity operator).symm
              (mapArgs ((includeInto declaration).withMetas M) μ arguments))) =
        ContextualFamily.instantiate assignment (Term.op (S := ambientSignature Γ M)
          ((includeSignature S (ambientMetas Γ M)).opMap operator)
          (ContextualAssignment.instantiateArgs body ambient ordinary
            (castArgsArity
              (T := withMetas (ambientSignature Γ M) ((includeSignature S (ambientMetas Γ M)).mapMetas M))
              ((includeSignature S (ambientMetas Γ M)).carriesArity operator).symm
              (mapArgs ((includeSignature S (ambientMetas Γ M)).withMetas M) μ arguments))))
      rw [contextualInstantiateArgs_castArity, contextualInstantiateArgs_castArity]
      show _ = Term.op (S := signature S declaration) ((includeInto declaration).opMap operator)
        (ContextualFamily.instantiateArgs assignment _)
      rw [instantiateArgs_castArgsArity,
        instantiateArgs_contextualInstantiateArgs declaration assignment body body' bodies μ ambient ambient'
          ordinary ordinary' sameAmbient sameOrdinary arguments]
  | _, _, μ, _, ambient, ambient', ordinary, ordinary', sameAmbient, sameOrdinary, _,
      .op (.inr (.mk i)) arguments => by
      have flat : ContextualAssignment.instantiateArgs body' ambient' ordinary'
            (mapFlatArgs ((includeInto declaration).withMetas M) μ arguments) =
          ContextualFamily.instantiateArgs assignment (ContextualAssignment.instantiateArgs body ambient ordinary
            (mapFlatArgs ((includeSignature S (ambientMetas Γ M)).withMetas M) μ arguments)) := by
        unfold mapFlatArgs
        rw [contextualInstantiateArgs_castArity, contextualInstantiateArgs_castArity,
          instantiateArgs_castArgsArity,
          instantiateArgs_contextualInstantiateArgs declaration assignment body body' bodies μ ambient ambient'
            ordinary ordinary' sameAmbient sameOrdinary arguments]
      have ambientIs : ambient' = fun sort position =>
          ContextualFamily.instantiate assignment (ambient sort position) :=
        funext fun sort => funext fun position => sameAmbient sort position
      subst ambientIs
      have left := (congrArg (ContextualAssignment.instantiate body'
            (fun sort position => ContextualFamily.instantiate assignment (ambient sort position)) ordinary')
          ((includeInto declaration).withMetas_mapTerm_meta M μ i arguments)).trans
        (contextualInstantiate_castMetaOp body'
          (fun sort position => ContextualFamily.instantiate assignment (ambient sort position)) ordinary'
          ((includeInto declaration).mapMetaIndex i)
          ((includeInto declaration).get_mapMetas i)
          (mapFlatArgs ((includeInto declaration).withMetas M) μ arguments))
      have right := (congrArg (ContextualAssignment.instantiate body ambient ordinary)
          ((includeSignature S (ambientMetas Γ M)).withMetas_mapTerm_meta M μ i arguments)).trans
        (contextualInstantiate_castMetaOp body ambient ordinary
          ((includeSignature S (ambientMetas Γ M)).mapMetaIndex i)
          ((includeSignature S (ambientMetas Γ M)).get_mapMetas i)
          (mapFlatArgs ((includeSignature S (ambientMetas Γ M)).withMetas M) μ arguments))
      rw [left, right]
      refine Eq.trans ?_ (ContextualFamily.instantiate_bind assignment _ _).symm
      congr 1
      · exact (congrArg (fun arguments => ContextualAssignment.joinSub (argsToSub arguments)
          (fun sort position => ContextualFamily.instantiate assignment (ambient sort position))) flat).trans
          (joinSub_argsToSub_instantiate assignment _ ambient).symm
      · exact ((instantiate_castContextualMetaBody assignment _ _).trans
          (congrArg (castContextualMetaBody _) (bodies _).symm)).symm

/-- The argument lists of an operator, with their local binders. -/
theorem instantiateArgs_contextualInstantiateArgs (declaration : V → MetaArity S)
    (assignment : Assignment (ambientMetas Γ M).get declaration) {Θ : Ctx S}
    (body : ContextualAssignment (ambientSignature Γ M) ((includeSignature S (ambientMetas Γ M)).mapMetas M) Θ)
    (body' : ContextualAssignment (signature S declaration) ((includeInto declaration).mapMetas M) Θ)
    (bodies : ∀ j, body' j = ContextualFamily.instantiate assignment (body j)) :
    ∀ {Ξ Ξ' : Ctx S} (μ : VarMap (fun sort : S.Srt => sort) Ξ Ξ') {Δ : Ctx S}
      (ambient : Sub (ambientSignature Γ M) Θ Δ) (ambient' : Sub (signature S declaration) Θ Δ)
      (ordinary : Sub (ambientSignature Γ M) Ξ' Δ) (ordinary' : Sub (signature S declaration) Ξ' Δ)
      (_ : ∀ sort position,
        ambient' sort position = ContextualFamily.instantiate assignment (ambient sort position))
      (_ : ∀ sort position,
        ordinary' sort position = ContextualFamily.instantiate assignment (ordinary sort position))
      {arities : List (List S.Srt × S.Srt)} (arguments : Args (withMetas S M) arities Ξ),
      ContextualAssignment.instantiateArgs body' ambient' ordinary'
          (mapArgs ((includeInto declaration).withMetas M) μ arguments) =
        ContextualFamily.instantiateArgs assignment (ContextualAssignment.instantiateArgs body ambient ordinary
          (mapArgs ((includeSignature S (ambientMetas Γ M)).withMetas M) μ arguments))
  | _, _, _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, μ, _, ambient, ambient', ordinary, ordinary', sameAmbient, sameOrdinary, _,
      .cons (bs := binders) head tail => by
      have ambientIs : ambient' = fun sort position =>
          ContextualFamily.instantiate assignment (ambient sort position) :=
        funext fun sort => funext fun position => sameAmbient sort position
      have ordinaryIs : ordinary' = fun sort position =>
          ContextualFamily.instantiate assignment (ordinary sort position) :=
        funext fun sort => funext fun position => sameOrdinary sort position
      subst ambientIs ordinaryIs
      change Args.cons
          (ContextualAssignment.instantiate body'
            (ContextualAssignment.weakenSub (S := signature S declaration) (binders.map fun sort => sort)
              (fun sort position => ContextualFamily.instantiate assignment (ambient sort position)))
            (liftSub (S := signature S declaration)
              (fun sort position => ContextualFamily.instantiate assignment (ordinary sort position))
              (binders.map fun sort => sort))
            (mapTerm ((includeInto declaration).withMetas M) (liftVarMap (fun sort => sort) μ binders) head))
          (ContextualAssignment.instantiateArgs body'
            (fun sort position => ContextualFamily.instantiate assignment (ambient sort position))
            (fun sort position => ContextualFamily.instantiate assignment (ordinary sort position))
            (mapArgs ((includeInto declaration).withMetas M) μ tail)) =
        Args.cons
          (ContextualFamily.instantiate assignment (ContextualAssignment.instantiate body
            (ContextualAssignment.weakenSub (S := ambientSignature Γ M) (binders.map fun sort => sort) ambient)
            (liftSub (S := ambientSignature Γ M) ordinary (binders.map fun sort => sort))
            (mapTerm ((includeSignature S (ambientMetas Γ M)).withMetas M)
              (liftVarMap (fun sort => sort) μ binders) head)))
          (ContextualFamily.instantiateArgs assignment (ContextualAssignment.instantiateArgs body ambient ordinary
            (mapArgs ((includeSignature S (ambientMetas Γ M)).withMetas M) μ tail)))
      rw [instantiate_contextualInstantiate declaration assignment body body' bodies
          (liftVarMap (fun sort => sort) μ binders)
          (ContextualAssignment.weakenSub (S := ambientSignature Γ M) (binders.map fun sort => sort) ambient)
          (ContextualAssignment.weakenSub (S := signature S declaration) (binders.map fun sort => sort)
            (fun sort position => ContextualFamily.instantiate assignment (ambient sort position)))
          (liftSub (S := ambientSignature Γ M) ordinary (binders.map fun sort => sort))
          (liftSub (S := signature S declaration)
            (fun sort position => ContextualFamily.instantiate assignment (ordinary sort position))
            (binders.map fun sort => sort))
          (fun sort position => by
            simp only [ContextualAssignment.weakenSub, ContextualFamily.instantiate_rename, weakenVar_family])
          (fun sort position =>
            (ContextualFamily.instantiate_liftSub assignment ordinary _ sort position).symm) head,
        instantiateArgs_contextualInstantiateArgs declaration assignment body body' bodies μ ambient _ ordinary _
          (fun _ _ => rfl) (fun _ _ => rfl) tail]
end

end Push

section Lift

variable {V : Type} {Γ : Ctx S} {M : List (MetaArity S)}

/-- The metavariable of the original schema that an ambient metavariable extends. -/
def ambientIndex (j : Fin (ambientMetas Γ M).length) : Fin M.length :=
  ⟨j.val, by simpa only [ambientMetas, List.length_map] using j.isLt⟩

/-- An ambient metavariable depends on its original parameters, then on the ambient context. -/
theorem ambientMetas_get (j : Fin (ambientMetas Γ M).length) :
    (ambientMetas Γ M).get j = ((M.get (ambientIndex j)).1 ++ Γ, (M.get (ambientIndex j)).2) := by
  simp [ambientMetas, ambientIndex, List.get_eq_getElem]

/-- **Contextual bodies at the ambient context assign the ambient metavariables**, into any declaration family. -/
def liftBodies (declaration : V → MetaArity S) (bodies : ContextualAssignment S M Γ) :
    Assignment (ambientMetas Γ M).get declaration :=
  fun j => castMetaBody (V := signature S declaration) (ambientMetas_get j).symm
    (includeTerm declaration (bodies (ambientIndex j)))

/-- The generic ambient assignment, assigned by lifted bodies, is the bodies, carried along the inclusion. -/
theorem instantiate_ambientGenerators (declaration : V → MetaArity S) (bodies : ContextualAssignment S M Γ)
    (j : Fin ((includeSignature S (ambientMetas Γ M)).mapMetas M).length) :
    (includeInto declaration).mapContextualBody (fun _ position => position) bodies j =
      ContextualFamily.instantiate (liftBodies declaration bodies) (ambientGenerators Γ M j) := by
  apply eq_of_heq
  unfold SigMor.mapContextualBody ambientGenerators
  dsimp only
  rw [instantiate_castMetaBody, instantiate_generator]
  unfold liftBodies
  refine (castContextualMetaBody_heq _ _).trans ?_
  refine HEq.trans ?_ ((castMetaBody_heq _ _).trans (castMetaBody_heq _ _)).symm
  rw [mapTerm_includeInto]
  exact includeTerm_heq declaration (congrArg (fun l => l ++ Γ) (mapSorts_id _)) (rename_liftVarMap_heq _ _)

/-- **Instances of an extended schema are contextual instances of the schema.** Assigning the ambient
metavariables by contextual bodies at the ambient context instantiates the extended schema to the contextual
instance of the original one, its local variables in front of the ambient ones. -/
theorem instantiate_extendAmbient (declaration : V → MetaArity S) (bodies : ContextualAssignment S M Γ)
    {Ξ : Ctx S} {sort : S.Srt} (term : Term (withMetas S M) Ξ sort) :
    ContextualFamily.instantiate (liftBodies declaration bodies) (extendAmbient Γ term) =
      includeTerm declaration (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar Ξ position)) (fun _ position => .var (injPrefix Ξ position)) term) := by
  have pushed := instantiate_contextualInstantiate declaration (liftBodies declaration bodies)
    (ambientGenerators Γ M) ((includeInto declaration).mapContextualBody (fun _ position => position) bodies)
    (instantiate_ambientGenerators declaration bodies) (fun _ position => position)
    (fun _ position => .var (weakenVar (S := ambientSignature Γ M) Ξ position))
    (fun _ position => .var (weakenVar (S := S) Ξ position))
    (fun _ position => .var (injPrefix (S := ambientSignature Γ M) (Γ := Γ) Ξ position))
    (fun _ position => .var (injPrefix (S := S) (Γ := Γ) Ξ position))
    (fun _ position => congrArg (fun position => Term.var position) (weakenVar_family _ Ξ position).symm)
    (fun _ position => congrArg (fun position => Term.var position) (injPrefix_family _ Ξ position).symm) term
  have mapped := (includeInto declaration).contextualInstantiate_mapTerm (fun _ position => position) bodies
    (fun _ position => position) (fun _ position => position)
    (fun _ position => .var (weakenVar (S := S) Ξ position))
    (fun _ position => .var (weakenVar (S := S) Ξ position))
    (fun _ position => .var (injPrefix (S := S) (Γ := Γ) Ξ position))
    (fun _ position => .var (injPrefix (S := S) (Γ := Γ) Ξ position))
    (fun _ _ => rfl) (fun _ _ => rfl) term
  exact pushed.symm.trans (mapped.trans ((mapTerm_includeInto declaration _ _).trans (congrArg _ (rename_id _))))

end Lift

end AmbientInstances

/-! ## The instances of a rule read at an ambient context -/

section RuleInstances

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (signature ambientMetas extendAmbient)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm)
open Mettapedia.GSLT.Compilation.ScopedStepInference (claim extendAmbientJudgment premiseOperand)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (toFamily toListSchema list_roundtrip)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaArities)
open Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule (outputTerm)

/-- **An extended claim, at lifted bodies, is the claim between the contextual instances of its endpoints**, at
the claim's local context followed by the ambient one. -/
theorem instantiate_extendAmbientJudgment_claim {S : Signature} {V : Type} {Γ : Ctx S} {M : List (MetaArity S)}
    (declaration : V → MetaArity S) (bodies : ContextualAssignment S M Γ) {Ξ : Ctx S} {sort : S.Srt}
    (source target : Term (signature S M.get) Ξ sort) :
    (extendAmbientJudgment Γ (claim (F := ⟨Fin M.length, M.get⟩) source target)).instantiate
        (liftBodies declaration bodies) =
      claim (F := ⟨V, declaration⟩)
        (includeTerm declaration (ContextualAssignment.instantiate bodies
          (fun _ position => .var (weakenVar Ξ position)) (fun _ position => .var (injPrefix Ξ position))
          (toListSchema source)))
        (includeTerm declaration (ContextualAssignment.instantiate bodies
          (fun _ position => .var (weakenVar Ξ position)) (fun _ position => .var (injPrefix Ξ position))
          (toListSchema target))) := by
  rw [← instantiate_extendAmbient, ← instantiate_extendAmbient]
  rfl

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr} {V : Type}

/-- **The conclusion of a rule read at an ambient context**, at lifted bodies: the claim, at that context,
between the contextual instances of the rule's two sides. -/
theorem conclusionAt_instance (declaration : V → MetaArity (signatureOf language)) (source : Authored language n ty)
    (Γ : Ctx (signatureOf language))
    (bodies : ContextualAssignment (signatureOf language)
      (metaArities (language := language) (language.rewrites.get n) source.left.spec) Γ) :
    (source.inferenceAt Γ).conclusion.instantiate (liftBodies declaration bodies) =
      claim (F := ⟨V, declaration⟩)
        (includeTerm declaration (ContextualAssignment.instantiate bodies
          (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
          source.left.compiled.term))
        (includeTerm declaration (ContextualAssignment.instantiate bodies
          (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
          (outputTerm source.left source.right))) := by
  have instance_ := instantiate_extendAmbientJudgment_claim declaration bodies
    (toFamily source.left.compiled.term) (toFamily (outputTerm source.left source.right))
  rw [list_roundtrip, list_roundtrip] at instance_
  exact instance_

/-- The premises of a rule read at an ambient context are its premises, each extended by that context. -/
theorem premisesAt_eq (source : Authored language n ty) (Γ : Ctx (signatureOf language)) :
    (source.inferenceAt Γ).premises =
      List.ofFn (fun k => extendAmbientJudgment Γ ((source.premises k).toClaim source.left)) := by
  simp only [Authored.inferenceAt, Authored.inference, List.map_ofFn]
  rfl

/-- **A premise of a rule read at an ambient context**, at lifted bodies: the claim between the contextual
instances of its endpoints at the premise's binders followed by the ambient context. The binders the premise
opens are the innermost variables; the ambient ones are weakened past them. -/
theorem premiseAt_instance (declaration : V → MetaArity (signatureOf language)) (source : Authored language n ty)
    (Γ : Ctx (signatureOf language))
    (bodies : ContextualAssignment (signatureOf language)
      (metaArities (language := language) (language.rewrites.get n) source.left.spec) Γ)
    (k : Fin (language.rewrites.get n).premises.length) :
    (extendAmbientJudgment Γ ((source.premises k).toClaim source.left)).instantiate (liftBodies declaration bodies) =
      claim (F := ⟨V, declaration⟩)
        (includeTerm declaration (ContextualAssignment.instantiate bodies
          (fun _ position => .var (weakenVar (S := signatureOf language) (source.premises k).step.binders position))
          (fun _ position => .var (injPrefix (S := signatureOf language) (source.premises k).step.binders (Γ := Γ)
            position))
          (toListSchema (premiseOperand source.left (source.premises k).found (by decide)
            (source.premises k).source))))
        (includeTerm declaration (ContextualAssignment.instantiate bodies
          (fun _ position => .var (weakenVar (S := signatureOf language) (source.premises k).step.binders position))
          (fun _ position => .var (injPrefix (S := signatureOf language) (source.premises k).step.binders (Γ := Γ)
            position))
          (toListSchema (premiseOperand source.left (source.premises k).found (by decide)
            (source.premises k).target)))) :=
  instantiate_extendAmbientJudgment_claim declaration bodies _ _

end RuleInstances

/-! ## Object terms as terms over no metavariables -/

section ObjectFrame

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm includeArgs)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (Bodies toFamily toFamilyArgs)
open Mettapedia.GSLT.Compilation.ScopedStepInference (claim)

variable {S : Signature}

/-- The declarations of object syntax: none. -/
abbrev noMetas (S : Signature) : Empty → MetaArity S := fun name => name.elim

/-- **The frame of object syntax**: no metavariables. -/
abbrev objectFrame (S : Signature) : Frame S := ⟨Empty, noMetas S⟩

mutual
/-- A term over no metavariables is an object term. -/
def strip : {Γ : Ctx S} → {sort : S.Srt} →
    Term (ContextualFamily.signature S (noMetas S)) Γ sort → Term S Γ sort
  | _, _, .var position => .var position
  | _, _, .op (.inl operator) arguments => .op operator (stripArgs arguments)
  | _, _, .op (.inr operator) _ => operator.key.elim

/-- The arguments of a term over no metavariables are object arguments. -/
def stripArgs : {arities : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args (ContextualFamily.signature S (noMetas S)) arities Γ → Args S arities Γ
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (strip head) (stripArgs tail)
end

mutual
theorem include_strip : ∀ {Γ : Ctx S} {sort : S.Srt}
    (term : Term (ContextualFamily.signature S (noMetas S)) Γ sort),
    includeTerm (noMetas S) (strip term) = term
  | _, _, .var _ => rfl
  | _, _, .op (.inl operator) arguments =>
      congrArg (Term.op (S := ContextualFamily.signature S (noMetas S)) (.inl operator))
        (includeArgs_stripArgs arguments)
  | _, _, .op (.inr operator) _ => operator.key.elim

theorem includeArgs_stripArgs : ∀ {arities : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    (arguments : Args (ContextualFamily.signature S (noMetas S)) arities Γ),
    includeArgs (noMetas S) (stripArgs arguments) = arguments
  | _, _, .nil => rfl
  | _, _, .cons head tail => congrArg₂ Args.cons (include_strip head) (includeArgs_stripArgs tail)
end

mutual
theorem strip_include : ∀ {Γ : Ctx S} {sort : S.Srt} (term : Term S Γ sort),
    strip (includeTerm (noMetas S) term) = term
  | _, _, .var _ => rfl
  | _, _, .op operator arguments => congrArg (Term.op operator) (stripArgs_includeArgs arguments)

theorem stripArgs_includeArgs : ∀ {arities : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    (arguments : Args S arities Γ), stripArgs (includeArgs (noMetas S) arguments) = arguments
  | _, _, .nil => rfl
  | _, _, .cons head tail => congrArg₂ Args.cons (strip_include head) (stripArgs_includeArgs tail)
end

/-- Object terms embed injectively. -/
theorem includeTerm_injective {Γ : Ctx S} {sort : S.Srt} :
    Function.Injective (includeTerm (noMetas S) (Γ := Γ) (sort := sort)) := fun first second same => by
  rw [← strip_include first, ← strip_include second, same]

variable {W : Type} (target : W → MetaArity S) {M : List (MetaArity S)}

/-- The arguments of an occurrence, embedded, read as the embedded substitution. -/
theorem argsToSub_includeArgs : ∀ {parameters : Ctx S} {Γ : Ctx S}
    (arguments : Args S (parameters.map (fun sort => ([], sort))) Γ),
    argsToSub (includeArgs target arguments) =
      fun sort position => includeTerm target (argsToSub arguments sort position)
  | [], _, .nil => by
      funext sort position
      exact nomatch position
  | _ :: _, _, .cons head tail => by
      funext sort position
      cases position with
      | zero => rfl
      | succ position => exact congrFun (congrFun (argsToSub_includeArgs tail) sort) position

mutual
/-- **Instantiating a schema by embedded object bodies embeds its object instance.** -/
theorem instantiate_includeBodies (σ : Bodies S M) : ∀ {Γ : Ctx S} {sort : S.Srt}
    (term : Term (withMetas S M) Γ sort),
    ContextualFamily.instantiate (fun identity => includeTerm target (σ identity)) (toFamily term) =
      includeTerm target (Mettapedia.OSLF.Binding.instantiate σ term)
  | _, _, .var _ => rfl
  | _, _, .op (.inl operator) arguments =>
      congrArg (Term.op (S := ContextualFamily.signature S target) (.inl operator))
        (instantiateArgs_includeBodies σ arguments)
  | _, _, .op (.inr (.mk identity)) arguments => by
      change bind (argsToSub (ContextualFamily.instantiateArgs
          (fun identity => includeTerm target (σ identity)) (toFamilyArgs arguments)))
          (includeTerm target (σ identity)) =
        includeTerm target (bind (argsToSub (Mettapedia.OSLF.Binding.instantiateArgs σ arguments)) (σ identity))
      rw [instantiateArgs_includeBodies σ arguments, argsToSub_includeArgs, ContextualFamily.Rigid.include_bind]

theorem instantiateArgs_includeBodies (σ : Bodies S M) : ∀ {arities : List (List S.Srt × S.Srt)}
    {Γ : Ctx S} (arguments : Args (withMetas S M) arities Γ),
    ContextualFamily.instantiateArgs (fun identity => includeTerm target (σ identity)) (toFamilyArgs arguments) =
      includeArgs target (Mettapedia.OSLF.Binding.instantiateArgs σ arguments)
  | _, _, .nil => rfl
  | _, _, .cons head tail =>
      congrArg₂ Args.cons (instantiate_includeBodies σ head) (instantiateArgs_includeBodies σ tail)
end

/-- Two claims are equal exactly when their endpoints are. -/
theorem claim_injective {F : Frame S} {Γ : Ctx S} {sort : S.Srt}
    {source target source' target' : Term (ContextualFamily.signature S F.arity) Γ sort}
    (same : claim (F := F) source target = claim (F := F) source' target') :
    source = source' ∧ target = target' := by
  cases same
  exact ⟨rfl, rfl⟩

end ObjectFrame

/-! ## At the empty ambient context, rule instances are closed instances -/

section ClosedInstances

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (signature ambientMetas)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm)
open Mettapedia.GSLT.Compilation.ScopedStepInference (claim extendAmbientJudgment)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (Bodies toListSchema family_roundtrip)

variable {S : Signature}

/-- Placing a local context in front of the empty ambient context is a cast. -/
theorem injPrefix_nil : ∀ (binders : Ctx S) {sort : S.Srt} (position : Var binders sort),
    injPrefix (Γ := []) binders position = castVarCtx (List.append_nil binders).symm position
  | [], _, position => nomatch position
  | _ :: binders, _, .zero => (castVarCtx_zero (List.append_nil binders).symm).symm
  | _ :: binders, _, .succ position => by
      show Var.succ (injPrefix (Γ := []) binders position) = _
      rw [injPrefix_nil binders position]
      exact (castVarCtx_succ (List.append_nil binders).symm position).symm

/-- Renaming a term along that placement is the same cast. -/
theorem rename_injPrefix_nil {binders : Ctx S} {sort : S.Srt} (term : Term S binders sort) :
    rename (fun _ position => injPrefix (Γ := []) binders position) term =
      castTermCtx (List.append_nil binders).symm term :=
  (congrArg (fun map => rename map term)
    (funext fun _ => funext fun position => injPrefix_nil binders position)).trans
    ((rename_castVarCtx (List.append_nil binders).symm (fun _ position => position) term).trans
      (congrArg _ (rename_id term)))

/-- A claim between two terms cast to an equal context is the claim between the terms. -/
theorem claim_castTermCtx {F : Frame S} {Ξ Δ : Ctx S} (same : Ξ = Δ) {sort : S.Srt}
    (source target : Term (signature S F.arity) Ξ sort) :
    claim (F := F) (castTermCtx (T := signature S F.arity) same source)
        (castTermCtx (T := signature S F.arity) same target) =
      claim (F := F) source target := by
  subst same
  rfl

/-- **At the empty ambient context, an extended judgment at lifted closed bodies is the judgment at those
bodies.** A rule read at the empty context has exactly the instances of the closed rule. -/
theorem extendAmbientJudgment_nil_instance {V : Type} {M : List (MetaArity S)} (declaration : V → MetaArity S)
    (σ : Bodies S M) (judgment : Claims S ⟨Fin M.length, M.get⟩) :
    (extendAmbientJudgment [] judgment).instantiate (liftBodies declaration (ContextualAssignment.ofClosed σ [])) =
      judgment.instantiate (G := ⟨V, declaration⟩) (fun identity => includeTerm declaration (σ identity)) := by
  obtain ⟨sort, Ξ, arguments⟩ := judgment
  change Args (signature S M.get) [([], sort), ([], sort)] Ξ at arguments
  cases arguments with
  | cons source rest =>
      cases rest with
      | cons target rest =>
          cases rest
          have side : ∀ term : Term (signature S M.get) Ξ sort,
              includeTerm declaration (ContextualAssignment.instantiate (ContextualAssignment.ofClosed σ [])
                  (fun _ position => .var (weakenVar Ξ position)) (fun _ position => .var (injPrefix Ξ position))
                  (toListSchema term)) =
                castTermCtx (T := signature S declaration) (List.append_nil Ξ).symm
                  (ContextualFamily.instantiate (fun identity => includeTerm declaration (σ identity)) term) := by
            intro term
            rw [ContextualAssignment.instantiate_ofClosed, bind_var_eq_rename, rename_injPrefix_nil,
              include_castTermCtx]
            congr 1
            rw [← instantiate_includeBodies declaration σ (toListSchema term), family_roundtrip]
          exact (instantiate_extendAmbientJudgment_claim (Ξ := Ξ) declaration (ContextualAssignment.ofClosed σ [])
            source target).trans ((congrArg₂ (claim (F := ⟨V, declaration⟩)) (side source) (side target)).trans
              (claim_castTermCtx (List.append_nil Ξ).symm _ _))

/-- **Object assignments of the ambient metavariables are lifted contextual bodies**, at every ambient context. -/
theorem liftBodies_surjective_at {Γ : Ctx S} {M : List (MetaArity S)}
    (assignment : ContextualFamily.Assignment (ambientMetas Γ M).get (noMetas S)) :
    ∃ bodies : ContextualAssignment S M Γ, liftBodies (noMetas S) bodies = assignment := by
  refine ⟨fun i => strip (castMetaBody (V := signature S (noMetas S))
    (ambientMetas_get (Γ := Γ) (M := M) ⟨i.val, by simp [ambientMetas]⟩)
    (assignment ⟨i.val, by simp [ambientMetas]⟩)), funext fun j => ?_⟩
  apply eq_of_heq
  unfold liftBodies
  exact (castMetaBody_heq _ _).trans ((heq_of_eq (include_strip _)).trans (castMetaBody_heq _ _))

/-- **Object assignments of the ambient metavariables at the empty context are lifted closed bodies.** -/
theorem liftBodies_surjective {M : List (MetaArity S)}
    (assignment : ContextualFamily.Assignment (ambientMetas [] M).get (noMetas S)) :
    ∃ σ : Bodies S M, liftBodies (noMetas S) (ContextualAssignment.ofClosed σ []) = assignment := by
  have arity : ∀ i : Fin M.length, (ambientMetas [] M).get ⟨i.val, by simp [ambientMetas]⟩ = M.get i := by
    intro i
    simp [ambientMetas, List.get_eq_getElem]
  refine ⟨fun i => strip (castMetaBody (V := signature S (noMetas S)) (arity i)
    (assignment ⟨i.val, by simp [ambientMetas]⟩)), funext fun j => ?_⟩
  apply eq_of_heq
  unfold liftBodies
  refine (castMetaBody_heq _ _).trans ?_
  show HEq (includeTerm (noMetas S) (rename (fun _ position => injPrefix (Γ := []) _ position) _)) _
  rw [rename_injPrefix_nil]
  refine (includeTerm_heq (noMetas S) (List.append_nil _) (castTermCtx_heq _ _)).trans ?_
  show HEq (includeTerm (noMetas S) (strip _)) _
  rw [include_strip]
  exact castMetaBody_heq _ _

end ClosedInstances

/-- A rewrite rule of the core that reads at a result type. -/
abbrev ReadRule (language : LanguageDef.Source) : Type :=
  {rule : Fin language.rewrites.length × TypeExpr // (Authored.read language rule.1 rule.2).isSome}

/-- **The core's rewrite rules as a presentation**: one site per rule and result type that reads and per ambient
object context, holding the rule's scoped-step inference read at that context. A premise under binders is a
judgment at the binders followed by the ambient context, derived by the rules read there. -/
def presentation (language : LanguageDef.Source) : Presentation (stepArity (S := signatureOf language)) where
  Site := ReadRule language × Ctx (signatureOf language)
  rule site := ((Authored.read language site.1.1.1 site.1.1.2).get site.1.2).inferenceAt site.2

/-! ## Derivations at ambient contexts, and closed derivations -/

section Derivations

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm)
open Mettapedia.GSLT.Compilation.ScopedStepInference (ruleFrame extendAmbientJudgment)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (Bodies)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaArities)

variable {language : LanguageDef.Source}

/-- **A claim is concluded only by rules read at its context**, at contextual bodies there: it is the instance of
such a rule's extended conclusion, and the instances of its extended premises hold. -/
theorem holds_cases {judgment : Claims (signatureOf language) (objectFrame (signatureOf language))}
    (holds : (presentation language).Holds judgment) :
    ∃ (site : ReadRule language)
      (bodies : ContextualAssignment (signatureOf language) (metaArities (language := language)
        (language.rewrites.get site.1.1) ((Authored.read language site.1.1 site.1.2).get site.2).left.spec)
        judgment.context),
      (extendAmbientJudgment judgment.context ((Authored.read language site.1.1 site.1.2).get site.2).conclusion
          ).instantiate (G := objectFrame (signatureOf language))
          (liftBodies (noMetas (signatureOf language)) bodies) = judgment ∧
        ∀ premise ∈ ((Authored.read language site.1.1 site.1.2).get site.2).inference.premises,
          (presentation language).Holds ((extendAmbientJudgment judgment.context premise).instantiate
            (G := objectFrame (signatureOf language)) (liftBodies (noMetas (signatureOf language)) bodies)) := by
  cases holds with
  | rule site assignment premisesHold =>
      obtain ⟨read, Γ⟩ := site
      obtain ⟨bodies, rfl⟩ := liftBodies_surjective_at assignment
      refine ⟨read, bodies, rfl, fun premise inside => ?_⟩
      have member : extendAmbientJudgment Γ premise ∈ ((presentation language).rule (read, Γ)).premises :=
        List.mem_map.mpr ⟨premise, inside, rfl⟩
      exact premisesHold _ member

/-- **A rule's instance at object bodies holds when its premises' instances hold.** -/
theorem holds_closed (site : ReadRule language)
    (assignment : Assignment (ruleFrame ((Authored.read language site.1.1 site.1.2).get site.2).left).arity
      (noMetas (signatureOf language)))
    (premises : ∀ premise ∈ ((Authored.read language site.1.1 site.1.2).get site.2).inference.premises,
      (presentation language).Holds (premise.instantiate (G := objectFrame (signatureOf language)) assignment)) :
    (presentation language).Holds
      (((Authored.read language site.1.1 site.1.2).get site.2).inference.conclusion.instantiate
        (G := objectFrame (signatureOf language)) assignment) := by
  obtain ⟨σ, rfl⟩ : ∃ σ : Bodies (signatureOf language) (metaArities (language := language)
      (language.rewrites.get site.1.1) ((Authored.read language site.1.1 site.1.2).get site.2).left.spec),
      (fun identity => includeTerm (noMetas (signatureOf language)) (σ identity)) = assignment :=
    ⟨fun identity => strip (assignment identity), funext fun identity => include_strip (assignment identity)⟩
  have bridge := extendAmbientJudgment_nil_instance (noMetas (signatureOf language)) σ
  have holds := Presentation.Holds.rule (G := presentation language) (B := objectFrame (signatureOf language))
    (site, []) (liftBodies (noMetas (signatureOf language)) (ContextualAssignment.ofClosed σ []))
    (fun premise member => by
      obtain ⟨premise, inside, rfl⟩ := List.mem_map.mp member
      exact (congrArg (fun judgment => (presentation language).Holds judgment) (bridge premise)).mpr
        (premises premise inside))
  exact (congrArg (fun judgment => (presentation language).Holds judgment)
    (bridge ((Authored.read language site.1.1 site.1.2).get site.2).conclusion)).mp holds

/-- **Induction over derivations of closed claims**: a property of the judgments without free variables holds of
every such judgment derived when each rule's instance at object bodies has it once the instances of the rule's
premises without free variables have it. -/
theorem holds_closed_induction
    {motive : Claims (signatureOf language) (objectFrame (signatureOf language)) → Prop}
    (rule : ∀ (site : ReadRule language)
      (assignment : Assignment (ruleFrame ((Authored.read language site.1.1 site.1.2).get site.2).left).arity
        (noMetas (signatureOf language))),
      (∀ premise ∈ ((Authored.read language site.1.1 site.1.2).get site.2).inference.premises,
        (presentation language).Holds (premise.instantiate (G := objectFrame (signatureOf language)) assignment) ∧
          (premise.context = [] →
            motive (premise.instantiate (G := objectFrame (signatureOf language)) assignment))) →
      motive (((Authored.read language site.1.1 site.1.2).get site.2).inference.conclusion.instantiate
        (G := objectFrame (signatureOf language)) assignment))
    {judgment : Claims (signatureOf language) (objectFrame (signatureOf language))}
    (holds : (presentation language).Holds judgment) (closed : judgment.context = []) : motive judgment := by
  revert closed
  induction holds with
  | rule site assignment premisesHold ih =>
      intro closed
      obtain ⟨read, Γ⟩ := site
      obtain rfl : Γ = [] := closed
      obtain ⟨σ, rfl⟩ := liftBodies_surjective assignment
      have bridge := extendAmbientJudgment_nil_instance (noMetas (signatureOf language)) σ
      refine (congrArg motive (bridge ((Authored.read language read.1.1 read.1.2).get read.2).conclusion)).mpr
        (rule read (fun identity => includeTerm (noMetas (signatureOf language)) (σ identity))
          fun premise inside => ?_)
      have member : extendAmbientJudgment [] premise ∈ ((presentation language).rule (read, [])).premises :=
        List.mem_map.mpr ⟨premise, inside, rfl⟩
      exact ⟨(congrArg (fun judgment => (presentation language).Holds judgment) (bridge premise)).mp
          (premisesHold _ member),
        fun empty => (congrArg motive (bridge premise)).mp (ih _ member ((List.append_nil _).trans empty))⟩

end Derivations

variable (language : LanguageDef.Source) {B : Frame (signatureOf language)}

/-- Claims are their own requests; the answer is that they hold. -/
def label (claim : Claims (signatureOf language) B) (_ : Unit) : Claims (signatureOf language) B := claim

theorem label_surjective (claim : Claims (signatureOf language) B) :
    ∃ (request : Claims (signatureOf language) B) (answer : Unit), label language request answer = claim :=
  ⟨claim, (), rfl⟩

/-- **The transform step of the compiled core answers exactly the least closure of its rules' instances.** -/
theorem transform_iff_holds (claim : Claims (signatureOf language) B) :
    ((presentation language).firings (label language)).calls.leastModel claim () ↔
      (presentation language).Holds claim :=
  (presentation language).transform_iff_holds (label language) (label_surjective language) claim ()

/-- **One transform rule per read rule and ambient context**, at its own site, reading back to the rule's
inference at that context. -/
theorem one_to_one :
    (presentation language).compile.Site = (ReadRule language × Ctx (signatureOf language)) ∧
      ∀ site : ReadRule language × Ctx (signatureOf language),
        Presentation.readBack ((presentation language).compile.rule site) =
          some (((Authored.read language site.1.1.1 site.1.1.2).get site.1.2).inferenceAt site.2) :=
  (presentation language).compile_one_to_one

/-- **Derivations correspond, call trace by call trace**, between the transform step and the inferences. -/
theorem traces (claim : Claims (signatureOf language) B)
    (path : OrderedRuleSystem.Trace (Claims (signatureOf language) B) Unit
      (ReadRule language × Ctx (signatureOf language))) :
    (∃ proof : ((presentation language).firings (label language)).Derivation claim (),
        OrderedRuleSystem.Derivation.trace _ proof = path) ↔
      ∃ proof : ((presentation language).inferences (label language)).Derivation claim (),
        OrderedRuleSystem.Derivation.trace _ proof = path :=
  (presentation language).derivation_trace_iff (label language) claim () path

#print axioms instantiate_extendAmbient
#print axioms conclusionAt_instance
#print axioms premiseAt_instance
#print axioms extendAmbientJudgment_nil_instance
#print axioms liftBodies_surjective_at
#print axioms liftBodies_surjective
#print axioms holds_cases
#print axioms holds_closed
#print axioms holds_closed_induction
#print axioms transform_iff_holds
#print axioms one_to_one
#print axioms traces

end Mettapedia.GSLT.Compilation.Correctness.CoreRewrites
