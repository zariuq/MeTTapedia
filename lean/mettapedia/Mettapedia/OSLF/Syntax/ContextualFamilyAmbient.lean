module

public import Mettapedia.OSLF.Syntax.ContextualFamily
public import Mettapedia.OSLF.Syntax.SignatureMorphismMetas

/-!
# Ambient extension of contextual schemata

Extending a schema by the caller's object context adjoins that context
to each metavariable's parameter telescope. The generic assignment
interprets the extended schema through the existing contextual
substitution and the inclusion of the original binding signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualFamily

variable {S : Signature}

/-- A schema at a caller context keeps the explicit dependencies of
each unknown and also has access to the caller's variables. -/
abbrev ambientMetas (ambient : Ctx S) (metas : List (MetaArity S)) : List (MetaArity S) :=
  metas.map (fun arity => (arity.1 ++ ambient, arity.2))

/-- The extension of a binding signature by contextual declarations. -/
abbrev ambientSignature (ambient : Ctx S) (metas : List (MetaArity S)) : Signature :=
  signature S (ambientMetas ambient metas).get

/-- Include the original operators into a signature with metavariables. -/
@[reducible] def includeSignature (S : Signature) (metas : List (MetaArity S)) : SigMor S (signature S metas.get) where
  sortMap := fun s => s
  opMap := .inl
  carriesArity := fun op => (mapArities_id (S.arity op)).symm

/-- The generic ambient assignment sends each original metavariable to
its generator with the caller telescope adjoined to its parameters. -/
def ambientGenerators (ambient : Ctx S) (metas : List (MetaArity S)) :
    ContextualAssignment (ambientSignature ambient metas)
      ((includeSignature S (ambientMetas ambient metas)).mapMetas metas) ambient := by
  let incl := includeSignature S (ambientMetas ambient metas)
  intro i
  let old := incl.unmapMetaIndex i
  let fresh : Fin (ambientMetas ambient metas).length := Fin.cast (by simp [ambientMetas]) old
  have mapped : incl.mapMetaIndex old = i := Fin.ext rfl
  have atOld : (incl.mapMetas metas).get i = metas.get old := by
    rw [← mapped, incl.get_mapMetas]
    simp [mapArity, incl]
  have atFresh : (ambientMetas ambient metas).get fresh =
      ((metas.get old).1 ++ ambient, (metas.get old).2) := by
    simp [fresh, ambientMetas, List.get_eq_getElem]
  exact castMetaBody (V := ambientSignature ambient metas) (atFresh.trans (congrArg (fun a => (a.1 ++ ambient, a.2)) atOld.symm))
    (generator (ambientMetas ambient metas).get fresh)

/-- Interpret a schema in an extended object context by using the existing
ambient contextual substitution at its generic metavariable assignment. -/
def extendAmbient (ambient : Ctx S) {metas : List (MetaArity S)} {localContext : Ctx S}
    {sort : S.Srt} (term : Term (withMetas S metas) localContext sort) :
    Term (ambientSignature ambient metas) (localContext ++ ambient) sort :=
  let incl := includeSignature S (ambientMetas ambient metas)
  ContextualAssignment.instantiate (ambientGenerators ambient metas)
    (fun _ x => .var (weakenVar (S := ambientSignature ambient metas) localContext x))
    (fun _ x => .var (injPrefix (S := ambientSignature ambient metas) (Γ := ambient) localContext x))
    (mapTerm (incl.withMetas metas) (fun _ x => x) term)

@[simp] theorem extendAmbient_var (ambient : Ctx S) {metas : List (MetaArity S)}
    {localContext : Ctx S} {sort : S.Srt} (position : Var localContext sort) :
    extendAmbient ambient (.var (S := withMetas S metas) position) =
      .var (injPrefix (S := ambientSignature ambient metas) (Γ := ambient) localContext position) := rfl

/-- Extend all the arguments of a judgment by one common ambient context.
Each argument keeps its own declared binders. -/
def extendAmbientArgs (ambient : Ctx S) {metas : List (MetaArity S)} {localContext : Ctx S}
    {arity : List (Ctx S × S.Srt)} (args : Args (withMetas S metas) arity localContext) :
    Args (ambientSignature ambient metas) arity (localContext ++ ambient) :=
  let incl := includeSignature S (ambientMetas ambient metas)
  castArgsArity (T := ambientSignature ambient metas) (mapArities_id arity)
    (ContextualAssignment.instantiateArgs (ambientGenerators ambient metas)
      (fun _ x => .var (weakenVar (S := ambientSignature ambient metas) localContext x))
      (fun _ x => .var (injPrefix (S := ambientSignature ambient metas) (Γ := ambient) localContext x))
      (mapArgs (incl.withMetas metas) (fun _ x => x) args))

/-- Renaming a schema's local variables does not rename its caller's
parameters. Extension commutes with the resulting joint substitution. -/
theorem extendAmbient_rename (ambient : Ctx S) {metas : List (MetaArity S)}
    {source target : Ctx S} {sort : S.Srt} (rho : Ren S source target)
    (term : Term (withMetas S metas) source sort) :
    extendAmbient ambient (rename rho term) =
      bind (ContextualAssignment.joinSub
        (fun s v => Term.var (S := ambientSignature ambient metas)
          (injPrefix (S := ambientSignature ambient metas) (Γ := ambient) target (rho s v)))
        (fun _ x => .var (weakenVar (S := ambientSignature ambient metas) target x)))
        (extendAmbient ambient term) := by
  let incl := (includeSignature S (ambientMetas ambient metas)).withMetas metas
  unfold extendAmbient
  dsimp only
  rw [mapTerm_rename incl (fun _ x => x) rho term, ← rename_mapTerm incl (fun _ x => x) rho term,
    ContextualAssignment.instantiate_rename, ContextualAssignment.bind_instantiate]
  simp only [bind]
  let locals : Sub (ambientSignature ambient metas) source (target ++ ambient) :=
    fun s v => .var (injPrefix (S := ambientSignature ambient metas) target (rho s v))
  let caller : Sub (ambientSignature ambient metas) ambient (target ++ ambient) :=
    fun _ v => .var (weakenVar (S := ambientSignature ambient metas) target v)
  congr 1
  · funext sort position
    exact (ContextualAssignment.joinSub_ambient (S := ambientSignature ambient metas)
      source locals caller sort position).symm
  · funext sort position
    exact (ContextualAssignment.joinSub_prefix (S := ambientSignature ambient metas)
      source locals caller sort position).symm

#print axioms extendAmbient_rename

end Mettapedia.OSLF.Binding.ContextualFamily
