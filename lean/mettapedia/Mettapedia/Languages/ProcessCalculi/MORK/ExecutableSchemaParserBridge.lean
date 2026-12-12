module

public import Mettapedia.Languages.ProcessCalculi.MORK.ExecutableSchemaLineageSafety

/-!
# Syntax-to-schema executable authority

The strict MM2 directive parser preserves the executable-schema discipline of
the rule-scoped scheduler.  This is the syntax-to-execution seam: a parsed
sink cannot introduce an executable shell whose authored syntax was not
already structurally authorized.

Both the syntactic Boolean schema check (`executableSchemaTemplateSafe`) and
the semantic lineage authorization predicate (`ExecutableSchemaAtomAuthorized`)
are hereditary on expression subterms, so their preservation across strict
sink, sink-list, and template parsing follows from one syntax-directed
hereditary inversion principle.

## References

- G. D. Plotkin, *A Structural Approach to Operational Semantics*,
  Journal of Logic and Algebraic Programming 60–61 (2004), 17–139
  (syntax-directed rule inversion).
- B. C. Pierce, *Types and Programming Languages*, MIT Press (2002),
  Ch. 8–9 (preservation of safety invariants across elaboration and reduction).
- L. G. Meredith and M. Radestock, *A Reflective Higher-Order Calculus*,
  ENTCS 141(5) (2005), 49–67 (reflective executable process shells).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.Conformance.Computable

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.WQComputable

/-- A structurally safe syntax list certifies each of its members. -/
theorem executableSchemaTemplatesSafe_mem
    (schemas : List RawExecFact) {atoms : List Atom} {atom : Atom}
    (safe : executableSchemaTemplatesSafe schemas atoms = true)
    (member : atom ∈ atoms) :
    executableSchemaTemplateSafe schemas atom = true := by
  induction atoms with
  | nil => simp at member
  | cons head tail ih =>
      have parts : executableSchemaTemplateSafe schemas head = true ∧
          executableSchemaTemplatesSafe schemas tail = true := by
        simpa [executableSchemaTemplatesSafe, Bool.and_eq_true] using safe
      rcases List.mem_cons.mp member with rfl | member
      · exact parts.1
      · exact ih parts.2 member

/-! ### Hereditary Subterm Preservation Across Strict Parsing -/

private abbrev SinkBodyProp (P : Atom → Prop) : Sink → Prop
  | .add atom | .head _ atom | .tail _ atom => P atom
  | .remove _ => True

private theorem executableSchemaTemplateSafe_child
    (schemas : List RawExecFact) {children : List Atom} {atom : Atom}
    (safe : executableSchemaTemplateSafe schemas (.expression children) = true)
    (member : atom ∈ children) :
    executableSchemaTemplateSafe schemas atom = true := by
  apply executableSchemaTemplatesSafe_mem schemas _ member
  unfold executableSchemaTemplateSafe at safe
  cases children with
  | nil => simp at member
  | cons head tail =>
      cases head with
      | var _ => simp at safe
      | grounded _ | expression _ => exact safe
      | symbol name =>
          dsimp only at safe
          split at safe
          · cases h : extractRawExecFact (.expression (.symbol name :: tail)) with
            | none => simpa [h] using safe
            | some raw =>
                simp only [h, Bool.and_eq_true] at safe
                exact safe.2
          · exact safe

private theorem parseExtremaSink_body_prop {P : Atom → Prop}
    (isHead : Bool) (count body : Atom) {sink : Sink}
    (parsed : parseExtremaSink isHead count body = some sink)
    (hBody : P body) :
    SinkBodyProp P sink := by
  have hEq := parseExtremaSink_atom_eq_body isHead count body sink parsed
  cases sink with
  | remove _ => trivial
  | add _ | head _ _ | tail _ _ =>
      simp only [Sink.atom] at hEq
      rwa [hEq]

private theorem parseSupportedSink_hereditary {P : Atom → Prop}
    (hChild : ∀ {children a}, P (.expression children) → a ∈ children → P a)
    {source : Atom} {sink : Sink}
    (parsed : parseSupportedSink source = some sink)
    (hSource : P source) :
    SinkBodyProp P sink := by
  unfold parseSupportedSink at parsed
  split at parsed
  · injection parsed with h; subst sink
    exact hChild hSource (by simp)
  · injection parsed with h; subst sink
    trivial
  · exact parseExtremaSink_body_prop true _ _ parsed (hChild hSource (by simp))
  · exact parseExtremaSink_body_prop false _ _ parsed (hChild hSource (by simp))
  · contradiction

private theorem parseSupportedSinkList_hereditary {P : Atom → Prop}
    (hChild : ∀ {children a}, P (.expression children) → a ∈ children → P a) :
    ∀ {sources : List Atom} {sinks : List Sink},
      parseSupportedSinkList sources = some sinks →
      (∀ a ∈ sources, P a) →
      ∀ sink ∈ sinks, SinkBodyProp P sink
  | [], sinks, parsed, _, sink, member => by
      simp [parseSupportedSinkList] at parsed
      subst sinks
      simp at member
  | source :: sources, sinks, parsed, hAll, sink, member => by
      rcases Option.bind_eq_some_iff.mp parsed with ⟨first, hFirst, hRestBind⟩
      rcases Option.bind_eq_some_iff.mp hRestBind with ⟨rest, hRest, hPure⟩
      injection hPure with hEq
      subst sinks
      rcases List.mem_cons.mp member with rfl | member
      · exact parseSupportedSink_hereditary hChild hFirst (hAll source (by simp))
      · exact parseSupportedSinkList_hereditary hChild hRest
          (fun a ha => hAll a (List.mem_cons_of_mem _ ha)) sink member

private theorem parseSupportedTemplate_hereditary {P : Atom → Prop}
    (hChild : ∀ {children a}, P (.expression children) → a ∈ children → P a)
    {source : Atom} {template : Template}
    (parsed : parseSupportedTemplate source = some template)
    (hSource : P source) :
    ∀ sink ∈ template.sinks, SinkBodyProp P sink := by
  unfold parseSupportedTemplate at parsed
  split at parsed
  · injection parsed with h; subst template
    intro sink member
    rcases List.mem_map.mp member with ⟨atom, atomMember, rfl⟩
    exact hChild hSource (List.mem_cons_of_mem _ atomMember)
  · rcases Option.bind_eq_some_iff.mp parsed with ⟨sinks, hSinks, hPure⟩
    injection hPure with hEq
    subst template
    exact parseSupportedSinkList_hereditary hChild hSinks
      (fun a ha => hChild hSource (List.mem_cons_of_mem _ ha))
  · contradiction

private theorem sink_schemaSafe_of_bodyProp
    (schemas : List RawExecFact) {sink : Sink}
    (h : SinkBodyProp (fun a => executableSchemaTemplateSafe schemas a = true) sink) :
    executableSchemaSafeSink schemas sink = true := by
  cases sink with
  | remove _ => rfl
  | add _ | head _ _ | tail _ _ => exact h

private theorem decodeSupportedSourceExec_inv
    {raw : RawExecFact} {directive : SourceExecFact}
    (decoded : decodeSupportedSourceExec raw = some directive) :
    ∃ tmpl, parseSupportedTemplate raw.templateExpr = some tmpl ∧
      directive.rule.tmpl = tmpl ∧ directive.atom = raw.atom := by
  rcases Option.bind_eq_some_iff.mp decoded with ⟨_, _, hRest⟩
  rcases Option.bind_eq_some_iff.mp hRest with ⟨tmpl, hTmpl, hPure⟩
  injection hPure with hEq
  subst directive
  exact ⟨tmpl, hTmpl, rfl, rfl⟩

private theorem extractSupportedSourceExecFact_inv
    {atom : Atom} {directive : SourceExecFact}
    (decoded : extractSupportedSourceExecFact atom = some directive) :
    ∃ raw, extractRawExecFact atom = some raw ∧
      decodeSupportedSourceExec raw = some directive :=
  Option.bind_eq_some_iff.mp decoded

/-! ### Syntactic Schema-Safety Preservation -/

/-- A strict parsed sink preserves the structural executable-schema check on
its authored syntax. -/
theorem parseSupportedSink_schemaSafe
    (schemas : List RawExecFact) {source : Atom} {sink : Sink}
    (parsed : parseSupportedSink source = some sink)
    (safe : executableSchemaTemplateSafe schemas source = true) :
    executableSchemaSafeSink schemas sink = true :=
  sink_schemaSafe_of_bodyProp schemas <|
    parseSupportedSink_hereditary (executableSchemaTemplateSafe_child schemas) parsed safe

/-- The strict list parser preserves schema safety for every decoded sink. -/
theorem parseSupportedSinkList_schemaSafe
    (schemas : List RawExecFact) :
    ∀ {sources : List Atom} {sinks : List Sink},
      parseSupportedSinkList sources = some sinks →
      executableSchemaTemplatesSafe schemas sources = true →
      sinks.all (executableSchemaSafeSink schemas) = true :=
  fun parsed safe =>
    List.all_eq_true.mpr fun _ hMem =>
      sink_schemaSafe_of_bodyProp schemas <|
        parseSupportedSinkList_hereditary (executableSchemaTemplateSafe_child schemas)
          parsed (fun _ ha => executableSchemaTemplatesSafe_mem schemas safe ha) _ hMem

/-- Strict template parsing preserves the schema safety of every sink that the
rule-scoped engine can materialize. -/
theorem parseSupportedTemplate_schemaSafe
    (schemas : List RawExecFact) {source : Atom} {template : Template}
    (parsed : parseSupportedTemplate source = some template)
    (safe : executableSchemaTemplateSafe schemas source = true) :
    ExecutableSchemaSafeTemplate schemas template :=
  List.all_eq_true.mpr fun _ hMem =>
    sink_schemaSafe_of_bodyProp schemas <|
      parseSupportedTemplate_hereditary (executableSchemaTemplateSafe_child schemas)
        parsed safe _ hMem

/-- Decoding a supported directive carries syntax-proved schema safety into the
structured rule consumed by rule-scoped execution. -/
theorem decodeSupportedSourceExec_schemaSafe
    (schemas : List RawExecFact) {raw : RawExecFact}
    {directive : SourceExecFact}
    (decoded : decodeSupportedSourceExec raw = some directive)
    (safe : executableSchemaTemplateSafe schemas raw.templateExpr = true) :
    ExecutableSchemaSafeTemplate schemas directive.rule.tmpl := by
  rcases decodeSupportedSourceExec_inv decoded with ⟨_, hTmpl, hEq, _⟩
  rw [hEq]
  exact parseSupportedTemplate_schemaSafe schemas hTmpl safe

/-! ### Semantic Lineage-Authorization Preservation -/

/-- Strict sink parsing preserves semantic schema lineage for each
support-producing body. -/
theorem parseSupportedSink_lineageAuthorized
    (schemas : List RawExecFact) {source : Atom} {sink : Sink}
    (parsed : parseSupportedSink source = some sink)
    (authorized : ExecutableSchemaAtomAuthorized schemas source) :
    match sink with
    | .add atom | .head _ atom | .tail _ atom =>
        ExecutableSchemaAtomAuthorized schemas atom
    | .remove _ => True := by
  have h := parseSupportedSink_hereditary
    (fun h ha => executableSchemaAtomAuthorized_hereditary schemas _ h _ ha)
    parsed authorized
  cases sink <;> exact h

/-- The strict sink-list parser preserves lineage authorization for every
decoded sink. -/
theorem parseSupportedSinkList_lineageAuthorized
    (schemas : List RawExecFact) :
    ∀ {sources : List Atom} {sinks : List Sink},
      parseSupportedSinkList sources = some sinks →
      ExecutableSchemaAtomsAuthorized schemas sources →
      ∀ sink ∈ sinks,
        match sink with
        | .add atom | .head _ atom | .tail _ atom =>
            ExecutableSchemaAtomAuthorized schemas atom
        | .remove _ => True :=
  fun parsed authorized =>
    parseSupportedSinkList_hereditary
      (fun h ha => executableSchemaAtomAuthorized_hereditary schemas _ h _ ha)
      parsed (fun _ ha => executableSchemaAtomsAuthorized_mem schemas authorized ha)

/-- Strict template parsing carries semantic schema lineage from syntax into
the structured rule consumed by rule-scoped execution. -/
theorem parseSupportedTemplate_lineageAuthorized
    (schemas : List RawExecFact) {source : Atom} {template : Template}
    (parsed : parseSupportedTemplate source = some template)
    (authorized : ExecutableSchemaAtomAuthorized schemas source) :
    ExecutableSchemaAuthorizedTemplate schemas template :=
  parseSupportedTemplate_hereditary
    (fun h ha => executableSchemaAtomAuthorized_hereditary schemas _ h _ ha)
    parsed authorized

/-- Decoding a supported directive transfers lineage authorization of its
template syntax into the parsed scheduler template. -/
theorem decodeSupportedSourceExec_lineageAuthorized
    (schemas : List RawExecFact) {raw : RawExecFact}
    {directive : SourceExecFact}
    (decoded : decodeSupportedSourceExec raw = some directive)
    (templateAuthorized :
      ExecutableSchemaAtomAuthorized schemas raw.templateExpr) :
    ExecutableSchemaAuthorizedTemplate schemas directive.rule.tmpl := by
  rcases decodeSupportedSourceExec_inv decoded with ⟨_, hTmpl, hEq, _⟩
  rw [hEq]
  exact parseSupportedTemplate_lineageAuthorized schemas hTmpl templateAuthorized

private theorem decodeSupportedSourceExec_atom_eq_raw
    {raw : RawExecFact} {directive : SourceExecFact}
    (decoded : decodeSupportedSourceExec raw = some directive) :
    directive.atom = raw.atom := by
  rcases decodeSupportedSourceExec_inv decoded with ⟨_, _, _, hEq⟩
  exact hEq

/-- Strict supported-directive decoding preserves the exact atom selected by
the scheduler shell. -/
theorem extractSupportedSourceExecFact_atom_eq
    {atom : Atom} {directive : SourceExecFact}
    (decoded : extractSupportedSourceExecFact atom = some directive) :
    directive.atom = atom := by
  rcases extractSupportedSourceExecFact_inv decoded with ⟨raw, hRaw, hDec⟩
  exact (decodeSupportedSourceExec_atom_eq_raw hDec).trans
    (extractRawExecFact_atom_eq hRaw)

/-- A strictly decoded scheduler directive inherits lineage authorization from
its exact executable syntax shell. -/
theorem extractSupportedSourceExecFact_lineageAuthorized
    (schemas : List RawExecFact) {atom : Atom} {directive : SourceExecFact}
    (decoded : extractSupportedSourceExecFact atom = some directive)
    (authorized : ExecutableSchemaAtomAuthorized schemas atom) :
    ExecutableSchemaAuthorizedTemplate schemas directive.rule.tmpl := by
  rcases extractSupportedSourceExecFact_inv decoded with ⟨_, hRaw, hDec⟩
  exact decodeSupportedSourceExec_lineageAuthorized schemas hDec
    (executableSchemaAtomAuthorized_rawTemplate schemas hRaw authorized)

/-! ### Rule-Scoped Queue Preservation -/

/-- Parsing and scheduling compose at the executable-authority boundary: a
strictly decoded, lineage-authorized shell cannot introduce an unauthorized
executable subtree in one rule-scoped firing. -/
theorem cFireRuleScopedSourceExecFact_lineageAuthorized_of_extract
    (schemas : List RawExecFact) (space : List Atom) (atom : Atom)
    (directive : SourceExecFact)
    (decoded : extractSupportedSourceExecFact atom = some directive)
    (spaceWithin : AtomsWithin (ExecutableSchemaAtomAuthorized schemas) space)
    (atomAuthorized : ExecutableSchemaAtomAuthorized schemas atom) :
    AtomsWithin (ExecutableSchemaAtomAuthorized schemas)
      (cFireRuleScopedSourceExecFact space directive) :=
  cFireRuleScopedSourceExecFact_lineageAuthorized schemas space directive
    spaceWithin
    (by rwa [extractSupportedSourceExecFact_atom_eq decoded])
    (extractSupportedSourceExecFact_lineageAuthorized schemas decoded atomAuthorized)

/-- Every strict scheduler candidate inherits both the selected atom's
lineage and its parsed-template authorization from a member of the live
support. -/
theorem cSupportedSourceExecFacts_lineageAuthorized
    (schemas : List RawExecFact) (space : List Atom)
    (spaceWithin : AtomsWithin (ExecutableSchemaAtomAuthorized schemas) space)
    {directive : SourceExecFact}
    (member : directive ∈ cSupportedSourceExecFacts space) :
    ExecutableSchemaAtomAuthorized schemas directive.atom ∧
      ExecutableSchemaAuthorizedTemplate schemas directive.rule.tmpl := by
  rcases List.mem_filterMap.mp member with ⟨atom, atomMember, decoded⟩
  have atomAuthorized := spaceWithin atom atomMember
  exact ⟨by rwa [extractSupportedSourceExecFact_atom_eq decoded],
    extractSupportedSourceExecFact_lineageAuthorized schemas decoded atomAuthorized⟩

/-- One actual rule-scoped queue transition preserves finite executable
schema lineage under either unsupported-directive policy.  The consuming
policy either fires a strictly decoded directive or removes an unsupported
shell; neither case can mint executable authority. -/
theorem cRuleScopedSourceWorkQueueStep_lineageAuthorized
    (schemas : List RawExecFact) (policy : UnsupportedExecPolicy)
    (space next : List Atom)
    (spaceWithin : AtomsWithin (ExecutableSchemaAtomAuthorized schemas) space)
    (moved : cRuleScopedSourceWorkQueueStep policy space = some next) :
    AtomsWithin (ExecutableSchemaAtomAuthorized schemas) next := by
  unfold cRuleScopedSourceWorkQueueStep at moved
  cases policy with
  | leaveInert =>
      cases selected : selectNextScheduled (cSupportedSourceExecFacts space) with
      | none => simp [selected] at moved
      | some directive =>
          simp only [selected, Option.some.injEq] at moved
          subst next
          have ⟨hAtom, hTmpl⟩ :=
            cSupportedSourceExecFacts_lineageAuthorized schemas space spaceWithin
              (selectNextScheduled_mem selected)
          exact cFireRuleScopedSourceExecFact_lineageAuthorized schemas space
            directive spaceWithin hAtom hTmpl
  | consume =>
      cases selected : selectNextScheduled (cRawExecFacts space) with
      | none => simp [selected] at moved
      | some raw =>
          rcases List.mem_filterMap.mp (selectNextScheduled_mem selected) with
            ⟨atom, atomMember, rawExtract⟩
          have atomAuthorized := spaceWithin atom atomMember
          cases decoded : decodeSupportedSourceExec raw with
          | none =>
              simp only [selected,
                cConsumeRuleScopedRawExecFact_unsupported space raw decoded,
                Option.some.injEq] at moved
              subst next
              exact morkEraseSupport_atomsWithin
                (ExecutableSchemaAtomAuthorized schemas) space raw.atom spaceWithin
          | some directive =>
              simp only [selected,
                cConsumeRuleScopedRawExecFact_supported space raw directive decoded,
                Option.some.injEq] at moved
              subst next
              exact cFireRuleScopedSourceExecFact_lineageAuthorized schemas space
                directive spaceWithin
                (by rwa [decodeSupportedSourceExec_atom_eq_raw decoded,
                  extractRawExecFact_atom_eq rawExtract])
                (decodeSupportedSourceExec_lineageAuthorized schemas decoded
                  (executableSchemaAtomAuthorized_rawTemplate schemas rawExtract
                    atomAuthorized))

/-- Exact-fuel rule-scoped execution preserves finite executable-schema
lineage at every reachable state. -/
theorem cRuleScopedSourceWorkQueueRunN_lineageAuthorized
    (schemas : List RawExecFact) (policy : UnsupportedExecPolicy) :
    ∀ (fuel : Nat) (space : List Atom),
      AtomsWithin (ExecutableSchemaAtomAuthorized schemas) space →
      AtomsWithin (ExecutableSchemaAtomAuthorized schemas)
        (cRuleScopedSourceWorkQueueRunN policy fuel space).1
  | 0, space, spaceWithin => by
      simpa [cRuleScopedSourceWorkQueueRunN] using spaceWithin
  | fuel + 1, space, spaceWithin => by
      simp only [cRuleScopedSourceWorkQueueRunN]
      cases moved : cRuleScopedSourceWorkQueueStep policy space with
      | none => simpa [moved] using spaceWithin
      | some next =>
          simpa [moved] using
            cRuleScopedSourceWorkQueueRunN_lineageAuthorized schemas policy fuel next
              (cRuleScopedSourceWorkQueueStep_lineageAuthorized schemas policy
                space next spaceWithin moved)

section AxiomAudit

#print axioms parseSupportedSink_schemaSafe
#print axioms executableSchemaTemplatesSafe_mem
#print axioms parseSupportedSinkList_schemaSafe
#print axioms parseSupportedTemplate_schemaSafe
#print axioms decodeSupportedSourceExec_schemaSafe
#print axioms parseSupportedSink_lineageAuthorized
#print axioms parseSupportedSinkList_lineageAuthorized
#print axioms parseSupportedTemplate_lineageAuthorized
#print axioms decodeSupportedSourceExec_lineageAuthorized
#print axioms extractSupportedSourceExecFact_atom_eq
#print axioms extractSupportedSourceExecFact_lineageAuthorized
#print axioms cFireRuleScopedSourceExecFact_lineageAuthorized_of_extract
#print axioms cSupportedSourceExecFacts_lineageAuthorized
#print axioms cRuleScopedSourceWorkQueueStep_lineageAuthorized
#print axioms cRuleScopedSourceWorkQueueRunN_lineageAuthorized

end AxiomAudit

end Mettapedia.Languages.ProcessCalculi.MORK.Conformance.Computable
