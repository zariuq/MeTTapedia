module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeEquivalence
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationLink
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessHosted

/-! Qualification of the manifest-driven public receiver. Its own type
schemas are allocated even when a submitted proof never mentions them. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestReplay
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeInference HOLNativeCompleteness Compiler
open HOLNativeHosted (World)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeSessionCompleteness (fresh_session program_projects)

private theorem typeRows (a : Author v g) (f : SourceTypes v g.ops ts) :
    ∃ ids h, (emitTypes v ts).run g = some (ids,h) ∧ Author v h ∧ Growth g h := by
  induction ts generalizing g with
  | nil => exact ⟨[],g,rfl,a,.refl _⟩
  | cons t ts ih =>
    cases f with | cons hd tl =>
      obtain ⟨i,m,head,auth,growth,_⟩ := author_type a hd
      obtain ⟨ids,h,rest,final,more⟩ := ih auth (growth.graph.ops ▸ tl)
      change emitType v t g = some (i,m) at head
      change emitTypes v ts m = some (ids,h) at rest
      exact ⟨i::ids,h,by simp [emitTypes,StateT.run,bind,StateT.bind,pure,StateT.pure,head,rest],final,growth.trans more⟩

private theorem boolean_later (e : Extends g h) (ok : isBoolean g i = true) : isBoolean h i = true := by
  unfold isBoolean at ok ⊢
  split at ok <;> try contradiction
  rename_i ty row
  split at ok <;> try contradiction
  rename_i op read
  simp [e.terms row,e.types read,←e.ops] at ok ⊢
  exact ok

theorem prepared {m : Manifest} (domain : SourceDomain m.vocabulary m.grants claim cert ops)
    {policy : AxiomPolicy} [DecidablePred policy] (accepted : (ProofSystem.checker policy).check claim cert = true)
    (opNames : m.vocabulary.operators.toList.Pairwise fun a b => a.same b = false)
    (constNames : m.vocabulary.constants.toList.Pairwise fun a b => a.same b = false)
    (schemas : SourceTypes m.vocabulary ops (m.constants.toList.map Prod.snd)) :
    ∃ (reg : HOLNativeSignature.Registry) (img : AuthoredImage m.vocabulary m.grants claim cert),
      m.prepare claim cert = some (⟨reg,img.linked.image.graph,img.linked.image.grants⟩,img.linked.image) := by
  obtain ⟨x,built⟩ := compile_complete domain accepted
  let old := x.linked.image
  have roles := x.author.roles
  have same : m.vocabulary.builtins = some old.graph.ops := by
    simp [Vocabulary.builtins,roles.fn,roles.boolean,roles.equality,old]
  obtain ⟨ids,h,added,auth,grew⟩ := typeRows x.author (Option.some.inj (domain.vocabulary.symm.trans same) ▸ schemas)
  let img : Image := {old with graph := h}
  have transferred := x.linked.rows.imp (fun _ _ row =>
    (⟨row.operation.grow grew,row.parents,row.origin⟩ : RowLink m.vocabulary h m.grants old.grants _ _))
  let linked : Link.Checked m.vocabulary m.grants cert :=
    ⟨img,auth.roles,auth.healthy,auth.keys,transferred,x.linked.root⟩
  have grantsOK : img.grants.all (isBoolean h) = true := Array.all_eq_true.mpr (fun i inside =>
    boolean_later grew.graph (Array.all_eq_true.mp x.grantRows i inside))
  let made : AuthoredImage m.vocabulary m.grants claim cert :=
    ⟨linked,auth,x.emitted.imp (fun _ _ row => row.later grew),x.expectation.later grew.graph,
      x.grantsLength,grantsOK,x.grantMeaning.later grew.graph⟩
  refine ⟨⟨m.operators.map Prod.snd,ids.toArray⟩,made,?_⟩
  simp [Manifest.prepare,opNames,constNames,guard,built,added,old,linked,img,made]

/-- Every public route issues the independently checked claim from its declared
manifest; the strict checks cover every row and the root. -/
theorem three_receivers {m : Manifest} (domain : SourceDomain m.vocabulary m.grants claim cert ops)
    {policy : AxiomPolicy} [DecidablePred policy] (accepted : (ProofSystem.checker policy).check claim cert = true)
    (opNames : m.vocabulary.operators.toList.Pairwise fun a b => a.same b = false)
    (constNames : m.vocabulary.constants.toList.Pairwise fun a b => a.same b = false)
    (schemas : SourceTypes m.vocabulary ops (m.constants.toList.map Prod.snd)) :
    ∃ w img, m.prepare claim cert = some (w,img) ∧
      (HOLNativeHosted.licensedGraph w.registry w.initial = true →
      ∃ out p, (∀ route, fixedReplay route m claim cert = some out) ∧
        view out img.root = some p ∧ Exact m.vocabulary out.graph m.grants p claim ∧ identityOf out = img.events.map Event.code) := by
  obtain ⟨reg,x,prep⟩ := prepared domain accepted opNames constNames schemas
  let img := x.linked.image
  let w : World := ⟨reg,img.graph,img.grants⟩
  refine ⟨w,img,prep,?_⟩
  intro license
  obtain ⟨summaries,initial⟩ := Option.isSome_iff_exists.mp x.author.admitted
  have coldStart := ((admitSyntax_iff ..).mp initial).1
  have authority := HOLNativePrimitiveLicensing.registered_history_of_licensedGraph (w := w)
    (⟨img.graph,#[],#[]⟩ : State) (img.events.map Event.code) coldStart license
  obtain ⟨s,out,p,start,dag,fl,fr,cold,read,meaning,ids,em⟩ :=
    HOLNativeDemandFormation.linked_triangle x.linked reg x.grantsLength.ge license x.author.admitted x.grantRows accepted authority
  obtain ⟨init,st,store,_⟩ := fresh_session w license x.author.admitted x.grantRows
  cases Option.some.inj (st.symm.trans start)
  have raw := program_projects dag
  rw [store] at raw
  obtain ⟨all,root⟩ := x.guards domain.grants accepted raw
  refine ⟨out.store,p,?_,read,meaning,ids⟩
  intro route
  have ready : m.prepare claim cert = some (w,img) := prep
  have d : (img.events.map Event.code).foldlM (fun (t : HOLNativeHosted.Session w) i => t.dag i) s = some out := dag
  have f : (Link.flatTape 0 (img.events.map Event.code)).foldlM (fun (t : HOLNativeHosted.Session w) i =>
    t.flat ((img.events.map Event.code).map Instruction.rule).toArray i) s = some out := fl
  have k : ((img.events.map Event.code).flatMap frameBlock).foldlM (fun (t : HOLNativeHosted.Session w) c => t.frame c)
    s = some out := fr
  simp only [List.map_map] at f
  cases route <;> simp [fixedReplay,ready,HOLNativeHosted.start,st,d,f,k,em,all,root,guard,img]


#print axioms three_receivers
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestReplay
