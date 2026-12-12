module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeOrdinaryCompleteness
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessObservations

/-! # Exact ordinary INST from already issued source operands

Resident source witnesses provide the lexical and type identities for each
constructed maplet and theorem operand. Only the root-reachable constructors
need a readable source vocabulary; a complete cold replay is unnecessary.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Ordinary
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeInference SourceSubstitution Compiler

inductive SourceMaplets (v : Vocabulary) (g : Graph) : Maplets → List TermMaplet → Prop where
  | nil : SourceMaplets v g [] []
  | cons {r k n t replacement es entries}
      (value : Address v g r replacement.canonical)
      (key : Address v g k (CanonicalTerm.free ⟨n,t⟩))
      (rest : SourceMaplets v g es entries) :
      SourceMaplets v g ((r,k)::es) ((replacement,SourceTerm.var n t)::entries)

theorem SourceMaplets.later (maps : SourceMaplets v g es entries) (growth : Extends g out) :
    SourceMaplets v out es entries := by
  induction maps with
  | nil => exact .nil
  | cons val key _ ih => exact .cons (val.elim fun r => ⟨r.later growth⟩) (key.elim fun r => ⟨r.later growth⟩) ih

private theorem free_record {x : SourceVar} (h : Healthy g) (r : Resident v g i (.free x)) :
    g.terms[i]? = some ⟨.free x.name r.typeId,r.typeId,0⟩ := by
  have source : Reads v g [] i (.free x) := r.source
  cases source with
  | free atKey atType =>
    have same := atType.unique h.canonical r.typed
    have key : r.closed.key = .free x.name r.typeId := by
      simpa [keyAt?,r.closed.row,same] using atKey
    exact r.closed.row.trans (by rw [key])

theorem SourceMaplets.valid (maps : SourceMaplets v g es entries) (h : Healthy g)
    (admitted : TermMapletsAdmissible entries) : validTermMap g es = true := by
  induction maps with
  | nil => rfl
  | @cons r k n t replacement es entries value key rest ih =>
    obtain ⟨rv⟩ := value; obtain ⟨rk⟩ := key
    have same : replacement.ty = t := admitted _ List.mem_cons_self
    have rvType : TypeAt v g rv.typeId replacement.ty := rv.typed
    have rkType : TypeAt v g rk.typeId t := rk.typed
    have type : rv.typeId = rk.typeId := (show TypeAt v g rv.typeId t from same ▸ rvType).unique h.canonical rkType
    have tail := ih (fun e he => admitted e (List.mem_cons_of_mem _ he))
    exact Bool.and_eq_true_iff.mpr ⟨by simp [free_record h rk,rv.closed.row,type],tail⟩

private def Agrees (v : Vocabulary) (g : Graph) : Option Id → Option CheckedSourceTerm → Prop
  | none,none => True
  | some i,some term => Address v g i term.canonical
  | _,_ => False

private theorem lookup_reads (maps : SourceMaplets v g es entries) (h : Healthy g)
    (n : Name) (ty : TypeAt v g t sourceType) :
    Agrees v g (firstTerm g es n t) (termReplacement entries ⟨n,sourceType⟩) := by
  induction maps with
  | nil => trivial
  | @cons r k name t0 value es entries replacement key rest ih =>
    obtain ⟨rk⟩ := key
    have atKey := free_record h rk
    have candidate : TypeAt v g rk.typeId t0 := rk.typed
    by_cases same : name = n ∧ rk.typeId = t
    · obtain ⟨rfl,sameId⟩ := same
      have types := (show TypeAt v g t t0 from sameId ▸ candidate).value ty
      simp [firstTerm,termReplacement,atKey,guard,sameId,types,Agrees]
      exact replacement
    · have diff : ¬ (⟨name,t0⟩ : SourceVar) = ⟨n,sourceType⟩ := by
        intro eq
        have type : t0 = sourceType := congrArg Var.ty eq
        exact same ⟨congrArg Var.name eq,candidate.unique h.canonical (type.symm ▸ ty)⟩
      simpa [firstTerm,termReplacement,atKey,guard,same,diff] using ih

private theorem Reads_weaken (w : Reads v g ctx i t) (tail : List Id) : Reads v g (ctx ++ tail) i t := by
  induction w with
  | const f k ty => exact .const f k ty
  | free k ty => exact .free k ty
  | bound read key => exact .bound (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]; exact read) key
  | app key _ _ f a => exact .app key f a
  | abs key ty _ body => exact .abs key ty body

private abbrev Action (v : Vocabulary) (g : Graph) (entries : List TermMaplet) (out : Graph) (i j : Id) :=
  ∀ ctx term, Reads v g ctx i term → Reads v out ctx j ((termSubstitution entries).applyDB term)

private theorem algebra (healthy : Healthy g) (maps : SourceMaplets v g es entries) :
    OrdinaryMorphism.Algebra g es (Action v g entries) where
  later old ext ctx term src := (old ctx term src).later ext
  const before after ext ctx term src := by
    cases src <;> simp_all [termSubstitution]
    exact .const (by assumption) after ((by assumption : TypeAt _ _ _ _).later ext)
  bound before after ctx term src := by
    cases src <;> simp_all
    exact .bound (by assumption) after
  app before after fn arg ctx term src := by
    cases src <;> simp_all
    exact .app after (fn _ _ (by assumption)) (arg _ _ (by assumption))
  lam before after body ext ctx term src := by
    cases src <;> simp_all [termSubstitution]
    exact .abs after ((by assumption : TypeAt _ _ _ _).later ext) (body _ _ (by assumption))
  free ext before ctx term src := by
    cases src <;> simp_all only [Option.some.injEq,reduceCtorEq,TermKey.free.injEq]
    rename_i typ varRead
    obtain ⟨rfl,rfl⟩ := before
    rename_i id keyTy x
    cases x with
    | mk xName xTy =>
      have agreement := lookup_reads maps healthy xName typ
      rw [TermInstantiation.free_action]
      cases atG : firstTerm g es xName keyTy <;> cases atS : termReplacement entries ⟨xName,xTy⟩ <;>
        simp [atG,atS,Agrees] at agreement ⊢
      · exact .free (ext.key varRead) (typ.later ext)
      · obtain ⟨r⟩ := agreement
        exact (Reads_weaken r.source ctx).later ext

/-- All children of a readable occurrence are themselves readable at their
actual lexical context. This includes shared syntax underneath a binder. -/
private abbrev Readable (v : Vocabulary) (g : Graph) (i : Id) :=
  ∃ (ctx : List Id) (t : DBTerm), Reads v g ctx i t

private theorem readable_children (h : Readable v g i) (member : j ∈ termChildren g i) : Readable v g j := by
  obtain ⟨ctx,t,read⟩ := h
  cases read with
  | const f r ty | free r ty | bound _ r =>
    obtain ⟨n,atN,eq⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨k,rt,sz⟩ := n; simp at eq; subst k
    simp [termChildren,atN] at member
  | app r f x =>
    obtain ⟨n,atN,eq⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨k,rt,sz⟩ := n; simp at eq; subst k
    rcases (by simpa [termChildren,atN] using member : _ ∨ _) with rfl | rfl
    · exact ⟨_,_,f⟩
    · exact ⟨_,_,x⟩
  | abs r _ body =>
    obtain ⟨n,atN,eq⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨k,rt,sz⟩ := n; simp at eq; subst k
    simp [termChildren,atN] at member
    subst j; exact ⟨_,_,body⟩

private theorem readable_domain (input : Readable v g i) (atRow : g.terms[i]? = some node)
    (key : node.key = .lam dom body) : dom < g.types.size := by
  obtain ⟨ctx,t,w⟩ := input
  cases w <;> simp_all [keyAt?]
  exact TypeAt.live (by assumption)

private theorem source_actions (healthy : Healthy g) (maps : SourceMaplets v g es entries)
    (ran : substituteTerms g es roots = some (out,result)) :
    List.Forall₂ (Action v g entries out) roots result := by
  apply (OrdinaryMorphism.transfer (algebra healthy maps) _ (show substitute false g es roots = _ from ran)).2
  rintro rfl; cases maps
  exact fun _ ctx t here => by simpa [TermInstantiation.identity_action] using here

private theorem address_image (e : Extends g out) (σ : TypeCorrectTermSubstitution)
    (raw : σ.raw = termSubstitution entries) (stamp : SameStamp g out i j)
    (act : Action v g entries out i j) (term : Address v g i t) : Address v out j (σ.apply t) := by
  obtain ⟨r⟩ := term
  obtain ⟨old,new,seen,atTarget,ty,depth⟩ := stamp
  have eq := Option.some.inj (seen.symm.trans r.closed.row)
  subst old
  obtain ⟨k,annotation,need⟩ := new
  change annotation = r.typeId at ty; subst annotation
  change need = 0 at depth; subst need
  have sameType : (σ.apply t).ty = t.ty := by simp [TypeCorrectTermSubstitution.apply,TermSubst.applyChecked,raw,termSubstitution]
  refine ⟨⟨r.typeId,⟨k,atTarget⟩,sameType.symm ▸ (r.typed.later e),?_⟩⟩
  change Reads v out [] j (σ.raw.applyDB t.term)
  rw [raw]; exact act [] _ r.source

private theorem map_pairs (e : Extends g out) (σ : TypeCorrectTermSubstitution)
    (raw : σ.raw = termSubstitution entries) (stamps : List.Forall₂ (SameStamp g out) xs ys)
    (acts : List.Forall₂ (Action v g entries out) xs ys) :
    List.Forall₂ (fun i j => ∀ t, Address v g i t → Address v out j (σ.apply t)) xs ys := by
  induction stamps with
  | nil => constructor
  | cons h _ ih =>
    cases acts with
    | cons act rest => exact .cons (fun _ x => address_image e σ raw h act x) (ih rest)

private theorem paired {R : Id → Id → Prop} (rows : List.Forall₂ R xs ys) :
    (∀ i ∈ xs, ∃ j ∈ ys, R i j) ∧ (∀ j ∈ ys, ∃ i ∈ xs, R i j) := by
  induction rows with
  | nil => simp
  | cons head _ ih =>
    constructor
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨_,List.mem_cons_self,head⟩
      · obtain ⟨j,hj,rel⟩ := ih.1 i old; exact ⟨j,List.mem_cons_of_mem _ hj,rel⟩
    · intro j mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨_,List.mem_cons_self,head⟩
      · obtain ⟨i,hi,rel⟩ := ih.2 j old; exact ⟨i,List.mem_cons_of_mem _ hi,rel⟩

private theorem hypothesis_image {v g out xs ys hs} {σ : TypeCorrectTermSubstitution}
    (rows : List.Forall₂ (fun i j => ∀ t, Address v g i t → Address v out j (σ.apply t)) xs ys)
    (source : Correspond (Address v g) xs hs) : Correspond (Address v out) ys (σ.applyHypotheses hs) := by
  obtain ⟨left,right⟩ := paired rows
  constructor
  · intro j hj
    obtain ⟨i,hi,act⟩ := right j hj
    obtain ⟨t,th,read⟩ := source.1 i hi
    exact ⟨σ.apply t,Finset.mem_image.mpr ⟨t,th,rfl⟩,act t read⟩
  · intro result member
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨i,hi,loc⟩ := source.2 t ht
    obtain ⟨j,hj,act⟩ := left i hi
    exact ⟨j,hj,act t loc⟩

/-- Construct the ordinary native INST occurrence from a successful source
rule and previously resident operands. Exact physical hypotheses, result,
and manifest-indexed axiom provenance remain composable in the new graph. -/
theorem exact_inst_complete (ops : BindingOps) (allowed : Array Id) (h : Healthy g)
    (maps : SourceMaplets v g es entries) (proof : Exact v g manifest p premise)
    (source : (InferenceRequest.inst entries premise).check = some th) :
    ∃ out result, fireWith ops allowed g (.inst es) [p] = some (out,result) ∧
      Healthy out ∧ Extends g out ∧ Exact v out manifest result th := by
  obtain ⟨σ,accepted,finish⟩ := Option.bind_eq_some_iff.mp source
  have admissible := (admitTermSubstitution_isSome_iff entries).mp (by simp [accepted])
  have raw := admittedTermSubstitution_raw accepted
  have outEq : substituteTheorem σ premise = th := Option.some.inj finish
  subst th
  have present : ∀ i ∈ p.conclusion :: p.hypotheses, ∃ t, Address v g i t := by
    intro i member
    rcases List.mem_cons.mp member with rfl | hi
    · exact ⟨_,proof.conclusion⟩
    · obtain ⟨t,_,a⟩ := proof.hypotheses.1 i hi; exact ⟨t,a⟩
  have closed : (p.conclusion :: p.hypotheses).all (closedB g) = true := List.all_eq_true.mpr (fun i hi => by
    obtain ⟨_,⟨address⟩⟩ := present i hi; simp [closedB,address.closed.row])
  have domains : ∀ mask, termMask g (p.conclusion :: p.hypotheses) = some mask → DomainsOn g mask := by
    intro mask marked i n active read d b key
    apply readable_domain (v := v) _ read key
    apply HOLNativeReachable.compute_least marked (Readable v g) _ (fun _ ancestor _ child => readable_children ancestor child) i active
    intro root inRoots
    obtain ⟨t,⟨address⟩⟩ := present root inRoots
    exact ⟨[],t.term,address.source⟩
  obtain ⟨out,roots,ran,e,healthy,stamps⟩ := substituteTerms_on h domains closed (maps.valid h admissible)
  have oldToNew := map_pairs e.grows σ raw stamps (source_actions h maps ran)
  cases roots with
  | nil => cases stamps
  | cons id ids =>
    have native : fireWith ops allowed g (.inst es) [p] = some (out,⟨ids,id,p.grants⟩) :=
      Option.bind_eq_some_iff.mpr ⟨_,ran,rfl⟩
    cases oldToNew with
    | cons conclusion hyps => exact ⟨out,_,native,healthy,e.grows,conclusion _ proof.conclusion,
        hypothesis_image hyps proof.hypotheses,proof.support⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Ordinary
