module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeOrdinaryMorphism
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMeaning
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCheck
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphOperations
public import Mettapedia.Languages.HOLLight.PrimitiveTransport

/-! # Ordinary HOL Light INST on the shared native graph

A physical free-variable key includes name and type. Each replacement is a
closed checked term in the original graph and is inserted simultaneously.
Source maplets retain order and multiplicity, including shadowed entries.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.TermInstantiation
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph SourceSubstitution

/-- This relation reads the actual source values of the native maplets. -/
inductive MapletsAt (g : Graph) (τ : Id → Ty) (κ : Id → Const) : Maplets → List TermMaplet → Prop where
  | nil : MapletsAt g τ κ [] []
  | cons {r k name ty c es entries}
      (key : g.terms[k]? = some ⟨.free name ty,ty,0⟩) (live : ty < g.types.size)
      (value : Located τ κ g [] r c.canonical.term) (sameType : c.ty = τ ty)
      (rest : MapletsAt g τ κ es entries) :
      MapletsAt g τ κ ((r,k)::es) ((c,.var name (τ ty))::entries)

theorem MapletsAt.admissible (h : MapletsAt g τ κ es entries) : TermMapletsAdmissible entries := by
  induction h with
  | nil => simp [TermMapletsAdmissible]
  | cons key live value same rest ih =>
    intro x member
    rcases List.mem_cons.mp member with rfl | inRest
    · exact same
    · exact ih _ inRest

private def Agree (τ : Id → Ty) (κ : Id → Const) (g : Graph) :
    Option Id → Option CheckedSourceTerm → Prop
  | none,none => True
  | some i,some s => Located τ κ g [] i s.canonical.term
  | _,_ => False

private theorem first_agrees (h : MapletsAt g τ κ es entries) (faithful : FaithfulTypes g τ)
    (n : Name) (ty : Id) (tyLive : ty < g.types.size) :
    Agree τ κ g (firstTerm g es n ty) (termReplacement entries ⟨n,τ ty⟩) := by
  induction h with
  | nil => trivial
  | @cons r k nm keyTy c tail entries read live located _ rest ih =>
    by_cases same : nm = n ∧ keyTy = ty
    · rcases same with ⟨rfl,rfl⟩
      simpa [firstTerm,termReplacement,read,guard,Agree] using located
    · have diff : ¬ (⟨nm,τ keyTy⟩ : SourceVar) = ⟨n,τ ty⟩ :=
        fun e => same ⟨congrArg Var.name e,faithful _ _ live tyLive (congrArg Var.ty e)⟩
      simpa [firstTerm,termReplacement,read,guard,same,diff] using ih

/-- Closed replacement syntax remains the same under any number and types of
enclosing binders. Old bound slots retain their exact type token. -/
private theorem appendContext (located : Located τ κ g ctx i t) (suffix : List Id) :
    Located τ κ g (ctx ++ suffix) i t := by
  induction located with
  | const key live => exact .const key live
  | free key live => exact .free key live
  | bound key slot =>
    apply Located.bound key
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).1]; exact slot
  | app key _ _ f x => exact .app key f x
  | lam key live _ b => exact .lam key live b

/-- Closed, well-typed maplet replacements are obtained from checked input.
No decoder is consulted by the native rewriter. -/
theorem readMaplets (checked : checkTerms g = some summaries) (operators : Id → TypeOp)
    (model : TypeModel g operators τ) (arrow : operators g.ops.fnOp = TypeOp.function)
    (accepted : validTermMap g es = true) : ∃ entries, MapletsAt g τ κ es entries := by
  induction es with
  | nil => exact ⟨[],.nil⟩
  | cons pair tail ih =>
    obtain ⟨head,tailOK⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨entries,rest⟩ := ih tailOK
    obtain ⟨r,k⟩ := pair
    cases kr : g.terms[k]? with
    | none => simp [kr] at head
    | some node =>
      obtain ⟨tag,keyTy,keyNeed⟩ := node
      cases tag <;> simp [kr] at head
      case free name ty =>
        cases keyNeed with
        | succ m => simp at head
        | zero =>
          cases rr : g.terms[r]? with
          | none => simp [rr] at head
          | some v =>
            have ⟨⟨keyEq,same⟩,isClosed⟩ :
                (ty = keyTy ∧ keyTy = v.ty) ∧ v.need = 0 := by
              simpa [kr,rr,Bool.and_eq_true_iff] using head
            subst keyTy
            have closed : closedB g r = true := by simp [closedB,rr,isClosed]
            obtain ⟨t,tAt,typed⟩ := checkTerms_closed checked rr closed operators τ κ model arrow
            let canon : CanonicalTerm := ⟨t,τ v.ty,typed⟩
            let c := PrimitiveTransport.checkedSource canon
            have exactTerm : c.canonical = canon := PrimitiveTransport.checkedSource_exact _
            have sourceTy : c.ty = τ ty := by
              change c.canonical.ty = τ ty
              rw [exactTerm]; exact congrArg τ same.symm
            obtain ⟨_,_,size,valid⟩ := checkTerms_spec checked
            have bound : k < summaries.size := size ▸ (Array.getElem?_eq_some_iff.mp kr).1
            obtain ⟨live,⟨node,nodeRead,kt,_⟩,_⟩ := valid k summaries[k] (Array.getElem?_eq_getElem bound)
            have eq := Option.some.inj (nodeRead.symm.trans kr)
            subst node
            have tyLive : ty < g.types.size := by change ty = summaries[k].ty at kt; rw [kt]; exact live
            exact ⟨_,.cons kr tyLive (by simpa [exactTerm,canon] using tAt) sourceTy rest⟩

abbrev Acts (τ : Id → Ty) (κ : Id → Const) (g out : Graph) (entries : List TermMaplet) (i j : Id) :=
  ∀ (ctx : List Id) t, Located τ κ g ctx i t →
    Located τ κ out ctx j ((termSubstitution entries).applyDB t)

private theorem later (act : Acts τ κ src g es i j) (ext : Extends g next) : Acts τ κ src next es i j :=
  fun ctx t p => (act ctx t p).later ext

private theorem act_const (before : keyAt? g i = some (.const c ty)) (after : keyAt? out j = some (.const c ty))
    (ext : Extends g out) : Acts τ κ g out entries i j := by
  intro ctx t p; cases p <;> simp_all [termSubstitution]
  exact .const after (lt_of_lt_of_le (by assumption) ext.types_size_le)

private theorem act_bound (before : keyAt? g i = some (.bound v ty)) (after : keyAt? out j = some (.bound v ty)) :
    Acts τ κ g out entries i j := by
  intro ctx t p; cases p <;> simp_all
  exact .bound after (by assumption)

theorem free_action (n : Name) (ty : Ty) (es : List TermMaplet) :
    (termSubstitution es).applyDB (.free ⟨n,ty⟩) =
      match termReplacement es ⟨n,ty⟩ with
      | some v => v.canonical.term | none => .free ⟨n,ty⟩ := by
  simp only [TermSubst.applyDB]
  have same : (termSubstitution es).types.applyVar ⟨n,ty⟩ = ⟨n,ty⟩ := by
    simp [termSubstitution,TypeSubst.applyVar]
  rw [same,lookup_termSubstitution]
  cases termReplacement es ⟨n,ty⟩ <;> rfl

private theorem act_free (map : MapletsAt g τ κ es entries) (faithful : FaithfulTypes g τ) (ext : Extends g out)
    (before : keyAt? g i = some (.free n ty)) :
    Acts τ κ g out entries i ((firstTerm g es n ty).getD i) := by
  intro ctx t p
  cases p <;> simp_all only [Option.some.injEq, reduceCtorEq, TermKey.free.injEq]
  rename_i nm kt live onRow
  obtain ⟨rfl,rfl⟩ := before
  have pair := first_agrees map faithful nm kt live
  rw [free_action]
  cases found : firstTerm g es nm kt <;> cases result : termReplacement entries ⟨nm,τ kt⟩ <;>
    simp [found,result,Agree] at pair ⊢
  · exact .free (ext.key onRow) (lt_of_lt_of_le live ext.types_size_le)
  · exact (appendContext pair ctx).later ext

private theorem act_app (before : keyAt? g i = some (.app f x)) (after : keyAt? out j = some (.app f' x'))
    (fn : Acts τ κ g out es f f') (arg : Acts τ κ g out es x x') : Acts τ κ g out es i j := by
  intro ctx t p; cases p <;> simp_all
  exact .app after (fn _ _ (by assumption)) (arg _ _ (by assumption))

private theorem act_lam (before : keyAt? g i = some (.lam d b)) (after : keyAt? out j = some (.lam d b'))
    (body : Acts τ κ g out es b b') (ext : Extends g out) : Acts τ κ g out es i j := by
  intro ctx t p; cases p <;> simp_all [termSubstitution]
  exact .lam after (lt_of_lt_of_le (by assumption) ext.types_size_le) (body _ _ (by assumption))

private theorem rules (maps : MapletsAt g τ κ es entries) (faithful : FaithfulTypes g τ) :
    OrdinaryMorphism.Algebra g es (fun out => Acts τ κ g out entries) where
  later := fun a e => later a e
  const := fun before after ext => act_const before after ext
  free := fun ext before => act_free maps faithful ext before
  bound := fun before after => act_bound before after
  app := fun before after f x => act_app before after f x
  lam := fun before after b ext => act_lam before after b ext

theorem rewrite_sound (mask : termMask g roots = some live) (mapping : MapletsAt g τ κ es entries)
    (faithful : FaithfulTypes g τ) (ok : rewriteTerms g g some es live = some (out,ids)) :
    ids.size = g.terms.size ∧ Extends g out ∧
    ∀ (i j : Id), ids[i]? = some j → HOLNativeReachable.Seen live i → Acts τ κ g out entries i j :=
  OrdinaryMorphism.rewrite (rules mapping faithful) mask ok

theorem identity_action (t : DBTerm) : (termSubstitution []).applyDB t = t := by
  induction t with
  | const => simp [termSubstitution]
  | bound => simp
  | free v => cases v; simp [free_action,termReplacement]
  | app _ _ f a => simp [f,a]
  | abs _ _ b => simp [termSubstitution] at b ⊢; exact b

/-- Successful ordinary INST realizes the simultaneous, typed HOL source
substitution on every root in the original order, including repeated roots. -/
theorem substitute_sound (mapping : MapletsAt g τ κ es entries) (faithful : FaithfulTypes g τ)
    (ok : substitute false g es roots = some (out,result)) :
    Extends g out ∧ List.Forall₂ (Acts τ κ g out entries) roots result := by
  apply OrdinaryMorphism.transfer (rules mapping faithful) _ ok
  rintro rfl; cases mapping
  exact fun _ ctx t here => by simpa [identity_action] using here

/-- Nominal source binding guards may rename binders. Any such source action
has exactly the canonical result of the native graph rewrite. -/
theorem acts_nominal (act : Acts τ κ g out entries i j)
    (action : NominalTermInstantiation entries before after source target)
    (input : Located τ κ g ctx i (source.toDB before)) : Located τ κ out ctx j (target.toDB after) :=
  action.toDB.symm ▸ act _ _ input

private theorem conditions (ok : substitute false g es roots = some (out,result)) :
    (∀ i ∈ roots, closedB g i = true) ∧ validTermMap g es = true := by
  change substituteTerms g es roots = some (out,result) at ok
  obtain ⟨_,closed,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,valid,_⟩ := Option.bind_eq_some_iff.mp tail
  exact ⟨List.all_eq_true.mp (by simpa [guard] using closed),by simpa [guard] using valid⟩

theorem checked_substitute (checked : checkTerms g = some summaries) (operators : Id → TypeOp)
    (model : TypeModel g operators τ) (arrow : operators g.ops.fnOp = TypeOp.function)
    (faithful : FaithfulTypes g τ) (ok : substitute false g es roots = some (out,result)) :
    ∃ entries, MapletsAt g τ κ es entries ∧ TermMapletsAdmissible entries ∧ Extends g out ∧
      List.Forall₂ (Acts τ κ g out entries) roots result := by
  obtain ⟨entries,maps⟩ := readMaplets (κ := κ) checked operators model arrow (conditions ok).2
  exact ⟨entries,maps,maps.admissible,substitute_sound maps faithful ok⟩

private theorem checkedRoot (checked : checkTerms g = some summaries) (w : Symbols)
    (model : TypeModel g w.operator w.type) (arrow : w.operator g.ops.fnOp = TypeOp.function)
    (closed : closedB g i = true) : ∃ t : CanonicalTerm, Located w.type w.constant g [] i t.term := by
  obtain ⟨n,read,_⟩ := (Option.any_eq_true ..).mp closed
  obtain ⟨t,here,infer⟩ := checkTerms_closed checked read closed w.operator w.type w.constant model arrow
  exact ⟨⟨t,w.type n.ty,infer⟩,here⟩

private theorem locate (checked : checkTerms g = some summaries) {w : Symbols}
    (model : TypeModel g w.operator w.type) (arrow : w.operator g.ops.fnOp = TypeOp.function)
    (closed : closedB g i = true) (raw : HasTerm w g i t) : Located w.type w.constant g [] i t.term := by
  obtain ⟨_,actual⟩ := checkedRoot checked w model arrow closed
  exact actual.raw.unique raw ▸ actual

private theorem bothSides {R : α → β → Prop} (rows : List.Forall₂ R xs ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, R x y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, R x y) := by
  induction rows with
  | nil => simp
  | cons h _ ih =>
    constructor
    · intro x member
      rcases List.mem_cons.mp member with rfl | old
      · exact ⟨_,by simp,h⟩
      · obtain ⟨y,inside,acts⟩ := ih.1 x old
        exact ⟨y,List.mem_cons_of_mem _ inside,acts⟩
    · intro y member
      rcases List.mem_cons.mp member with rfl | old
      · exact ⟨_,by simp,h⟩
      · obtain ⟨x,inside,acts⟩ := ih.2 y old
        exact ⟨x,List.mem_cons_of_mem _ inside,acts⟩

private def certifiedSubstitution (ok : TermMapletsAdmissible entries) : TypeCorrectTermSubstitution :=
  ⟨termSubstitution entries,termSubstitution_typeCorrect _ ok⟩

private theorem source_checked (th : Theorem) (ok : TermMapletsAdmissible entries) :
    (InferenceRequest.inst entries th).check = some (substituteTheorem (certifiedSubstitution ok) th) := by
  have valid := (all_termMapletB_eq_true_iff entries).mpr ok
  simp [InferenceRequest.check,admitTermSubstitution,valid,certifiedSubstitution,checkTheoremSubstitution]

/-- Every checked input hypothesis is mapped; two equal output hypotheses
may collapse extensionally. Every axiom tag retains its original sequent. -/
private theorem parts_sound (checked : checkTerms g = some summaries) (w : Symbols)
    (model : TypeModel g w.operator w.type) (arrow : w.operator g.ops.fnOp = TypeOp.function)
    (grantsClosed : ∀ k ∈ p.grants, ∀ i, allowed[k]? = some i → closedB g i = true)
    (rep : Represents w g allowed p th)
    (closed : ∀ i ∈ p.conclusion :: p.hypotheses, closedB g i = true)
    (valid : TermMapletsAdmissible entries) (ext : Extends g out)
    (acts : List.Forall₂ (Acts w.type w.constant g out entries) (p.conclusion :: p.hypotheses) (c :: hs)) :
    Represents w out allowed ⟨hs,c,p.grants⟩ (substituteTheorem (certifiedSubstitution valid) th) := by
  cases acts with
  | cons chief others =>
    obtain ⟨everyIn,everyOut⟩ := bothSides others
    refine ⟨(chief [] _ (locate checked model arrow (closed _ (by simp)) rep.conclusion)).raw,?_,?_⟩
    · intro x
      change x ∈ th.sequent.hyp.image (certifiedSubstitution valid).apply ↔ ∃ j ∈ hs, HasTerm w out j x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨z,zIn,rfl⟩
        obtain ⟨i,iIn,old⟩ := (rep.hypotheses z).mp zIn
        obtain ⟨j,jIn,go⟩ := everyIn i iIn
        exact ⟨j,jIn,(go [] _ (locate checked model arrow (closed _ (List.mem_cons_of_mem _ iIn)) old)).raw⟩
      · rintro ⟨j,jIn,atX⟩
        obtain ⟨i,iIn,go⟩ := everyOut j jIn
        obtain ⟨z,atZ⟩ := checkedRoot checked w model arrow (closed _ (List.mem_cons_of_mem _ iIn))
        exact ⟨z,(rep.hypotheses z).mpr ⟨i,iIn,atZ.raw⟩,CanonicalTerm.ext_term ((go [] _ atZ).raw.unique atX)⟩
    · intro ax
      change ax ∈ th.axioms ↔ ∃ k ∈ p.grants, GrantAt w out allowed k ax
      rw [rep.support]
      constructor
      · rintro ⟨k,used,empty,i,found,here⟩
        exact ⟨k,used,empty,i,found,here.later ext⟩
      · rintro ⟨k,used,empty,i,found,after⟩
        obtain ⟨_,raw⟩ := checkedRoot checked w model arrow (grantsClosed k used i found)
        have eq := (raw.raw.later ext).unique after
        refine ⟨k,used,empty,i,found,?_⟩
        change TermAt w.type w.constant g i ax.concl.term
        rw [← eq]; exact raw.raw

private theorem issuedRoots (ran : fireWith ops allowed g (.inst es) [p] = some (out,result)) :
    result.grants = p.grants ∧
    substitute false g es (p.conclusion::p.hypotheses) = some (out,result.conclusion::result.hypotheses) := by
  obtain ⟨⟨next,roots⟩,sub,finished⟩ := Option.bind_eq_some_iff.mp ran
  cases roots with
  | nil => contradiction
  | cons c hs =>
    have eq : (next,(⟨hs,c,p.grants⟩ : Parts)) = (out,result) := Option.some.inj finished
    cases eq; exact ⟨rfl,sub⟩

/-- The issuer's grant condition follows from the actual receiving table
check. Old handles keep that condition in any graph extension. -/
theorem receiver_grant_closed (allowed : Array Id) (accepted : allowed.all (isBoolean initial) = true)
    (extended : Extends initial g) {k i : Id} (read : allowed[k]? = some i) : closedB g i = true := by
  obtain ⟨index,h⟩ := Array.getElem?_eq_some_iff.mp read
  have good : isBoolean initial i = true := h ▸ (Array.all_eq_true.mp accepted k index)
  cases record : initial.terms[i]? with
  | none => simp [isBoolean,record] at good
  | some node =>
    obtain ⟨key,ty,n⟩ := node
    cases n with
    | zero => simp [closedB,extended.terms record]
    | succ n => simp [isBoolean,record] at good

/-- A caller can supply its original source maplets. Alpha-equivalent source
spellings of the same closed replacement have the same canonical meaning. -/
theorem fire_inst_with_maplets {p outParts : Parts} {w : Symbols} {th : Theorem}
    (ops : BindingOps) (allowed : Array Id) (checked : checkTerms g = some summaries)
    (model : TypeModel g w.operator w.type) (arrow : w.operator g.ops.fnOp = TypeOp.function)
    (maps : MapletsAt g w.type w.constant es entries) (faithful : FaithfulTypes g w.type)
    (grantsClosed : ∀ k ∈ p.grants, ∀ i, allowed[k]? = some i → closedB g i = true)
    (old : Represents w g allowed p th)
    (ran : fireWith ops allowed g (.inst es) [p] = some (out,outParts)) :
    ∃ theoremOut, (InferenceRequest.inst entries th).check = some theoremOut ∧ Extends g out ∧
      Represents w out allowed outParts theoremOut := by
  obtain ⟨same,sub⟩ := issuedRoots ran
  obtain ⟨ext,acts⟩ := substitute_sound maps faithful sub
  have represents := parts_sound checked w model arrow grantsClosed old (conditions sub).1 maps.admissible ext acts
  exact ⟨_,source_checked th maps.admissible,ext,by simpa [← same] using represents⟩

/-- Source rule correspondence at the native theorem issuer, including all
hypotheses and the unchanged original support. Grants are closed handles in
the receiving state, as required at session admission. -/
theorem fire_inst_refines {p outParts : Parts} {w : Symbols} {th : Theorem}
    (ops : BindingOps) (allowed : Array Id) (checked : checkTerms g = some summaries)
    (model : TypeModel g w.operator w.type) (arrow : w.operator g.ops.fnOp = TypeOp.function)
    (faithful : FaithfulTypes g w.type)
    (grantsClosed : ∀ k ∈ p.grants, ∀ i, allowed[k]? = some i → closedB g i = true)
    (old : Represents w g allowed p th)
    (ran : fireWith ops allowed g (.inst es) [p] = some (out,outParts)) :
    ∃ entries theoremOut, MapletsAt g w.type w.constant es entries ∧
      (InferenceRequest.inst entries th).check = some theoremOut ∧ Extends g out ∧
      Represents w out allowed outParts theoremOut := by
  have sub := (issuedRoots ran).2
  obtain ⟨entries,maps⟩ := readMaplets (κ := w.constant) checked w.operator model arrow (conditions sub).2
  obtain ⟨thm,rule,ext,formed⟩ := fire_inst_with_maplets ops allowed checked model arrow maps faithful grantsClosed old ran
  exact ⟨entries,thm,maps,rule,ext,formed⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.TermInstantiation
