module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceTransformData
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphOperations
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCanonical
public import Mettapedia.Languages.HOLLight.SourceSubstitution

/-! # Verified type instantiation in the address graph

The type bank is rewritten bottom-up. A retained memo entry carries a
proof-erased structural invariant about its old and new addresses. The
computation uses only type keys, argument addresses and source maplets.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.TypeInstantiation
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph

def sourceEntries (τ : Id → Ty) (es : Maplets) : List (Ty × Ty) :=
  es.map fun (v,k) => (τ v,τ k)

theorem model_earlier {g h : Graph} {ops : Id → TypeOp} {τ : Id → Ty}
    (model : TypeModel h ops τ) (ext : Extends g h) : TypeModel g ops τ :=
  fun i k read => model i k (ext.types read)

theorem variable_action (g : Graph) (es : Maplets) {ops : Id → TypeOp} {τ : Id → Ty}
    (model : TypeModel g ops τ) (valid : validTypeMap g es = true) (name : Name) :
    ((firstType g es name).map τ).getD (.var name) =
      SourceSubstitution.variableType (sourceEntries τ es) name := by
  induction es with
  | nil => rfl
  | cons pair es ih =>
    obtain ⟨v,k⟩ := pair
    have ⟨both,rest⟩ : (v < g.types.size ∧ k < g.types.size) ∧ validTypeMap g es = true := by
      simpa [validTypeMap] using valid
    let row := g.types[k]'both.2
    have read : g.types[k]? = some row := Array.getElem?_eq_getElem both.2
    have means := model k row read
    cases h : row with
    | var n =>
      have wt : τ k = .var n := by simpa [h] using means
      by_cases same : n = name
      · subst n; simp [firstType,List.findSome?,sourceEntries,read,h,wt,SourceSubstitution.variableType]
      · simpa [firstType,List.findSome?,sourceEntries,read,h,wt,same,Ne.symm same,SourceSubstitution.variableType] using ih rest
    | op c args =>
      have wt : τ k = .op (ops c) (args.map τ) := by simpa [h] using means
      simpa [firstType,List.findSome?,sourceEntries,read,h,wt,SourceSubstitution.variableType] using ih rest

def TyImage (es : Maplets) (g : Graph) (i j : Id) : Prop :=
  ∀ ops τ, TypeModel g ops τ → τ j = SourceSubstitution.typeAction (sourceEntries τ es) (τ i)

theorem TyImage.later {es : Maplets} {g h : Graph} {i j : Id} (ok : TyImage es g i j) (ext : Extends g h) :
    TyImage es h i j := fun ops τ model => ok ops τ (model_earlier model ext)

/-- An unselected row has no mapped output. Dependencies of signalled
rows must have already been assigned, even for an erroneous mask. -/
structure Ledger (src : Graph) (rel : Graph → Id → Id → Prop) where
  graph : Graph
  ids : Array (Option Id)
  extendsGraph : Extends src graph
  interned : Interns src graph
  correct : ∀ i j, ids[i]? = some (some j) → rel graph i j

def Ledger.empty (src : Graph) (rel : Graph → Id → Id → Prop) : Ledger src rel :=
  ⟨src,#[],.refl _,.refl,by simp⟩

def Ledger.skip {g : Graph} {rel : Graph → Id → Id → Prop} (m : Ledger g rel) : Ledger g rel :=
  ⟨m.graph,m.ids.push none,m.extendsGraph,m.interned,by
    intro i j h
    by_cases last : i = m.ids.size
    · simp [last] at h
    · exact m.correct i j (by simpa [Array.getElem?_push,last] using h)⟩

def Ledger.publish {src : Graph} {rel : Graph → Id → Id → Prop} (m : Ledger src rel)
    (out : Graph) (j : Id) (ext : Extends m.graph out) (interned : Interns m.graph out)
    (move : ∀ i k, rel m.graph i k → rel out i k) (current : rel out m.ids.size j) : Ledger src rel :=
  ⟨out,m.ids.push (some j),m.extendsGraph.trans ext,m.interned.trans interned,by
    intro i k h
    by_cases last : i = m.ids.size
    · subst i
      have eq : j = k := by simpa using h
      exact eq ▸ current
    · exact move i k (m.correct i k (by simpa [Array.getElem?_push,last] using h))⟩

def mapped (map : Array (Option Id)) (i : Id) : Option Id := map[i]?.join

theorem mapped_iff (map : Array (Option Id)) (i j : Id) :
    mapped map i = some j ↔ map[i]? = some (some j) := by
  unfold mapped
  cases h : map[i]? with
  | none => simp
  | some val => cases val <;> simp

private theorem type_args {src : Graph} {es : Maplets} (memo : Ledger src (TyImage es))
    (ps qs : List Id) (found : ps.mapM (mapped memo.ids) = some qs)
    {ops τ} (model : TypeModel memo.graph ops τ) :
    qs.map τ = (ps.map τ).map (SourceSubstitution.typeAction (sourceEntries τ es)) := by
  induction ps generalizing qs with
  | nil => cases found; rfl
  | cons p ps ih =>
    simp only [List.mapM_cons] at found
    obtain ⟨q,atQ,tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest,others,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj eq
    exact congrArg₂ List.cons (memo.correct p q ((mapped_iff ..).mp atQ) ops τ model) (ih rest others)

structure WrittenType (g : Graph) (k : TyKey) where
  graph : Graph
  id : Id
  extendsGraph : Extends g graph
  interned : Interns g graph
  row : graph.types[id]? = some k

def writeType (g : Graph) (reuse : Id) (key : TyKey) : Option (WrittenType g key) :=
  if h : g.types[reuse]? = some key then some ⟨g,reuse,.refl _,.refl,h⟩ else
    match h : mkType g key with
    | none => none
    | some (out,i) => some ⟨out,i,mkType_extends h,intern_mkType h,mkType_result h⟩

def oneType (src : Graph) (es : Maplets) (valid : validTypeMap src es = true)
    (m : Ledger src (TyImage es)) : Option (Ledger src (TyImage es)) :=
  match found : src.types[m.ids.size]? with
  | none => none
  | some (.var n) =>
    let j := (firstType src es n).getD m.ids.size
    some (m.publish m.graph j (.refl _) .refl (fun _ _ h => h) (by
      intro ops τ model
      have srcModel := model_earlier model m.extendsGraph
      have input := srcModel _ _ found
      have action := variable_action src es srcModel valid n
      simp only [SourceSubstitution.typeAction,input]
      cases h : firstType src es n <;> simpa [j,h,input] using action))
  | some (.op c ps) =>
    match foundArgs : ps.mapM (mapped m.ids) with
    | none => none
    | some qs => do
      let out ← writeType m.graph m.ids.size (.op c qs)
      return m.publish out.graph out.id out.extendsGraph out.interned (fun _ _ proof => proof.later out.extendsGraph) (by
        intro ops τ model
        have prev := model_earlier model out.extendsGraph
        have input := model_earlier prev m.extendsGraph _ _ found
        have args := type_args m ps qs foundArgs prev
        have result := model _ _ out.row
        simpa [input,SourceSubstitution.typeAction,args] using result)

def typeRows (src : Graph) (es : Maplets) (valid : validTypeMap src es = true) (keep : Array Bool) :
    Nat → Ledger src (TyImage es) → Option (Ledger src (TyImage es))
  | 0,m => some m
  | fuel+1,m => do
    let next ← if keep[m.ids.size]?.getD false then oneType src es valid m else some m.skip
    typeRows src es valid keep fuel next

def types (src : Graph) (es : Maplets) (keep : Array Bool) : Option (Ledger src (TyImage es)) :=
  if valid : validTypeMap src es = true then
    typeRows src es valid keep src.types.size (.empty src _)
  else none

/-- Semantic action on canonical syntax. Only proof statements use trees. -/
def mapDB (transform : Ty → Ty) : DBTerm → DBTerm
  | .const c ty => .const c (transform ty)
  | .bound i => .bound i
  | .free x => .free ⟨x.name,transform x.ty⟩
  | .app f x => .app (mapDB transform f) (mapDB transform x)
  | .abs ty body => .abs (transform ty) (mapDB transform body)

theorem mapDB_exact (entries : List (Ty × Ty)) (term : DBTerm) :
    mapDB (SourceSubstitution.typeAction entries) term =
      (SourceSubstitution.typeOnlySubstitution entries).raw.applyDB term := by
  induction term with
  | const => simp [mapDB,SourceSubstitution.typeOnlySubstitution, TypeCorrectTermSubstitution.ofTypes, SourceSubstitution.apply_type]
  | bound => simp [mapDB]
  | free v =>
    cases v
    simp [mapDB,SourceSubstitution.typeOnlySubstitution,TypeCorrectTermSubstitution.ofTypes,TermSubst.applyDB,
      TypeSubst.applyVar,TermSubst.lookup,SourceSubstitution.apply_type]
  | app f x ihf ihx => simp [mapDB,ihf,ihx]
  | abs ty b ih => simp [mapDB,ih,SourceSubstitution.typeOnlySubstitution,TypeCorrectTermSubstitution.ofTypes,SourceSubstitution.apply_type]

def TermImage (src : Graph) (es : Maplets) (g : Graph) (i j : Id) : Prop :=
  ∀ ops τ κ, TypeModel g ops τ → ∀ t, TermAt τ κ src i t →
    TermAt τ κ g j (mapDB (SourceSubstitution.typeAction (sourceEntries τ es)) t)

theorem TermImage.later {src g h : Graph} {es : Maplets} {i j : Id}
    (proof : TermImage src es g i j) (ext : Extends g h) : TermImage src es h i j :=
  fun op τ κ model t h => (proof op τ κ (model_earlier model ext) t h).later ext

private theorem free_image {src out : Graph} {es : Maplets} {i j ty new : Id} {n : Name}
    (original : keyAt? src i = some (.free n ty)) (result : keyAt? out j = some (.free n new))
    (ok : TyImage es out ty new) : TermImage src es out i j := by
  intro ops τ κ model t shape
  cases shape <;> simp_all only [Option.some.injEq,TermKey.free.injEq,reduceCtorEq]
  simpa [mapDB,ok ops τ model] using (TermAt.free (τ := τ) (κ := κ) result)

private theorem constant_image {src out : Graph} {es : Maplets} {i j ty new c : Id}
    (original : keyAt? src i = some (.const c ty)) (result : keyAt? out j = some (.const c new))
    (ok : TyImage es out ty new) : TermImage src es out i j := by
  intro ops τ κ model t shape
  cases shape <;> simp_all only [Option.some.injEq,TermKey.const.injEq,reduceCtorEq]
  simpa [mapDB,ok ops τ model] using (TermAt.const (τ := τ) (κ := κ) result)

private theorem bound_image {src out : Graph} {es : Maplets} {i j pos ty new : Id}
    (original : keyAt? src i = some (.bound pos ty)) (result : keyAt? out j = some (.bound pos new)) :
    TermImage src es out i j := by
  intro ops τ κ model t shape
  cases shape <;> simp_all [mapDB]
  exact .bound result

private theorem app_image {src out : Graph} {es : Maplets} {i j f x f' x' : Id}
    (original : keyAt? src i = some (.app f x)) (result : keyAt? out j = some (.app f' x'))
    (fn : TermImage src es out f f') (arg : TermImage src es out x x') : TermImage src es out i j := by
  intro ops τ κ model t shape
  cases shape <;> simp_all [mapDB]
  exact .app result (fn _ _ _ model _ (by assumption)) (arg _ _ _ model _ (by assumption))

private theorem lam_image {src out : Graph} {es : Maplets} {i j d b d' b' : Id}
    (original : keyAt? src i = some (.lam d b)) (result : keyAt? out j = some (.lam d' b'))
    (dom : TyImage es out d d') (body : TermImage src es out b b') : TermImage src es out i j := by
  intro ops τ κ model t shape
  cases shape <;> simp_all [mapDB]
  simpa [dom ops τ model] using (TermAt.lam result (body _ _ _ model _ (by assumption)))

/-- Physical constructor correspondence. A bound occurrence retains both its
index and the actual type-map evidence for its old and new annotations. -/
inductive TermTrace (src : Graph) (es : Maplets) (g : Graph) : Id → Id → Prop
  | free {i j ty ty' : Id} {n : Name} (old : keyAt? src i = some (.free n ty)) (new : keyAt? g j = some (.free n ty'))
      (type : TyImage es g ty ty') : TermTrace src es g i j
  | const {i j c ty ty' : Id} (old : keyAt? src i = some (.const c ty)) (new : keyAt? g j = some (.const c ty'))
      (type : TyImage es g ty ty') : TermTrace src es g i j
  | bound {i j n ty ty' : Id} (old : keyAt? src i = some (.bound n ty)) (new : keyAt? g j = some (.bound n ty'))
      (type : TyImage es g ty ty') : TermTrace src es g i j
  | app {i j l r l' r' : Id} (old : keyAt? src i = some (.app l r)) (new : keyAt? g j = some (.app l' r'))
      (left : TermTrace src es g l l') (right : TermTrace src es g r r') : TermTrace src es g i j
  | lam {i j d b d' b' : Id} (old : keyAt? src i = some (.lam d b)) (new : keyAt? g j = some (.lam d' b'))
      (type : TyImage es g d d') (body : TermTrace src es g b b') : TermTrace src es g i j

theorem TermTrace.later {src g h : Graph} {es : Maplets} {i j : Id}
    (tr : TermTrace src es g i j) (ext : Extends g h) : TermTrace src es h i j := by
  induction tr with
  | free old new ty => exact .free old (ext.key new) (ty.later ext)
  | const old new ty => exact .const old (ext.key new) (ty.later ext)
  | bound old new ty => exact .bound old (ext.key new) (ty.later ext)
  | app old new _ _ l r => exact .app old (ext.key new) l r
  | lam old new ty _ b => exact .lam old (ext.key new) (ty.later ext) b

theorem TermTrace.image {src g : Graph} {es : Maplets} {i j : Id} (tr : TermTrace src es g i j) :
    TermImage src es g i j := by
  induction tr with
  | free old new ty => exact free_image old new ty
  | const old new ty => exact constant_image old new ty
  | bound old new _ => exact bound_image old new
  | app old new _ _ l r => exact app_image old new l r
  | lam old new ty _ b => exact lam_image old new ty b

private def links : TermKey → List Id
  | .app f x => [f,x]
  | .lam _ b => [b]
  | _ => []

private theorem child_addresses {src : Graph} {i : Id} {row : TermNode} (read : src.terms[i]? = some row) :
    termChildren src i = links row.key := by
  obtain ⟨k,ty,n⟩ := row
  cases k <;> simp [termChildren,read,links]

private theorem node_sound {src : Graph} {es : Maplets} (memo : Ledger src (TyImage es))
    {cur out : Graph} (growth : Extends memo.graph cur) {ids : Array Id} {i j : Id} {row : TermNode}
    (read : src.terms[i]? = some row)
    (prior : ∀ k ∈ links row.key, ∀ v, ids[k]? = some v → TermTrace src es cur k v)
    (done : rewriteNode src cur (mapped memo.ids) [] ids i row = some (out,j)) :
    Extends cur out ∧ TermTrace src es out i j := by
  have original : keyAt? src i = some row.key := by simp [keyAt?,read]
  have reaches := memo.extendsGraph.trans growth
  cases k : row.key with
  | free name ty =>
    simp only [rewriteNode,k,firstTerm,List.findSome?_nil] at done
    obtain ⟨newTy,hit,rest⟩ := Option.bind_eq_some_iff.mp done
    have mappedTy := memo.correct ty newTy ((mapped_iff ..).mp hit)
    have old := original.trans (congrArg some k)
    by_cases same : newTy=ty
    · subst newTy; simp only [↓reduceIte,pure,Option.some.injEq,Prod.mk.injEq] at rest
      obtain ⟨rfl,rfl⟩ := rest
      exact ⟨.refl _,.free old (reaches.key old) (mappedTy.later growth)⟩
    · have h : mkFree cur name newTy = some (out,j) := by simpa [same] using rest
      obtain ⟨e,new⟩ := mkFree_result h
      exact ⟨e,.free old new (mappedTy.later (growth.trans e))⟩
  | const symbol ty =>
    simp only [rewriteNode,k] at done
    obtain ⟨newTy,hit,rest⟩ := Option.bind_eq_some_iff.mp done
    have mappedTy := memo.correct ty newTy ((mapped_iff ..).mp hit)
    have old := original.trans (congrArg some k)
    by_cases same : newTy=ty
    · subst newTy; simp only [↓reduceIte,pure,Option.some.injEq,Prod.mk.injEq] at rest
      obtain ⟨rfl,rfl⟩ := rest
      exact ⟨.refl _,.const old (reaches.key old) (mappedTy.later growth)⟩
    · have h : mkConst cur symbol newTy = some (out,j) := by simpa [same] using rest
      obtain ⟨e,new⟩ := mkConst_result h
      exact ⟨e,.const old new (mappedTy.later (growth.trans e))⟩
  | bound pos ty =>
    simp only [rewriteNode,k] at done
    obtain ⟨newTy,hit,rest⟩ := Option.bind_eq_some_iff.mp done
    have mappedTy := memo.correct ty newTy ((mapped_iff ..).mp hit)
    have old := original.trans (congrArg some k)
    by_cases same : newTy=ty
    · subst newTy; simp only [↓reduceIte,pure,Option.some.injEq,Prod.mk.injEq] at rest
      obtain ⟨rfl,rfl⟩ := rest
      exact ⟨.refl _, .bound old (reaches.key old) (mappedTy.later growth)⟩
    · let n : TermNode := ⟨.bound pos newTy,newTy,pos+1⟩
      have h : putNode cur n = (out,j) := by simpa [same,n] using rest
      have e := putNode_extends cur n
      have knew := putNode_key cur n
      rw [h] at e knew
      exact ⟨e,.bound old knew (mappedTy.later (growth.trans e))⟩
  | app f x =>
    simp only [rewriteNode,k] at done
    obtain ⟨f',rf,p2⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨x',rx,rest⟩ := Option.bind_eq_some_iff.mp p2
    have lf := prior f (by simp [k,links]) f' rf
    have lx := prior x (by simp [k,links]) x' rx
    have old := original.trans (congrArg some k)
    by_cases same : f=f' ∧ x=x'
    · obtain ⟨rfl,rfl⟩ := same
      simp only [and_self,↓reduceIte,pure,Option.some.injEq,Prod.mk.injEq] at rest
      obtain ⟨rfl,rfl⟩ := rest
      exact ⟨.refl _,.app old (reaches.key old) lf lx⟩
    · have h : appCode cur f' x' = some (out,j) := by simpa [same] using rest
      obtain ⟨e,new⟩ := appCode_result h
      exact ⟨e,.app old new (lf.later e) (lx.later e)⟩
  | lam d b =>
    simp only [rewriteNode,k] at done
    obtain ⟨d',rt,p2⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨b',rb,rest⟩ := Option.bind_eq_some_iff.mp p2
    have ty := memo.correct d d' ((mapped_iff ..).mp rt)
    have body := prior b (by simp [k,links]) b' rb
    have old := original.trans (congrArg some k)
    by_cases same : d'=d ∧ b'=b
    · obtain ⟨rfl,rfl⟩ := same
      simp only [and_self,↓reduceIte,pure,Option.some.injEq,Prod.mk.injEq] at rest
      obtain ⟨rfl,rfl⟩ := rest
      exact ⟨.refl _,.lam old (reaches.key old) (ty.later growth) body⟩
    · have h : lambdaCode cur d' b' = some (out,j) := by simpa [same] using rest
      obtain ⟨e,new⟩ := lambdaCode_result h
      exact ⟨e,.lam old new (ty.later (growth.trans e)) (body.later e)⟩

private structure Good (src : Graph) (es : Maplets) (initial : Graph) (live : Array Bool)
    (i : Nat) (cur : Graph) (ids : Array Id) : Prop where
  size : ids.size = i
  growth : Extends initial cur
  rows : ∀ k j, HOLNativeReachable.Seen live k → ids[k]? = some j → TermTrace src es cur k j

private theorem terms_correct {src out : Graph} {es : Maplets} (m : Ledger src (TyImage es))
    (roots : List Id) {live : Array Bool} (marked : termMask src roots = some live) {result : Array Id}
    (ran : rewriteTerms src m.graph (mapped m.ids) [] live = some (out,result)) :
    Good src es m.graph live src.terms.size out result := by
  apply rewriteTerms_induct (Good src es m.graph live) _ _ ran
  · exact ⟨rfl,.refl _,by simp⟩
  · intro i cur ids row next ids' found inv step
    simp only [rewriteRow] at step
    rw [inv.size] at step
    have child := (HOLNativeReachable.compute_spec marked).2.2 i
    by_cases active : HOLNativeReachable.Seen live i
    · have guard' : live[i]?.getD false = true := active
      simp only [guard', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at step
      obtain ⟨⟨h,j⟩,one,ends⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ends)
      have children k (touch : k ∈ links row.key) := child active k ((child_addresses found).symm ▸ touch)
      obtain ⟨e,ok⟩ := node_sound m inv.growth found (fun k mem v hit => inv.rows k v (children k mem).2 hit) one
      refine ⟨by simp [inv.size],inv.growth.trans e,?_⟩
      intro k v seen hit
      by_cases last : k=i
      · subst k
        have eq : j = v := by
          rw [← inv.size,Array.getElem?_push_size] at hit
          exact Option.some.inj hit
        exact eq ▸ ok
      · exact (inv.rows k v seen (by simpa [Array.getElem?_push,inv.size,last] using hit)).later e
    · have guard' : live[i]?.getD false = false := Bool.eq_false_iff.mpr active
      simp only [guard',Bool.not_false,↓reduceIte,pure] at step
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj step)
      refine ⟨by simp [inv.size],inv.growth,?_⟩
      intro k v seen hit
      by_cases last : k=i
      · subst k; exact (active seen).elim
      · exact inv.rows k v seen (by simpa [Array.getElem?_push,inv.size,last] using hit)

def substituteTypes (g : Graph) (es : Maplets) (roots : List Id) : Option (Graph × List Id) := do
  guard (roots.all (closedB g))
  guard (validTypeMap g es)
  if es.isEmpty then return (g,roots)
  let live ← termMask g roots
  let m ← types g es (← typeMask g live)
  let (out,ids) ← rewriteTerms g m.graph (mapped m.ids) [] live
  return (out,← references ids roots)

private theorem identity (t : DBTerm) : mapDB (SourceSubstitution.typeAction []) t = t := by
  induction t with
  | free x => cases x; simp [mapDB,SourceSubstitution.typeAction_nil]
  | _ => simp_all [mapDB,SourceSubstitution.typeAction_nil]

private theorem sameRoots (g : Graph) (roots : List Id) : List.Forall₂ (TermImage g [] g) roots roots := by
  induction roots with
  | nil => constructor
  | cons i rs ih => exact .cons (fun _ _ _ _ t old => by simpa [sourceEntries,identity] using old) ih

private theorem gather {g initial out : Graph} {es : Maplets} {live : Array Bool}
    {ids : Array Id} {roots outputs : List Id} (marked : ∀ i ∈ roots, HOLNativeReachable.Seen live i)
    (inv : Good g es initial live g.terms.size out ids) (lookup : references ids roots = some outputs) :
    List.Forall₂ (TermTrace g es out) roots outputs := by
  induction roots generalizing outputs with
  | nil => cases lookup; constructor
  | cons i rest ih =>
    rw [references,List.mapM_cons] at lookup
    obtain ⟨j,rj,later⟩ := Option.bind_eq_some_iff.mp lookup
    obtain ⟨js,tail,eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    exact .cons (inv.rows i j (marked i List.mem_cons_self) rj) (ih (fun k m => marked k (List.mem_cons_of_mem _ m)) tail)

/-- A nonempty map retains the concrete type changes on bound occurrences. -/
theorem substituteTypes_trace {g out : Graph} {es : Maplets} {roots result : List Id}
    (nonempty : es ≠ []) (ran : substituteTypes g es roots = some (out,result)) :
    Extends g out ∧ List.Forall₂ (TermTrace g es out) roots result := by
  obtain ⟨_,_,p1⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,p2⟩ := Option.bind_eq_some_iff.mp p1
  by_cases empty : es = []
  · exact (nonempty empty).elim
  · have active : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    simp only [active,Bool.false_eq_true,↓reduceIte] at p2
    obtain ⟨live,mask,p3⟩ := Option.bind_eq_some_iff.mp p2
    obtain ⟨tys,_,p4⟩ := Option.bind_eq_some_iff.mp p3
    obtain ⟨m,_,p5⟩ := Option.bind_eq_some_iff.mp p4
    obtain ⟨⟨h,ids⟩,walk,p6⟩ := Option.bind_eq_some_iff.mp p5
    obtain ⟨rs,refs,eq⟩ := Option.bind_eq_some_iff.mp p6
    cases Option.some.inj eq
    have inv := terms_correct m roots mask walk
    exact ⟨m.extendsGraph.trans inv.growth,gather (HOLNativeReachable.compute_spec mask).2.1 inv refs⟩


/-- Every returned root maps the entire original HOL syntax to the simultaneous
type substitution. Source and target syntax are read only in this theorem. -/
theorem substituteTypes_sound {g out : Graph} {es : Maplets} {roots result : List Id}
    (ok : substituteTypes g es roots = some (out,result)) :
    Extends g out ∧ List.Forall₂ (TermImage g es out) roots result := by
  by_cases empty : es = []
  · subst es
    obtain ⟨_,_,p1⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,p2⟩ := Option.bind_eq_some_iff.mp p1
    have eq : (g,roots) = (out,result) := by simpa using p2
    cases eq
    exact ⟨.refl _,sameRoots g roots⟩
  · obtain ⟨ext,traces⟩ := substituteTypes_trace empty ok
    exact ⟨ext,traces.imp (fun _ _ tr => tr.image)⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.TypeInstantiation
