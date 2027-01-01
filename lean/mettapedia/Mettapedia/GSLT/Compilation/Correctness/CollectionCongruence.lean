module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionReplay

/-!
# Single-member calls with a collection remainder

An ordinary request steps one member. The outer rule can select
different operations on its two sides. The child sees the selected
occurrence and the result is put before the very same remainder.
Only vectors force that occurrence to have been first.

The element and the other members are arbitrary open patterns.
Their binders remain in their ambient context throughout the call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections.Congruence

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedOccurrences (Sites)
open TypedOccurrences.WithTyping (Assigned Ports)
open TypedFirings (Fires compile Typing visits portVisits childVisits)

def wrap (head : Option String) (p : Pattern) := head.elim p fun f => .apply f [p]

def value (head : Option String) (k : CollType) (xs : List Pattern) :=
  wrap head (.collection k xs none)

structure Clause where
  kind : CollType
  x : String
  y : String
  rest : String
  xy : x ≠ y
  xr : x ≠ rest
  yr : y ≠ rest

namespace Clause

variable (c : Clause) (name : String) (ctx : List (String × TypeExpr)) (f g : Option String)

def rule : RewriteRule :=
  ⟨name,ctx,[.congruence (.fvar c.x) (.fvar c.y)],
    wrap f (.collection c.kind [.fvar c.x] (some c.rest)),
    wrap g (.collection c.kind [.fvar c.y] (some c.rest)),none⟩

def initial (x : Pattern) (tail : List Pattern) : Bindings :=
  [(c.rest,.collection c.kind tail none),(c.x,x)]

def final (x y : Pattern) (tail : List Pattern) : Bindings :=
  (c.y,y) :: c.initial x tail

def proof (ordinal : Nat) (x y : Pattern) (tail : List Pattern) (w : Witness) : Witness :=
  .rule ordinal (c.initial x tail) [.premiseStep w y [(c.y,y)] (c.final x y tail)]

private theorem read (x : String) (path : List Nat) (v : Pattern) :
    Inputs.schematic.leftValue (c.rule name ctx f g) x path 0 v = some v := by
  let p := (c.rule name ctx f g).left
  have free : binderFree p = true := by cases f <;> rfl
  change moveBVars 0 ((captureDepth x 0 p).getD 0) v = some v
  cases h : captureDepth x 0 p with
  | none => simp [moveBVars,Substitution.liftBVars_zero]
  | some d =>
    have zero := captureDepth_of_binderFree x 0 p free d h
    simp [zero,moveBVars,Substitution.liftBVars_zero]

/-- Every occurrence contributes a binding in the unordered case,
including two occurrences with equal members and equal remainders. -/
theorem enumerated (xs : List Pattern) :
    Inputs.schematic.matchLeft (c.rule name ctx f g) (value f c.kind xs) =
      (if c.kind = .vec then xs.zipIdx.take 1 else xs.zipIdx).map
        (fun z => c.initial z.1 (xs.eraseIdx z.2)) := by
  have distinct := beq_eq_false_iff_ne.mpr c.xr
  let r := c.rule name ctx f g
  have reading := c.read name ctx f g
  have inner (path : List Nat) :
      matchPatternReading Inputs.schematic.equality (Inputs.schematic.leftValue r) path 0
        (.collection c.kind [.fvar c.x] (some c.rest)) (.collection c.kind xs none) =
      (if c.kind = .vec then xs.zipIdx.take 1 else xs.zipIdx).map
        (fun z => c.initial z.1 (xs.eraseIdx z.2)) := by
    by_cases vec : c.kind = .vec
    · cases xs <;> simp [matchPatternReading,vec,matchArgsReading,readBinding,r,reading,
        initial,mergeBindingsWith,List.find?,distinct]
    · simp [matchPatternReading,vec,matchBagReading,readBinding,r,reading,
        initial,mergeBindingsWith,List.find?,distinct,← List.map_eq_flatMap]
  cases f with
  | none => exact inner []
  | some op =>
    change matchPatternReading _ (Inputs.schematic.leftValue r) [] 0
      (.apply op [.collection c.kind [.fvar c.x] (some c.rest)])
      (.apply op [.collection c.kind xs none]) = _
    rw [matchPatternReading]
    simp [matchArgsReading,inner,mergeBindingsWith]

theorem matched (xs : List Pattern) (bs : Bindings) :
    bs ∈ Inputs.schematic.matchLeft (c.rule name ctx f g) (value f c.kind xs) ↔
      ∃ (i : Nat) (h : i < xs.length), (c.kind = .vec → i = 0) ∧
        bs = c.initial xs[i] (xs.eraseIdx i) := by
  rw [enumerated,List.mem_map]
  by_cases vec : c.kind = .vec
  · cases xs <;> simp [vec,eq_comm]
  · simp only [vec,↓reduceIte,IsEmpty.forall_iff,true_and]
    constructor
    · rintro ⟨⟨x,i⟩,mem,rfl⟩
      obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)
      exact ⟨i,h,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨(_,i),List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h),rfl⟩

private theorem sites_eq :
    Inputs.schematic.sites (c.rule name ctx f g) =
      .apply "" [(c.rule name ctx f g).left,.fvar c.x,.multiLambda 0 [] (.fvar c.y)] := by
  cases f <;> simp [Inputs.sites,Inputs.sitesOf,dependencySites,rule,wrap,Inputs.inputSites,
    stepEndpoints,Pattern.freeFvarNames,premiseSites,stepDepth,inPlaceDepth,captureDepth,captureDepthList]

private theorem depths :
    let here := Inputs.schematic.sites (c.rule name ctx f g)
    captureDepth c.x 0 here = some 0 ∧ captureDepth c.y 0 here = some 0 ∧
      captureDepth c.rest 0 here = some 0 := by
  rw [sites_eq]
  cases f <;> simp [captureDepth,captureDepthList,rule,wrap,c.xy,c.xr,Ne.symm c.yr]

variable (x y : Pattern) (tail : List Pattern)

private theorem known (after : Bindings) :
    Inputs.schematic.enter? (c.initial x tail) (.fvar c.x) after = some (c.initial x tail) := by
  simp [Inputs.enter?,Inputs.missing,Inputs.additions,Pattern.freeFvarNames,initial,
    Bindings.lookup,List.find?,beq_eq_false_iff_ne.mpr (Ne.symm c.xr),mergeBindings]

private theorem return_merge :
    Inputs.schematic.combine (c.initial x tail) [(c.y,y)] = some (c.final x y tail) := by
  simp [Inputs.combine,initial,final,mergeBindingsWith,List.find?,beq_eq_false_iff_ne.mpr c.xy,
    beq_eq_false_iff_ne.mpr (Ne.symm c.yr)]

private theorem spliced : tail.mapM (moveBVars 0 0) = some tail := by
  induction tail with
  | nil => rfl
  | cons a xs ih => rw [List.mapM_cons,ih]; simp [moveBVars,Substitution.liftBVars_zero]

theorem output :
    ruleReduct? (c.rule name ctx f g) (c.final x y tail) .schematic =
      some (value g c.kind (y :: tail)) := by
  obtain ⟨_,out,rest⟩ := c.depths name ctx f g
  let r := c.rule name ctx f g
  let here := Inputs.schematic.sites r
  have elem : applyBindingsMoved? here (c.final x y tail) 0 (.fvar c.y) = some y := by
    simp [applyBindingsMoved?,final,here,r,out,moveBVars,Substitution.liftBVars_zero]
  have rem : restSpliceMoved? here (c.final x y tail) 0 c.kind (some c.rest) =
      some (tail,none) := by
    simp [restSpliceMoved?,initial,final,List.find?,c.yr,here,r,rest,spliced]
  change applyBindingsMoved? here (c.final x y tail) 0
    (wrap g (.collection c.kind [.fvar c.y] (some c.rest))) = _
  cases g <;> simp [wrap,value,applyBindingsMoved?_apply,applyBindingsMoved?_collection,
    applyBindingsMovedList?_cons,applyBindingsMovedList?_nil,elem,rem]

private theorem level :
    Inputs.schematic.level (Inputs.schematic.start (c.rule name ctx f g))
      (.congruence (.fvar c.x) (.fvar c.y)) = 0 := by
  change (captureDepth c.x 0 (Inputs.schematic.sites (c.rule name ctx f g))).getD 0 = 0
  rw [(c.depths name ctx f g).1]; rfl

private theorem request (after : Bindings) :
    Inputs.schematic.request? (Inputs.schematic.start (c.rule name ctx f g))
      (c.initial x tail) 0 (.fvar c.x) after = some x := by
  rw [Inputs.request?,c.known]
  change applyBindingsMoved? (Inputs.schematic.sites (c.rule name ctx f g))
    (c.initial x tail) 0 (.fvar c.x) = some x
  simp [applyBindingsMoved?,initial,List.find?,beq_eq_false_iff_ne.mpr (Ne.symm c.xr),
    (c.depths name ctx f g).1,moveBVars,Substitution.liftBVars_zero]

private theorem reply (after : Bindings) :
    Inputs.schematic.outputs (Inputs.schematic.start (c.rule name ctx f g))
      0 (.fvar c.y) y (some after) = [[(c.y,y)]] := by
  change readBinding (Inputs.atBinding (Inputs.schematic.sites (c.rule name ctx f g))) c.y [] 0 y = _
  simp [readBinding,Inputs.atBinding,(c.depths name ctx f g).2.1,moveBVars,Substitution.liftBVars_zero]

private theorem finish (after : Bindings) :
    Inputs.schematic.resolve? (c.initial x tail) (.fvar c.x) [(c.y,y)] after =
      some (c.final x y tail) := by
  rw [Inputs.resolve?,c.known]
  exact c.return_merge x y tail

variable {l : LanguageDef.Source} {S : Sites l} {env : RelationEnv} {T : Typing} {Γ : List TypeExpr}
  {a : TypeExpr} {vs : List S.Site} {ws : List Witness} {after : Bindings}
  {locals : TypedOccurrences.Context}

private theorem call_iff :
    (∃ h : Ports env l S T Γ (Inputs.schematic.start (c.rule name ctx f g)) locals
      (c.initial x tail) (c.rule name ctx f g).premises [.call [] a a] ws after,
        portVisits h = vs) ↔
    ∃ y w, Fires (compile env S) T Γ a a x w y vs ∧
      ws = [.premiseStep w y [(c.y,y)] (c.final x y tail)] ∧ after = c.final x y tail ∧
      Assigned T Γ locals after ∧ TypedOccurrences.Residual T Γ locals after := by
  constructor
  · rintro ⟨h,order⟩
    cases h with
    | cons mid head typed more =>
      cases more
      rename_i values
      cases head with
      | @call _ _ _ _ _ _ s t request reply _ matched _ _ w ends _ _ sent child received merged =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ends)
        rw [c.level,c.request] at sent
        cases sent
        rw [c.level,c.known,c.reply,List.mem_singleton] at received
        subst matched
        rw [c.finish] at merged
        cases merged
        simp only [portVisits,childVisits,List.append_nil] at order
        exact ⟨_,_,TypedFirings.exact_trace.mpr ⟨child,order⟩,rfl,rfl,typed,TypedOccurrences.fillers_iff.mp ⟨values⟩⟩
  · rintro ⟨y,w,hit,rfl,rfl,typed,complete⟩
    obtain ⟨values⟩ := TypedOccurrences.fillers_iff.mpr complete
    obtain ⟨child,rfl⟩ := TypedFirings.exact_trace.mp hit
    refine ⟨.cons (c.final x y tail)
      (.call (s := .fvar c.x) (t := .fvar c.y) (request := x) rfl
        (.ordinary _ _ _ _ _ List.suffix_rfl) (c.level name ctx f g).symm ?_ child ?_
        (c.finish x y tail _)) typed (.nil values),?_⟩
    · rw [c.level,c.request]
    · rw [c.level,c.known,c.reply]; exact List.mem_cons_self
    · simp only [portVisits,childVisits,List.append_nil]

variable {s : S.Site} {A B : TypeExpr} {xs : List Pattern} {w : Witness} {t : Pattern}

/-- An exact decomposition of a compiled firing. The child retains its
proof and all its own visits. Both assignments and both outer endpoints
must typecheck, including the captured remainder. Every additional
parameter must have a value in the final scope. -/
theorem fires_iff (row : S.rule s = c.rule name ctx f g)
    (demand : (S.formation s).premises = [.call [] a a]) :
    Fires (compile env S) T Γ A B (value f c.kind xs) w t (s :: vs) ↔
      A = (S.formation s).input ∧ B = (S.formation s).output ∧
      T Γ (value f c.kind xs) A ∧ T Γ t B ∧
      ∃ (i : Nat) (h : i < xs.length) (y : Pattern) (child : Witness),
        (c.kind = .vec → i = 0) ∧
        Fires (compile env S) T Γ a a xs[i] child y vs ∧
        w = c.proof (S.index s).val xs[i] y (xs.eraseIdx i) child ∧
        t = value g c.kind (y :: xs.eraseIdx i) ∧
        Assigned T Γ (S.formation s).locals (c.initial xs[i] (xs.eraseIdx i)) ∧
        Assigned T Γ (S.formation s).locals (c.final xs[i] y (xs.eraseIdx i)) ∧
        TypedOccurrences.Residual T Γ (S.formation s).locals (c.final xs[i] y (xs.eraseIdx i)) := by
  rw [TypedFirings.exact_trace]
  constructor
  · rintro ⟨tr,order⟩
    cases tr with
    | @rule i _ _ _ initial final proofs source matched entered children made target =>
      obtain ⟨rfl,seen⟩ := List.cons.inj order
      rw [row,c.matched] at matched
      obtain ⟨j,h,pos,bindings⟩ := matched
      subst initial
      have ports : ∃ cs : Ports env l S T Γ (Inputs.schematic.start (S.rule i))
          (S.formation i).locals (c.initial xs[j] (xs.eraseIdx j))
          (S.rule i).premises (S.formation i).premises proofs final, portVisits cs = vs :=
        ⟨children,seen⟩
      rw [row,demand,c.call_iff] at ports
      obtain ⟨z,child,fired,rfl,rfl,typed⟩ := ports
      rw [row,c.output] at made
      exact ⟨rfl,rfl,source,target,j,h,z,child,pos,fired,rfl,(Option.some.inj made).symm,entered,typed⟩
  · rintro ⟨rfl,rfl,source,target,i,h,z,child,pos,hit,rfl,rfl,entered,typed⟩
    let bs := c.initial xs[i] (xs.eraseIdx i)
    let done := c.final xs[i] z (xs.eraseIdx i)
    let steps := [Witness.premiseStep child z [(c.y,z)] done]
    have ports : ∃ cs : Ports env l S T Γ (Inputs.schematic.start (S.rule s))
        (S.formation s).locals bs (S.rule s).premises (S.formation s).premises steps done,
        portVisits cs = vs := by
      rw [row,demand]
      exact (c.call_iff name ctx f g xs[i] (xs.eraseIdx i)).mpr ⟨z,child,hit,rfl,rfl,typed⟩
    obtain ⟨children,seen⟩ := ports
    unfold proof
    refine ⟨.rule (sites := S) s (initial := bs) (final := done) (proofs := steps)
      source ?_ entered children ?_ target,?_⟩
    · rw [row,c.matched]
      exact ⟨i,h,pos,rfl⟩
    · rw [row]
      exact c.output name ctx f g xs[i] z (xs.eraseIdx i)
    · exact congrArg (List.cons s) seen

open CollectionViews (Choice)

variable {base : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}

def label (i : Choice base) := i.map fun u => (base.terms.get u).label

private theorem named {i : Choice base} (ok : i ∈ CollectionViews.candidates base c.kind) :
    CollectionViews.select (l := base) c.kind i = .ok (label i) := by
  cases i with
  | none => rfl
  | some i => exact CollectionViews.select_iff.mpr ⟨ok,rfl⟩

private theorem pair {cs : List (Choice base)}
    (ok : cs ∈ CollectionViews.choices base (body (c.rule name ctx none none))) :
    ∃ i j, cs = [i,j] ∧ i ∈ CollectionViews.candidates base c.kind ∧
        j ∈ CollectionViews.candidates base c.kind := by
  have kinds : CollectionViews.kinds (body (c.rule name ctx none none)) = [c.kind,c.kind] := rfl
  rw [CollectionViews.choices,kinds,List.mem_sections] at ok
  cases ok with
  | cons left rest =>
    cases rest with
    | cons right more =>
      cases more
      exact ⟨_,_,rfl,left,right⟩

private theorem chosen {i j : Choice base}
    (left : i ∈ CollectionViews.candidates base c.kind)
    (right : j ∈ CollectionViews.candidates base c.kind) (ops : List GrammarRule) :
    CollectionViews.resolve (l := base) ops (body (c.rule name ctx none none)) [i,j] =
      .ok (body (c.rule name ctx (label i) (label j))) := by
  have one (u : Choice base) (us : List (Choice base))
      (given : u ∈ CollectionViews.candidates base c.kind) :
      ((CollectionViews.read base ops).choose c.kind).run (u :: us) = .ok (label u,us) := by
    change (CollectionViews.select (l := base) c.kind u).map (fun h => (h,us)) = _
    rw [c.named given]
    rfl
  simp [CollectionViews.resolve,body,rule,wrap,CollectionViews.rule,CollectionViews.premise,
    CollectionViews.term,CollectionViews.terms,List.mapM_cons,StateT.run_bind,one i _ left]
  simp only [bind,Except.bind,one j [] right]
  rfl

private theorem selected {src : RewriteRule} {cs : List (Choice base)}
    (ok : Resolved base l (c.rule name ctx none none) src cs) :
    ∃ i j, cs = [i,j] ∧ i ∈ CollectionViews.candidates base c.kind ∧
        j ∈ CollectionViews.candidates base c.kind ∧ src = c.rule name ctx (label i) (label j) := by
  obtain ⟨i,j,rfl,hi,hj⟩ := c.pair name ctx ok.placed.offered
  obtain ⟨b,read,done⟩ := ok.placed.selected
  rw [c.chosen name ctx hi hj] at read
  obtain rfl := Except.ok.inj read
  exact ⟨i,j,rfl,hi,hj,(Except.ok.inj done).symm⟩

private theorem projected_row {raw : R.code} {δ : TypedSourceContexts.Context}
    {out : RewriteRule} (h : Projected (R := R) raw δ out)
    (start : raw.source = c.rule name ctx f g) (simple : out.bindings = none)
    (ports : raw.formation.premises = [.call [] a a]) :
    out = c.rule name (ctx ++ δ) f g := by
  obtain ⟨b,_,rfl⟩ := h.inferred
  rw [start] at simple ⊢
  let d := AuthoredFormation.binding (c.rule name ctx f g) b
  have omitted : AuthoredFormation.binding (c.rule name ctx f g) b = none := by
    change d.map _ = none at simple
    exact Option.map_eq_none_iff.mp simple
  simp only [bodyAt,omitted,ports]
  rfl

variable (v : Visit base R)

/-- For an unqualified collection literal the two offered positions
determine the actual input and output heads. Each position belongs to
the notation's own declarations. The typing pass keeps those heads. -/
theorem heads (source : l.rewrites.get v.offer.position = c.rule name ctx none none)
    (simple : v.result.source.bindings = none)
    (goal : v.result.formation.premises = [.call [] a a]) :
    ∃ i j, v.offer.annotations.collections = [i,j] ∧
      i ∈ CollectionViews.candidates base c.kind ∧ j ∈ CollectionViews.candidates base c.kind ∧
      v.result.source = c.rule name (ctx ++ v.offer.annotations.extra) (label i) (label j) := by
  obtain ⟨raw,sel,_,proj,_,_,_,preserved⟩ := v.choices
  rw [source] at sel
  obtain ⟨i,j,cs,hi,hj,start⟩ := c.selected name ctx (resolved sel)
  have project := projected proj
  have arity := project.arity
  rw [start] at arity preserved
  have ports : raw.formation.premises = [.call [] a a] := by
    change raw.formation.premises.length = 1 at arity
    obtain ⟨d,hd⟩ := List.length_eq_one_iff.mp arity
    rw [hd]
    unfold demands at preserved
    rw [hd] at preserved
    exact preserved.symm.trans goal
  exact ⟨i,j,cs,hi,hj,c.projected_row name ctx _ _ project start simple ports⟩

theorem at_offer {i j : Choice base}
    (source : l.rewrites.get v.offer.position = c.rule name ctx none none)
    (simple : v.result.source.bindings = none)
    (goal : v.result.formation.premises = [.call [] a a])
    (choices : v.offer.annotations.collections = [i,j]) :
    v.result.source = c.rule name (ctx ++ v.offer.annotations.extra) (label i) (label j) := by
  obtain ⟨u,z,selected,_,_,row⟩ := c.heads name ctx v source simple goal
  obtain ⟨rfl,last⟩ := List.cons.inj (selected.symm.trans choices)
  obtain ⟨rfl,_⟩ := List.cons.inj last
  exact row

#print axioms enumerated
#print axioms fires_iff
#print axioms heads
#print axioms at_offer

end Clause

end Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections.Congruence
