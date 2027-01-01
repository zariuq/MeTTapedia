module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedOrderedGuard
public import Mettapedia.GSLT.Compilation.EvaluationGuardedRootEmission
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
import all Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

/-! # The whole ordered menu of an installed guarded root

The installed block contains the source wrappers in order and one private
return. Filtering the two tables retains their original indices. The
wrappers preserve the guest rule names and child proofs, and the return
has no guest occurrence.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open EvaluationStructuralValues
open Administration (ControlShape possibleHead possibleHead_of_matchRule)
open Control.LocalStrategy (candidateAt)
open ConstructorEquality (Object)
open ConstructorEquality.Wire (signature)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight sourceListHeight)
open Installation (combined rootRows guardRow childReceipt)
open EvaluationPremiseMachine (table run_word)
open private canonical from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
open private child_height positive from Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

private def indexed (l : LanguageDef.Source) (test : RewriteRule → Bool) :=
  l.rewrites.zipIdx.filter (fun row => test row.1)

private theorem indexed_rows (l : LanguageDef.Source) (test : RewriteRule → Bool) :
    (indexed l test).map Prod.fst = l.rewrites.filter test := by
  symm
  rw [←List.zipIdx_map_fst 0 l.rewrites,List.filter_map]
  rfl

private theorem indexed_find {l test r i} (seen : (r,i) ∈ indexed l test) :
    l.rewrites[i]? = some r :=
  List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp seen).1

private abbrev guestRows (p : EvaluationLocalWords.Program) (h : Physical.Header) :=
  indexed p.presentation (candidateAt h.label)
private abbrev stageRows (p : EvaluationLocalWords.Program) (packet : Wire.Packet) (stage : String) (h : Physical.Header) :=
  indexed (combined p.presentation packet) (fun r => (ControlShape.first stage h.label).admits r.left)

private structure RootBlock (p : EvaluationLocalWords.Program) (mode : String) (packet : Wire.Packet) (h : Physical.Header) where
  site : NativeRootFallback.Site p mode h.label
  selected : NativeRootFallback.site p mode h.label = .ok site
  fields : List String
  signature_ : signature p.presentation h.label = some (h.sort,fields)
  arity : fields.length = h.arity
  count : (stageRows p packet site.stage h).length = (guestRows p h).length + 1
  paired : ∀ x y, (x,y) ∈ (guestRows p h).zip (stageRows p packet site.stage h) →
    Installation.hit site.stage h.sort x.1 y.1 = true
  last : ((stageRows p packet site.stage h).drop (guestRows p h).length).map Prod.fst =
    [guardRow site.stage h.sort h.label fields]

private theorem root_block {p mode packet} (s : Installation.Installed p mode packet)
    {h : Physical.Header} (linked : h ∈ s.service.links) : Nonempty (RootBlock p mode packet h) := by
  have ok := s.roots h linked
  cases atSite : NativeRootFallback.site p mode h.label with
  | error _ => simp [rootRows,atSite,Id.run] at ok
  | ok site =>
    cases typed : signature p.presentation h.label with
    | none => simp [rootRows,atSite,typed,Id.run] at ok
    | some shape =>
      obtain ⟨sort,fields⟩ := shape
      simp only [rootRows,atSite,typed,Id.run] at ok
      let src := p.presentation.rewrites.filter (candidateAt h.label)
      let dst := packet.table.rows.filter (fun r => (ControlShape.first site.stage h.label).admits r.left)
      change (sort == h.sort && site.constructor.category == sort && fields.length == h.arity &&
        site.frames (combined p.presentation packet) && dst.length == src.length + 1 &&
        (src.zip dst).all (fun (r,w) => Installation.hit site.stage sort r w) &&
        dst.drop src.length == [guardRow site.stage sort h.label fields]) = true at ok
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨same,siteSort⟩,len⟩,frames⟩,count⟩,pairs⟩,last⟩ := ok
      subst sort
      have source := indexed_rows p.presentation (candidateAt h.label)
      have physical := indexed_rows (combined p.presentation packet) (fun r =>
        (ControlShape.first site.stage h.label).admits r.left)
      have count' := congrArg List.length source
      have count'' := congrArg List.length physical
      simp only [List.length_map] at count' count''
      refine ⟨⟨site,atSite,fields,typed,len,count''.trans (count.trans (congrArg (· + 1) count'.symm)),?_,?_⟩⟩
      · intro x y member
        have maps : (x.1,y.1) ∈ ((guestRows p h).map Prod.fst).zip
            ((stageRows p packet site.stage h).map Prod.fst) := by
          rw [List.zip_map]
          exact List.mem_map_of_mem member
        rw [source,physical] at maps
        exact List.all_eq_true.mp pairs _ maps
      · rw [List.map_drop,physical,count']
        exact last

private theorem guest_candidate (head : String) (xs : List Pattern) (r : RewriteRule) (b : Match.Bindings)
    (matched : b ∈ matchRule r (.apply head xs)) : candidateAt head r = true := by
  have headOK := possibleHead_of_matchRule matched
  cases left : r.left <;> simp [candidateAt,left,possibleHead] at headOK ⊢
  assumption

private theorem compare_prefix {α β γ : Type} (src : List α) (dst : List β)
    (enough : src.length ≤ dst.length) (f : α → List γ) (g : β → List γ)
    (pairs : ∀ a b, (a,b) ∈ src.zip dst → g b = f a) :
    (dst.take src.length).flatMap g = src.flatMap f := by
  induction src generalizing dst with
  | nil => rfl
  | cons a xs ih =>
    cases dst with
    | nil => simp at enough
    | cons b ys =>
      have head := pairs a b List.mem_cons_self
      simp only [List.length_cons,List.take_succ_cons,List.flatMap_cons,head]
      rw [ih ys (Nat.le_of_succ_le_succ enough) (fun a b mem => pairs a b (List.mem_cons_of_mem _ mem))]

abbrev RootReceipt := Option String × (List Witness × Pattern)

def publicRootName (h : Physical.Header) (label : String) : Option String :=
  if label = Wire.missName h.label then none else some label

def placeRoot (sort : String) (k : Pattern) (e : RootReceipt) : RootReceipt :=
  (e.1,(e.2.1,.apply (NativeTable.layout.eval sort) [e.2.2,k]))

def rootOccurrences (p : EvaluationLocalWords.Program) (sort : String) (t k : Pattern) : List RootReceipt :=
  ((EvaluationPremiseMachine.run (table p.presentation) t).map (namedReceipt p.presentation some)).map (placeRoot sort k)

def rootResults (p : EvaluationLocalWords.Program) (h : Physical.Header) (t k : Pattern) : List RootReceipt :=
  let guest := EvaluationPremiseMachine.run (table p.presentation) t
  if guest.isEmpty then [(none,([], .apply (NativeTable.layout.ret h.sort) [t,k]))]
  else rootOccurrences p h.sort t k

private theorem childResult (e : Witness × Pattern) : (childReceipt e).2 = e.2 := by
  obtain ⟨w,t⟩ := e
  cases w <;> rfl

private def observedRow (env : Engine.RelationEnv) (lang : LanguageDef.Source) (at_ : Pattern) (fuel : Nat)
    (visible : String → Option String) (e : RewriteRule × Nat) :=
  (scopedRow (readAt env lang fuel) at_ e.2 e.1).map (namedReceipt lang visible)

/-- Root attempts with and without a guarded return share the same ordered
prefix of guest occurrences. Only the suffix is administrative. -/
private theorem emitted_prefix {p mode packet} (installed : Installation.Installed p mode packet)
    (h : Physical.Header) (stage : String) (visible : String → Option String)
    (retained : ∀ r ∈ p.presentation.rewrites, visible r.name = some r.name)
    (xs : List Pattern) (typed : Object (signature p.presentation) h.sort (.apply h.label xs)) (k : Pattern)
    (count : (guestRows p h).length ≤ (stageRows p packet stage h).length)
    (paired : ∀ x y, (x,y) ∈ (guestRows p h).zip (stageRows p packet stage h) →
      Installation.hit stage h.sort x.1 y.1 = true) :
    let env := provider p.presentation installed.service.links
    let code := combined p.presentation packet
    let t := Pattern.apply h.label xs
    let before := Pattern.apply stage [t,k]
    (menu env code before).map (namedReceipt code visible) =
      rootOccurrences p h.sort t k ++ ((stageRows p packet stage h).drop (guestRows p h).length).flatMap
        (observedRow env code before (height before - 1) visible) := by
  intro env code t
  let before := Pattern.apply stage [t,k]
  let fuel := height before - 1
  let src := guestRows p h
  let dst := stageRows p packet stage h
  let f := fun (e : RewriteRule × Nat) =>
    ((rowAnswers .empty p.presentation (stepsAt .empty p.presentation fuel) t e.2 e.1).map
      (namedReceipt p.presentation some)).map (placeRoot h.sort k)
  let g := observedRow env code before fuel visible
  have depth : fuel + 1 = height before := by
    have pos := positive before.eraseBinderMetadata
    dsimp [fuel,height]
    omega
  have room : sourceHeight t ≤ fuel + 1 := by
    rw [depth]
    change sourceHeight t ≤ sourceListHeight [t.eraseBinderMetadata,k.eraseBinderMetadata] + 1
    have clean : t.eraseBinderMetadata = t :=
      Pattern.eraseBinderMetadata_eq_self_of_canonical (canonical (Installation.typed_ground typed))
    rw [clean]
    exact (child_height (List.mem_cons_self : t ∈ [t,k.eraseBinderMetadata])).trans (Nat.le_succ _)
  have sourceMenu : EvaluationPremiseMachine.run (table p.presentation) t = src.flatMap (fun e => rowAnswers .empty p.presentation
      (stepsAt .empty p.presentation fuel) t e.2 e.1) := by
    exact (run_word p.presentation .empty installed.service.program.admitted t _ room).trans
      (stepsAt_select .empty p.presentation fuel t _ (guest_candidate h.label xs))
  have nativeMenu : menu env code before = dst.flatMap (fun e => scopedRow (readAt env code fuel) before e.2 e.1) := by
    unfold menu
    rw [←depth]
    exact explore_select env code fuel before _ (fun r b matched =>
      (ControlShape.first stage h.label).admits_of_reading r xs k (i := .schematic) matched)
  have hits : (dst.take src.length).flatMap g = src.flatMap f := by
    apply compare_prefix src dst count
    rintro ⟨r,i⟩ ⟨w,j⟩ seen
    have hit := paired (r,i) (w,j) seen
    have srcFound := indexed_find (List.of_mem_zip seen).1
    have dstFound := indexed_find (List.of_mem_zip seen).2
    have name_eq : visible w.name = some r.name := by
      obtain ⟨a,b,_,srcRead,dstRead,wrap⟩ := Installation.hit_checked hit
      have names := wrap.1
      rw [arm_rule dstRead,arm_rule srcRead] at names
      change w.name = r.name at names
      exact names ▸ retained r (List.mem_of_getElem? srcFound)
    dsimp only [f,g,observedRow]
    rw [ordered_hit installed hit t k typed env fuel j,
      named_row _ _ _ _ _ dstFound,named_row _ _ _ _ _ srcFound,name_eq]
    have named := congrArg (List.map (fun e => (some r.name,e))) (paired_answers installed hit t k typed fuel i j)
    simpa only [List.map_map,Function.comp_def,placeRoot,childResult] using named
  have sources : src.flatMap f = rootOccurrences p h.sort t k := by
    rw [rootOccurrences,sourceMenu,List.map_flatMap,List.map_flatMap]
  change (menu env code before).map (namedReceipt code visible) = rootOccurrences p h.sort t k ++
    (dst.drop src.length).flatMap g
  rw [nativeMenu,List.map_flatMap]
  change dst.flatMap g = _
  conv_lhs => rw [←List.take_append_drop src.length dst,List.flatMap_append]
  rw [hits,sources]

private theorem RootBlock.exact {p mode packet h} (block : RootBlock p mode packet h)
    (installed : Installation.Installed p mode packet) (linked : h ∈ installed.service.links)
    (xs : List Pattern) (typed : Object (signature p.presentation) h.sort (.apply h.label xs)) (k : Pattern) :
    let env := provider p.presentation installed.service.links
    let code := combined p.presentation packet
    let t := Pattern.apply h.label xs
    (menu env code (.apply block.site.stage [t,k])).map (namedReceipt code (publicRootName h)) =
      rootResults p h t k := by
  intro env code t
  let before := Pattern.apply block.site.stage [t,k]
  let fuel := height before - 1
  let src := guestRows p h
  let dst := stageRows p packet block.site.stage h
  let rawAnswers := EvaluationPremiseMachine.run (table p.presentation) t
  let g := observedRow env code before fuel (publicRootName h)
  have guardFresh : Wire.missName h.label ∉ p.presentation.rewrites.map RewriteRule.name := by
    apply installed.privateNames
    exact installed.service.named.mem_iff.mpr (List.mem_map_of_mem linked)
  have retained (r) (mem : r ∈ p.presentation.rewrites) : publicRootName h r.name = some r.name := by
    have different : r.name ≠ Wire.missName h.label := fun eq => guardFresh (eq ▸ List.mem_map_of_mem mem)
    simp [publicRootName,different]
  have miss : (dst.drop src.length).flatMap g =
      if rawAnswers.isEmpty then [(none,([], .apply (NativeTable.layout.ret h.sort) [t,k]))] else [] := by
    obtain ⟨⟨row,j⟩,sole,isGuard⟩ := List.map_eq_singleton_iff.mp block.last
    change (dst.drop src.length) = _ at sole
    have inDrop : (row,j) ∈ dst.drop src.length := sole.symm ▸ List.mem_cons_self
    have found := indexed_find (List.mem_of_mem_drop inDrop)
    obtain rfl : row = guardRow block.site.stage h.sort h.label block.fields := isGuard
    have shape : xs.length = block.fields.length := by
      cases typed with
      | app decl children =>
        have eq := (Prod.mk.inj (Option.some.inj (decl.symm.trans block.signature_))).2
        exact children.length.trans (congrArg List.length eq)
    have servesGuard : serves p.presentation installed.service.links (Wire.relationName h.sort) t = true :=
      serves_iff.mpr ⟨h,linked,rfl,by simp [Physical.Header.accepts,t,shape,block.arity],typed⟩
    have reply : env.tuples (Wire.relationName h.sort) [t] =
        if rawAnswers.isEmpty then [[t]] else [] := by simp [env,provider,servesGuard,rawAnswers]
    rw [sole,List.flatMap_singleton]
    dsimp only [g,observedRow]
    rw [ordered_guard env code block.site.stage h.sort h.label block.fields xs k fuel j _ reply,
      named_row _ _ _ _ _ found]
    have hidden : publicRootName h (guardRow block.site.stage h.sort h.label block.fields).name = none := by
      simp [publicRootName,guardRow]
    rw [hidden]
    have named := congrArg (List.map (fun v => ((none : Option String),v)))
      (guard_answers env code (stepsAt env code fuel) block.site.stage h.sort h.label block.fields xs shape k j _ reply)
    cases empty : rawAnswers.isEmpty <;> simpa [List.map_map,Function.comp_def,empty] using named
  have agreed := emitted_prefix installed h block.site.stage (publicRootName h) retained xs typed k
    (block.count ▸ Nat.le_succ _) block.paired
  change (menu env code before).map (namedReceipt code (publicRootName h)) = _
  rw [agreed]
  change rootOccurrences p h.sort t k ++ (dst.drop src.length).flatMap g = rootResults p h t k
  rw [miss]
  cases empty : rawAnswers.isEmpty with
  | false => simp [rootResults,rawAnswers,empty]
  | true =>
    have absent := List.isEmpty_iff.mp empty
    have runEmpty : EvaluationPremiseMachine.run (table p.presentation) t = [] := absent
    simp [rootResults,rootOccurrences,runEmpty]

/-- Ordinary roots preserve every proof occurrence and leave an empty
menu empty. Their qualification does not require a closed-return clause. -/
theorem ordered_ordinary_root {p mode packet} (installed : Installation.Installed p mode packet)
    (h : Physical.Header) (stage : String) (xs : List Pattern)
    (typed : Object (signature p.presentation) h.sort (.apply h.label xs)) (k : Pattern)
    (count : (packet.table.rows.filter (fun r => (ControlShape.first stage h.label).admits r.left)).length =
      (p.presentation.rewrites.filter (candidateAt h.label)).length)
    (pairs : ((p.presentation.rewrites.filter (candidateAt h.label)).zip
      (packet.table.rows.filter (fun r => (ControlShape.first stage h.label).admits r.left))).all
        (fun (r,w) => Installation.hit stage h.sort r w) = true) :
    let env := provider p.presentation installed.service.links
    let code := combined p.presentation packet
    let t := Pattern.apply h.label xs
    (menu env code (.apply stage [t,k])).map (namedReceipt code some) = rootOccurrences p h.sort t k := by
  let dst := stageRows p packet stage h
  let src := guestRows p h
  have source := indexed_rows p.presentation (candidateAt h.label)
  have physical := indexed_rows (combined p.presentation packet) (fun r => (ControlShape.first stage h.label).admits r.left)
  have same : dst.length = src.length := by
    simpa only [List.length_map] using (congrArg List.length physical).trans (count.trans (congrArg List.length source).symm)
  have paired x y (mem : (x,y) ∈ src.zip dst) : Installation.hit stage h.sort x.1 y.1 = true := by
    have found : (x.1,y.1) ∈ (src.map Prod.fst).zip (dst.map Prod.fst) := by
      rw [List.zip_map]; exact List.mem_map_of_mem mem
    rw [show src.map Prod.fst = _ from source,show dst.map Prod.fst = _ from physical] at found
    exact List.all_eq_true.mp pairs _ found
  have rest : dst.drop src.length = [] := List.drop_of_length_le same.le
  change (stageRows p packet stage h).drop (guestRows p h).length = [] at rest
  simpa only [rest,List.flatMap_nil,List.append_nil] using
    emitted_prefix installed h stage some (fun _ _ => rfl) xs typed k same.ge paired

theorem emitted_ordinary_root {p mode packet} (installed : Installation.Installed p mode packet)
    (h : Physical.Header) (stage : String) (xs : List Pattern)
    (typed : Object (signature p.presentation) h.sort (.apply h.label xs)) (k : Pattern)
    {before after_ : List RewriteRule}
    (rows : packet.table.rows = before ++ Installation.emitRootHits installed.service.program stage h.sort h.label ++ after_)
    (earlier : before.filter (fun r => (ControlShape.first stage h.label).admits r.left) = [])
    (later : after_.filter (fun r => (ControlShape.first stage h.label).admits r.left) = []) :
    let env := provider p.presentation installed.service.links
    let code := combined p.presentation packet
    let t := Pattern.apply h.label xs
    (menu env code (.apply stage [t,k])).map (namedReceipt code some) = rootOccurrences p h.sort t k := by
  have selected : packet.table.rows.filter (fun r => (ControlShape.first stage h.label).admits r.left) =
      Installation.emitRootHits installed.service.program stage h.sort h.label := by
    rw [rows,List.filter_append,List.filter_append,earlier,later,Installation.emitRootHits_select]
    simp
  have ⟨len,paired⟩ := Installation.emitRootHits_checks installed.service.program stage h.sort h.label
  exact ordered_ordinary_root installed h stage xs typed k (selected ▸ len) (selected ▸ paired)

/-- Every target root firing is accounted for in source declaration order.
The only administrative receipt is the unchanged return on an empty
guest menu. Duplicate child proofs remain distinct list elements. -/
theorem _root_.Mettapedia.GSLT.Compilation.ClosedPremises.Installation.Installed.ordered_root
    {p mode packet} (installed : Installation.Installed p mode packet)
    {h : Physical.Header} (linked : h ∈ installed.service.links)
    {site : NativeRootFallback.Site p mode h.label}
    (selected : NativeRootFallback.site p mode h.label = .ok site) (xs : List Pattern)
    (typed : Object (signature p.presentation) h.sort (.apply h.label xs)) (k : Pattern) :
    (menu (provider p.presentation installed.service.links) (combined p.presentation packet)
      (.apply site.stage [.apply h.label xs,k])).map
        (namedReceipt (combined p.presentation packet) (publicRootName h)) =
      rootResults p h (.apply h.label xs) k := by
  obtain ⟨block⟩ := root_block installed linked
  have same := Except.ok.inj (selected.symm.trans block.selected)
  rw [same]
  exact block.exact installed linked xs typed k

/-- The reachability observer sees the support of the same installed root
menu certified for ordered, proof-relevant observation. -/
theorem _root_.Mettapedia.GSLT.Compilation.ClosedPremises.Installation.Installed.root_successors
    {p mode packet} (installed : Installation.Installed p mode packet)
    {h : Physical.Header} (linked : h ∈ installed.service.links)
    {site : NativeRootFallback.Site p mode h.label}
    (selected : NativeRootFallback.site p mode h.label = .ok site) (xs : List Pattern)
    (typed : Object (signature p.presentation) h.sort (.apply h.label xs)) (k : Pattern) :
    successors p packet installed.service.links (.apply site.stage [.apply h.label xs,k]) =
      ((rootResults p h (.apply h.label xs) k).map (fun r => r.2.2)).toFinset := by
  unfold successors
  rw [←installed.ordered_root linked selected xs typed k,List.map_map]
  simp only [namedReceipt,Function.comp_def,childResult]

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference
