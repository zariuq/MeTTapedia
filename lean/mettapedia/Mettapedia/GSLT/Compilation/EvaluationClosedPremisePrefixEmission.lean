module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseServiceEmission
public import Mettapedia.GSLT.Compilation.EvaluationGuardedSourceTyping

/-! # Emitting the raw guest prefix from sorted source rules

The raw prefix gives child requests their own constructor-level reduction
without losing source rule ordinals. Sorting and range restriction close
the constructor alphabet along every premise and result. The enclosing CEK
rules enter through disjoint control heads.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Installation
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection (FirstOrder)
open Mettapedia.OSLF.Framework.GeneralCanonicalAgreement (ruleCore)
open EvaluationMachineLowering.RootExecution (ranked rankedList)
open EvaluationMachineLowering.Administration (possibleHead)
open EvaluationStructuralValues.NativeTable (Table)
open RecursiveGuestLowering
open ConstructorEquality (Signature sortedPattern sortedArgs numbered)
open ConstructorEquality.Wire (signature)
open ConstructorEquality.Probe (sortOf)
open EvaluationPremiseMachine (Request requests? request_fields)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution (rankedList_iff)
open Mettapedia.GSLT.Compilation.ConstructorEquality.Wire (known)

private theorem sorted_children {sig : Signature} {sort : String → String} {ss : List String} {xs : List Pattern}
    (typed : sortedArgs sig sort ss xs = true) :
    ss.length = xs.length ∧ ∀ t ∈ xs, ∃ s, sortedPattern sig sort s t = true := by
  induction ss generalizing xs with
  | nil => cases xs with
    | nil => simp
    | cons h t => cases typed
  | cons s ss ih =>
    cases xs with
    | nil => cases typed
    | cons p ps =>
      obtain ⟨this,later⟩ := Bool.and_eq_true_iff.mp typed
      obtain ⟨length,children⟩ := ih later
      refine ⟨by simp [length],fun x mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨s,this⟩
      · exact children _ m

private theorem sorted_ranked {l : LanguageDef.Source} {sort : String → String} {s : String} {p : Pattern}
    (typed : sortedPattern (signature l) sort s p = true) : ranked (alphabet l) true p = true := by
  induction p using Pattern.inductionOn generalizing s with
  | hfvar _ => rfl
  | happly h xs ih =>
    cases decl : signature l h with
    | none => simp [sortedPattern,decl] at typed
    | some row =>
      obtain ⟨owner,fs⟩ := row
      have all : sortedArgs (signature l) sort fs xs = true := by
        simp only [sortedPattern,decl,Option.any_some,Bool.and_eq_true] at typed
        exact typed.2
      obtain ⟨count,positions⟩ := sorted_children all
      obtain ⟨header,inAlphabet,label,arity⟩ := Physical.header_known.mp
        (show Constructor l h xs.length from ⟨owner,fs,(List.mem_filter.mp (known decl)).1,count⟩)
      simp only [ranked,Bool.and_eq_true]
      refine ⟨List.contains_iff_mem.mpr (List.mem_map.mpr ⟨header,inAlphabet,Prod.ext label arity⟩),?_⟩
      exact (rankedList_iff xs).mpr (fun x mem => by obtain ⟨r,well⟩ := positions x mem; exact ih x mem well)
  | hbvar | hlambda | hmultiLambda | hsubst | hcollection => cases typed

private theorem flow_of_requests {l : LanguageDef.Source} {rhs : Pattern}
    (order : FirstOrder rhs) (rank : ranked (alphabet l) true rhs = true)
    (qs : List Request) (names : List String)
    (targets : ∀ q ∈ qs, FirstOrder q.target) (uses : ∀ q ∈ qs, q.input ∈ names)
    (outputs_ : freeVars rhs ⊆ names ++ outputs qs) :
    Isolation.flow (alphabet l) names (qs.map Request.premise) rhs = true := by
  induction qs generalizing names with
  | nil =>
    have covered : ∀ x ∈ freeVars rhs, names.contains x = true :=
      fun x m => List.contains_iff_mem.mpr (by simpa [outputs] using outputs_ m)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rank,order.isMatchCorrect⟩,List.all_eq_true.mpr covered⟩
  | cons q qs ih =>
    have bound : Isolation.builds (alphabet l) names (.fvar q.input) = true := by
      simp [Isolation.builds,ranked,isMatchCorrectAux,freeVars,uses q List.mem_cons_self]
    have next : Isolation.flow (alphabet l) (names ++ freeVars q.target) (qs.map Request.premise) rhs = true :=
      ih (names ++ freeVars q.target) (fun u m => targets u (List.mem_cons_of_mem _ m))
        (fun u m => List.mem_append_left _ (uses u (List.mem_cons_of_mem _ m)))
        (by simpa [outputs,List.append_assoc] using outputs_)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨bound,(targets q List.mem_cons_self).isMatchCorrect⟩,next⟩

private theorem closed_source_row {l : LanguageDef.Source} {a : Arm} (typed : SourceTyping.sortedArm l a = true) :
    Isolation.ruleClosed (alphabet l) a.rule = true := by
  obtain ⟨h,xs,left⟩ := a.head
  have rankedOutput : ranked (alphabet l) true a.rule.right = true := by
    cases decl : signature l h with
    | none => simp [SourceTyping.sortedArm,left,decl] at typed
    | some row =>
      obtain ⟨owner,ss⟩ := row
      simp only [SourceTyping.sortedArm,left,decl,Option.any_some,Bool.and_eq_true] at typed
      exact sorted_ranked typed.1.2
  have flow := flow_of_requests a.resultFO rankedOutput a.qs (freeVars a.rule.left) a.targets a.moded a.ranged
  have premiseList := (request_fields a.requests).1
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simp [a.plain],a.firstOrder.isMatchCorrect⟩,premiseList ▸ flow⟩

protected def rawNames (l : LanguageDef.Source) := numbered "CekGuest/" l.rewrites.length
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation (rawNames)

protected def emitRawRow (l : LanguageDef.Source) (r : RewriteRule) (i : Nat) : RewriteRule :=
  {r with name := GeneratedVariableNames.choose (l.rewrites.map RewriteRule.name) (rawNames l) ("CekGuest/" ++ toString i)}
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation (emitRawRow)

def emitRawRows (l : LanguageDef.Source) : List RewriteRule :=
  l.rewrites.zipIdx.map fun (r,i) => emitRawRow l r i

theorem emitRawRows_length (l : LanguageDef.Source) : (emitRawRows l).length = l.rewrites.length := by simp [emitRawRows]

theorem emitRawRows_cores (l : LanguageDef.Source) : (emitRawRows l).map ruleCore = l.rewrites.map ruleCore := by
  rw [←List.zipIdx_map_fst 0 l.rewrites,List.map_map]
  rw [emitRawRows,List.map_map]
  rfl

theorem emitRawRows_names (l : LanguageDef.Source) : ((emitRawRows l).map RewriteRule.name).Nodup := by
  let choose := GeneratedVariableNames.choose (l.rewrites.map RewriteRule.name) (rawNames l)
  have ordinals : (l.rewrites.zipIdx.map (fun entry => "CekGuest/" ++ toString entry.2)) = rawNames l := by
    rw [rawNames,numbered,List.range_eq_range',←List.zipIdx_map_snd 0 l.rewrites,List.map_map]
    rfl
  have names : (emitRawRows l).map RewriteRule.name =
      (rawNames l).map choose := by
    calc
      _ = (l.rewrites.zipIdx.map (fun entry => "CekGuest/" ++ toString entry.2)).map choose := by
        simp only [emitRawRows,emitRawRow,List.map_map,Function.comp_def,choose]
      _ = _ := congrArg (List.map choose) ordinals
  rw [names]
  apply (List.nodup_map_iff_inj_on (ConstructorEquality.numbered_distinct _ _)).mpr
  intro a ha b hb equal
  exact (GeneratedVariableNames.injective_on ha hb).mp equal

private theorem rawRows_captures {l : LanguageDef.Source} (p : Program l) : captures l := by
  intro r mem
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (p.inventory.symm ▸ mem)
  exact ⟨by simp [readsByCapture,a.plain,a.keepsCaptures],a.capture⟩

private theorem rawRows_types (l : LanguageDef.Source) (xs : List RewriteRule) (start : Nat) :
    (((xs.zipIdx start).map fun (r,i) => emitRawRow l r i).zip xs).all (fun (w,r) =>
      decide (w.typeContext.Perm r.typeContext ∧ w.name ∉ l.rewrites.map RewriteRule.name)) = true := by
  induction xs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.zipIdx_cons,List.map_cons,List.zip_cons_cons,List.all_cons,ih,Bool.and_true]
    exact decide_eq_true ⟨.refl _,GeneratedVariableNames.fresh _ _ _⟩

private theorem emitRawRow_bindings (l : LanguageDef.Source) (a : Arm) (i : Nat) :
    readsByCapture (emitRawRow l a.rule i) = true ∧ leftByCapture (emitRawRow l a.rule i) = true := by
  have bare : (emitRawRow l a.rule i).bindings = none := a.plain
  have kept : keepsCaptures (captureSites (emitRawRow l a.rule i)) (emitRawRow l a.rule i).right = true :=
    a.keepsCaptures
  exact ⟨by simp [readsByCapture,bare,kept],leftByCapture_of_binderFree bare a.firstOrder.binderFree⟩

/-- Copy the source clauses into the private prefix with the same order and
typing. A disjoint enclosing table can then use raw proof occurrences at
every admitted constructor term. -/
theorem emitted_prefix_qualifies {l : LanguageDef.Source} (source : SourceTyping.Checked l) {packet : Wire.Packet}
    {tail : List RewriteRule} (emitted : packet.table.rows = emitRawRows l ++ tail)
    (disjoint : tail.all (Isolation.disjointHead (alphabet l)) = true) :
    ∃ cert, prefix? l packet = .ok cert ∧ EvaluationPremiseMachine.Admitted (raw l packet) := by
  have taken : (raw l packet).rewrites = emitRawRows l := by
    change packet.table.rows.take l.rewrites.length = _
    rw [emitted,←emitRawRows_length l,List.take_left]
  have cores : (raw l packet).rewrites.map ruleCore = l.rewrites.map ruleCore := taken ▸ emitRawRows_cores l
  have types : prefixTypes l packet = true := by
    unfold prefixTypes
    rw [taken]
    exact rawRows_types l l.rewrites 0
  have atRaw {w} (seen : w ∈ (raw l packet).rewrites) : ∃ a ∈ source.program.arms, ∃ i, w = emitRawRow l a.rule i := by
    rw [taken] at seen
    obtain ⟨⟨r,i⟩,slot,rfl⟩ := List.mem_map.mp seen
    have original : r ∈ l.rewrites := List.fst_mem_of_mem_zipIdx slot
    obtain ⟨a,member,rfl⟩ := List.mem_map.mp (source.program.inventory.symm ▸ original)
    exact ⟨a,member,i,rfl⟩
  have rawReads : captures (raw l packet) := by
    intro r mem
    obtain ⟨a,_,i,rfl⟩ := atRaw mem
    exact emitRawRow_bindings l a i
  have sourceReads := rawRows_captures source.program
  have isolated : Isolation.check (alphabet l) (raw l packet) (combined l packet) = true := by
    unfold Isolation.check
    rw [taken]
    change (decide (emitRawRows l <+: packet.table.rows) &&
      (emitRawRows l).all (Isolation.ruleClosed (alphabet l)) &&
      (packet.table.rows.drop (emitRawRows l).length).all (Isolation.disjointHead (alphabet l))) = true
    rw [emitted,List.drop_left,disjoint]
    simp only [Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨tail,rfl⟩,fun r m => ?_⟩
    obtain ⟨a,member,i,rfl⟩ := atRaw (taken.symm ▸ m)
    exact closed_source_row (source.sorted a member)
  refine ⟨⟨cores,types,sourceReads,rawReads,isolated⟩,?_,?_⟩
  · unfold prefix?
    rw [dite_eq_left ⟨cores,types,sourceReads,rawReads,isolated⟩]
  · intro r mem
    obtain ⟨a,_,i,rfl⟩ := atRaw mem
    change (requests? a.rule).isSome = true
    simp [a.requests]

theorem control_head_isolated {l : LanguageDef.Source} {r : RewriteRule} {head : String} {xs : List Pattern}
    (left : r.left = .apply head xs) (fresh : head ∉ l.terms.map GrammarRule.label) :
    Isolation.disjointHead (alphabet l) r = true := by
  apply List.all_eq_true.mpr
  intro root inAlphabet
  obtain ⟨h,listed,rfl⟩ := List.mem_map.mp inAlphabet
  have declared : h.label ∈ l.terms.map GrammarRule.label := by
    obtain ⟨⟨label,sort,fs⟩,decl,rfl⟩ := List.mem_map.mp listed
    obtain ⟨g,found,parsed⟩ := List.mem_filterMap.mp decl
    obtain ⟨ss,_,same⟩ := Option.bind_eq_some_iff.mp parsed
    have key : g.label = label := congrArg Prod.fst (Option.some.inj same)
    exact key ▸ List.mem_map_of_mem found
  have apart : head ≠ h.label := fun eq => fresh (eq.symm ▸ declared)
  simp [left,possibleHead,apart]

theorem root_hits_isolated {l : LanguageDef.Source} (source : Program l) {stage : String} (sort head : String)
    (fresh : stage ∉ l.terms.map GrammarRule.label) :
    (emitRootHits source stage sort head).all (Isolation.disjointHead (alphabet l)) = true := by
  apply List.all_eq_true.mpr
  intro r inside
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp inside
  exact control_head_isolated rfl fresh

theorem guarded_block_isolated {l : LanguageDef.Source} (source : Program l) {stage : String} (sort head : String)
    (fields : List String) (fresh : stage ∉ l.terms.map GrammarRule.label) :
    (emitGuardedBlock source stage sort head fields).all (Isolation.disjointHead (alphabet l)) = true := by
  apply List.all_eq_true.mpr
  intro r inside
  rcases List.mem_append.mp inside with hit | miss
  · exact List.all_eq_true.mp (root_hits_isolated source sort head fresh) r hit
  · obtain rfl := List.mem_singleton.mp miss
    exact control_head_isolated rfl fresh

private theorem rootRows_table {p : EvaluationLocalWords.Program} {mode : String} {h : Physical.Header}
    {a b : Wire.Packet} (same : a.table = b.table) : rootRows p mode a h = rootRows p mode b h := by
  cases a
  cases b
  cases same
  rfl

/-- Put the generated raw prefix and closure service together with the
continuation and root inventory. The hypotheses on the latter concern
only its rule table, before the service bytes have been generated. -/
theorem withClosedService_installs (p : EvaluationLocalWords.Program) (mode : String)
    (source : SourceTyping.Checked p.presentation) (table : Table)
    (usesService : Wire.linkedHeaders p mode ≠ []) {tail : List RewriteRule}
    (assembled : table.rows = emitRawRows p.presentation ++ tail)
    (disjoint : tail.all (Isolation.disjointHead (alphabet p.presentation)) = true)
    (roots : ∀ h ∈ Wire.linkedHeaders p mode, rootRows p mode ⟨table,[],[]⟩ h = true)
    (names : (table.rows.map RewriteRule.name).Nodup)
    (guardsFresh : ∀ n ∈ (Wire.linkedHeaders p mode).map (fun h => Wire.missName h.label),
      n ∉ p.presentation.rewrites.map RewriteRule.name) :
    ∃ packet, Wire.withClosedService p mode source.program table = some packet ∧
      ∃ cert, qualify p mode table.name packet = .ok cert := by
  obtain ⟨packet,generated,service,accepted,_⟩ := Wire.withClosedService_coverage p mode source.program table usesService
  obtain ⟨layout,guardNames⟩ := Wire.withClosedService_layout generated
  obtain ⟨pre,prefixAccepts,admitted⟩ := emitted_prefix_qualifies source
    ((congrArg Table.rows layout).trans assembled) disjoint
  have covered : ∀ h ∈ service.links, rootRows p mode packet h = true := by
    intro h linked
    rw [rootRows_table (b := ⟨table,[],[]⟩) layout]
    exact roots h (service.selected ▸ linked)
  have unique : (packet.table.rows.map RewriteRule.name).Nodup := layout ▸ names
  have privateFresh : ∀ n ∈ packet.guards, n ∉ p.presentation.rewrites.map RewriteRule.name :=
    guardNames ▸ guardsFresh
  have allowed : ∀ r ∈ (raw p.presentation packet).rewrites, (requests? r).isSome = true := admitted
  have valid : (∀ h ∈ service.links, rootRows p mode packet h = true) ∧
      (packet.table.rows.map RewriteRule.name).Nodup ∧
      (∀ n ∈ packet.guards, n ∉ p.presentation.rewrites.map RewriteRule.name) := ⟨covered,unique,privateFresh⟩
  refine ⟨packet,generated,⟨service,pre,admitted,covered,unique,privateFresh⟩,?_⟩
  unfold qualify
  simp only [accepted,prefixAccepts,bind,Except.bind,dite_eq_left allowed,dite_eq_left valid,pure,Except.pure]

end Mettapedia.GSLT.Compilation.ClosedPremises.Installation
