module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementCertificates
public import Mettapedia.GSLT.Compilation.Correctness.FormationImages

/-!
# Formation choices at a named permutation

The image retains the input and output types of a site, every
premise's demand and the telescope of each local variable. A change
in discovery order can reorder the local declarations. The parameter
values move with their names, including inside the scopes of calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Visits

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match Engine
open LanguageDef.ModuleSource LanguageDef.WellSorted
open LanguageDef.ModuleSource.ReplacementTransport (Signature)
open Control.OperatorTemplates (term)
open TypedOccurrences (Formation Assigned CallForm Demand nested compatible Sites Trace Port Ports Members)
open TypedFirings (visits childVisits portVisits memberVisits)

variable {old new : GrammarRule} {r : Image old new}
    {l k : Syntax.LanguageDef.Source} (g : Program r l k) (signature : Signature l k old new)
    {env next : RelationEnv} (provider : Supplies r.action env next)
    {S : Sites l} {T : Sites k} {F : FreeTypeContext}

def respects (S : Sites l) (T : Sites k) (i : S.Site) (j : T.Site) :=
  (T.index j).val = g.index (S.index i).val ∧
  (T.formation j).input = (S.formation i).input ∧
  (T.formation j).output = (S.formation i).output ∧
  (T.formation j).premises = (S.formation i).premises ∧
  (T.formation j).locals.Perm (S.formation i).locals ∧
  accepts (S.rule i) ∧ DeclarationOrder.matchesRule (r.clause (S.rule i)) (T.rule j)

theorem atSite {i : S.Site} {j : T.Site} (h : respects g S T i j) :
    accepts (S.rule i) ∧ ∃ ys, T.rule j = DeclarationOrder.atRule (r.clause (S.rule i)) ys := by
  obtain ⟨_,_,_,_,_,checked,aligned⟩ := h
  exact ⟨checked,_,(of_decide_eq_true (Bool.and_eq_true_iff.mp aligned).2).symm⟩

/-- An unchanged pair of declaration tables already supplies the head
test and the exact reordering of the local context. -/
theorem direct_bodies (first : S.direct) (second : T.direct) {i : S.Site} {j : T.Site}
    (pos : (T.index j).val = g.index (S.index i).val) :
    accepts (S.rule i) ∧ DeclarationOrder.matchesRule (r.clause (S.rule i)) (T.rule j) := by
  have source : l.rewrites[(S.index i).val]? = some (S.rule i) :=
    List.getElem?_eq_some_iff.mpr ⟨(S.index i).isLt,(first i).symm⟩
  have target : k.rewrites[(T.index j).val]? = some (T.rule j) :=
    List.getElem?_eq_some_iff.mpr ⟨(T.index j).isLt,(second j).symm⟩
  rw [pos] at target
  obtain ⟨ys,order,hit⟩ := g.lookup _ _ source
  rw [Option.some.inj (target.symm.trans hit)]
  exact ⟨List.all_eq_true.mp g.checked _ (List.mem_of_getElem? source),
    Bool.and_eq_true_iff.mpr ⟨order,decide_eq_true rfl⟩⟩

theorem stepForm (r : Image old new) {Ω p Δ a b} (yes : CallForm Ω p Δ a b) :
    CallForm Ω (r.premise p) Δ a b := by
  cases yes with
  | ordinary _ _ _ _ _ kept => exact .ordinary _ _ _ _ _ kept
  | localStep => exact .localStep _

theorem exchangeLocals {Γ bs} {xs ys : TypedOccurrences.Context}
    (ordered : ys.Perm xs) (typed : Assigned l F Γ xs bs) : Assigned l F Γ ys bs :=
  fun x Δ t mem => typed x Δ t (ordered.mem_iff.mp mem)

include g signature in
theorem localTypes {Γ xs bs cs} (typed : Assigned l F Γ xs bs) (same : Assignment r.action bs cs) :
    Assigned k F Γ xs cs := by
  intro x Δ a mem p lookup
  rw [same.lookup] at lookup
  obtain ⟨value,atKey,rfl⟩ := Option.map_eq_some_iff.mp lookup
  exact r.carriesType g.named signature (typed x Δ a mem _ atKey)

inductive Paired : Frame → Frame → Prop
  | atDepth {a b} (d : Nat) : Guarded.together a b →
      Paired (implicitFrame a d) (implicitFrame b d)

include g in
theorem start {q : RewriteRule} (ok : accepts q) :
    Paired (Inputs.schematic.start q) (Inputs.schematic.start (r.clause q)) := by
  rw [initial (shape ok).1,initial (clause_bindings r ok)]
  exact .atDepth _ (frames r g.named ok)

theorem Paired.nextAt {u v} (h : Paired u v) : Paired (Inputs.schematic.next u) (Inputs.schematic.next v) := by
  cases h with
  | atDepth d here => exact .atDepth d here

include g in
theorem nestedAt {u v} (h : Paired u v) (c x : String) (p : Premise) (ok : Sites.linear p) :
    Paired (Inputs.schematic.localSites u c x p)
      (Inputs.schematic.localSites v c x (r.premise p)) := by
  cases h with
  | atDepth d here =>
    obtain ⟨a,b,n,whereAt,first,last⟩ := Sites.nested r g.named here c x p ok d
    rw [first,last]
    exact .atDepth n whereAt

include g signature provider in
theorem table {u v : Frame} {bs cs out : Bindings} {j : String} {ps : List Pattern}
    {Γ Ω types : List TypeExpr} (places : Paired u v) (before : Assignment r.action bs cs)
    (linear : Sites.linear (.relationQuery j ps))
    (ok : out ∈ Guard.observe (some u) env l bs (.relationQuery j ps))
    (typed : ∃ xs, u.offer out 0 ps = some xs ∧ List.Forall₂ (HasType l F (Ω ++ Γ)) xs types) :
    ∃ ys, Assignment r.action out ys ∧
      ys ∈ Guard.observe (some v) next k cs (.relationQuery j (ps.map (term r.action))) ∧
      ∃ xs, v.offer ys 0 (ps.map (term r.action)) = some xs ∧
        List.Forall₂ (HasType k F (Ω ++ Γ)) xs types := by
  cases places with
  | @atDepth a b d here =>
    change out ∈ Guard.query (some (implicitFrame a d)) env l bs j ps at ok
    obtain ⟨row,present,selected⟩ := List.mem_flatMap.mp ok
    obtain ⟨extra,read,done⟩ := List.mem_filterMap.mp selected
    have facts := Tables.provides r g.named here before (k := k) provider d present
    obtain ⟨more,seen,result⟩ := Tables.readFields r g.named here before d 0 ps row linear read
    obtain ⟨ys,issued,after⟩ := before.exactMerge result done
    obtain ⟨xs,given,well⟩ := typed
    have check : Guard.offer (some (implicitFrame a d)) out ps = some xs := given
    have supply := Assignment.offer r g.named after (fun x _ => here x) d ps
    rw [check,Option.map_some] at supply
    refine ⟨ys,after,?_,_,supply,?_⟩
    · exact List.mem_flatMap.mpr ⟨_,facts,List.mem_filterMap.mpr ⟨_,seen,issued⟩⟩
    · clear given check supply
      induction well with
      | nil => exact .nil
      | cons h _ ih => exact .cons (r.carriesType g.named signature h) ih

#print axioms table
#print axioms nestedAt

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Visits
