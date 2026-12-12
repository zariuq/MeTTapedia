module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmissionTerms
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeOrdinaryCompleteness
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphBinding
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamedCheck

/-! # Reusing a completed native named construction on a larger frozen bank -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph
open HOLNativeCompleteness HOLNativeInference HOLNativeDemandFormation

private theorem resident_node (good : Canonical g) (new : TermNode) (atKey : keyAt? g i = some new.key) :
    putNode g new = (g,i) := by
  obtain ⟨entry,atN,same⟩ := Option.map_eq_some_iff.mp atKey
  cases hit : g.terms.findIdx? (fun n => decide (n.key = new.key)) with
  | none =>
    have absent := (Array.findIdx?_eq_none_iff.mp hit) entry (Array.mem_of_getElem? atN)
    simp [same] at absent
  | some j =>
    obtain ⟨live,found,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp hit
    have read := Array.getElem?_eq_getElem (xs := g.terms) live
    have eq := good.key_id (show keyAt? g j = some new.key by simp [keyAt?,read,of_decide_eq_true found]) atKey
    simp [putNode,internBy,hit,eq]

theorem saturated_free (ran : mkFree g n d = some (mid,i)) (e : Extends mid h) (good : Healthy h) :
    mkFree h n d = some (h,i) := by
  obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp ran
  have grow := (intern_mkFree ran).grows.trans e
  have bound : d < h.types.size := lt_of_lt_of_le (SummaryChecker.guard_true guarded) grow.types_size_le
  have hit := resident_node good.canonical (⟨.free n d,d,0⟩ : TermNode) (e.key (mkFree_result ran).2)
  simp [mkFree,bound,hit]

theorem saturated_const (ran : mkConst g c d = some (mid,i)) (e : Extends mid h) (good : Healthy h) :
    mkConst h c d = some (h,i) := by
  obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp ran
  have grow := (intern_mkConst ran).grows.trans e
  have bound : d < h.types.size := lt_of_lt_of_le (SummaryChecker.guard_true guarded) grow.types_size_le
  have hit := resident_node good.canonical (⟨.const c d,d,0⟩ : TermNode) (e.key (mkConst_result ran).2)
  simp [mkConst,bound,hit]

private theorem closed_later (e : Extends g h) (closed : closedB g i = true) : closedB h i = true := by
  obtain ⟨n,r,k⟩ := (Option.any_eq_true ..).mp closed
  exact (Option.any_eq_true ..).mpr ⟨_,e.terms r,k⟩

theorem saturated_app (ran : mkApp g f x = some (mid,i)) (e : Extends mid h) (good : Healthy h) :
    mkApp h f x = some (h,i) := by
  obtain ⟨_,guarded,built⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨lf,rx⟩ := Bool.and_eq_true_iff.mp (SummaryChecker.guard_true guarded)
  have old := (intern_mkApp ran).grows.trans e
  obtain ⟨fn,ff,tail⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨arg,xx,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨shape,arr,tail⟩ := Option.bind_eq_some_iff.mp tail
  split at tail <;> try contradiction
  rename_i shape sym dom cod
  obtain ⟨_,typeOK,_⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨fnOp,xTy⟩ := (show _ ∧ _ by simpa [guard] using typeOK)
  have existsNode := e.key (app_covered ran).2
  have put := resident_node good.canonical (⟨.app f x,cod,max fn.need arg.need⟩ : TermNode) existsNode
  simp [mkApp,closed_later old lf,closed_later old rx,appCode,old.terms ff,old.terms xx,old.types arr,
    fnOp,old.ops,xTy,put]

open Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph (walk Work Memo Visit done beginWork)

private structure WalkFootprint (g h : Graph) : Prop where
  types : h.types = g.types
  constants : ∀ i c t, keyAt? h i = some (.const c t) → keyAt? g i = some (.const c t)

private theorem stationary (g : Graph) : WalkFootprint g g := ⟨rfl,fun _ _ _ r => r⟩

private theorem WalkFootprint.then (a : WalkFootprint g h) (b : WalkFootprint h k) : WalkFootprint g k :=
  ⟨b.types.trans a.types,fun i c t r => a.constants i c t (b.constants i c t r)⟩

private theorem added (g : Graph) (node : TermNode) (form : ∀ c t, node.key ≠ .const c t) :
    WalkFootprint g (putNode g node).1 := by
  refine ⟨rfl,?_⟩
  intro i c t r
  cases hit : g.terms.findIdx? (fun n => decide (n.key = node.key)) with
  | some k => simpa [putNode,internBy,hit] using r
  | none =>
    by_cases last : i=g.terms.size
    · subst i
      have impossible : node.key = .const c t := by simpa [keyAt?,putNode,internBy,hit] using r
      exact False.elim (form c t impossible)
    · simpa [keyAt?,putNode,internBy,hit,Array.getElem?_push,last] using r

private theorem walk_footprint (src : Graph) (name : Name) (ty : Id) (live : ty < src.types.size) (fuel : Nat)
    (s : Work src name ty) (i d : Id) (v : Visit s i d) (ran : walk src name ty live fuel s i d = some v) :
    WalkFootprint (Work.graph s) (Work.graph (Visit.state v)) := by
  induction fuel generalizing i d s with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at ran
    split at ran
    · cases Option.some.inj ran; exact stationary _
    · split at ran
      · contradiction
      · split at ran
        · cases Option.some.inj ran; exact stationary _
        · cases Option.some.inj ran; exact stationary _
        · split at ran
          · cases Option.some.inj ran; exact added _ _ (by simp)
          · split at ran
            · cases Option.some.inj ran; exact stationary _
            · contradiction
        · obtain ⟨l,rl,tail⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨r,rr,tail⟩ := Option.bind_eq_some_iff.mp tail
          split at tail <;> try contradiction
          split at tail <;> try contradiction
          cases Option.some.inj tail
          exact ((ih _ _ _ l rl).then (ih _ _ _ r rr)).then (added _ _ (by simp))
        · obtain ⟨b,rb,tail⟩ := Option.bind_eq_some_iff.mp ran
          split at tail <;> try contradiction
          cases Option.some.inj tail
          exact (ih _ _ _ b rb).then (added _ _ (by simp))

private theorem close_footprint (built : closeBody g n d body = some v) : WalkFootprint g v.graph := by
  unfold closeBody at built
  split at built
  · obtain ⟨r,hit,last⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj last
    exact walk_footprint _ _ _ _ _ _ _ _ _ hit
  · contradiction

theorem close_types (built : closeBody g n d body = some v) : v.graph.types = g.types :=
  (close_footprint built).types

theorem close_constants (built : closeBody g n d body = some v) (atRow : keyAt? v.graph i = some (.const c t)) :
    keyAt? g i = some (.const c t) := (close_footprint built).constants _ _ _ atRow

private theorem old_child (good : Healthy g) (e : Extends g h) (key : keyAt? h i = some k)
    (member : j ∈ children k) (live : i < g.terms.size) : j < g.terms.size := by
  cases nr : g.terms[i] with
  | mk actual ty sz =>
    have read := (Array.getElem?_eq_getElem (xs := g.terms) live).trans (congrArg some nr)
    have oldK : keyAt? h i = some actual := by simp [keyAt?,e.terms read]
    cases Option.some.inj (oldK.symm.trans key)
    apply lt_trans (good.prior i j _) live
    cases k <;> simp [termChildren,read,children] at member ⊢ <;> assumption

private theorem below_old (good : Healthy g) (growth : Extends g h)
    (path : Below h root j) (live : root < g.terms.size) : j < g.terms.size := by
  induction path with
  | self => exact live
  | left key _ ih | right key _ ih | body key _ ih =>
    exact ih (old_child good growth key (by simp [children]) live)

open private sameRows from Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamedCheck

private theorem no_write (good : Healthy g) (w : Interns g h) (live : root < g.terms.size)
    (cover : Covered g h root) (types : h.types = g.types) : h = g := by
  have e := w.grows
  have size := e.terms_size_le
  have upper : h.terms.size ≤ g.terms.size := by
    by_contra! extra
    exact (Nat.lt_irrefl _) (below_old good e (cover _ le_rfl extra) live)
  have tm := sameRows (Nat.le_antisymm size upper) (fun i r seen => e.terms seen)
  have sides := sideBanks w
  have op := e.ops
  have names := w.names
  cases g; cases h
  simp_all

/-- Re-executing the actual memoized abstraction in a larger canonical host
can reuse the resident result. Every would-be fresh term is beneath an old
root, and the final function type has already been allocated. -/
theorem saturated_abstract {b : SourceVar} (a : Healthy g) (roles : Roles v g) (dom : TypeAt v g d b.ty)
    (operand : Resident v g body t) (original : «abstract» g b.name d body = some (mid,i))
    (later : Extends mid h) (good : Healthy h) : «abstract» h b.name d body = some (h,i) := by
  have older := (HOLNativePreservation.intern_abstract original).grows
  have eh := older.trans later
  obtain ⟨_,_,oldRun,_,_,⟨oldResult⟩⟩ := abstract_source a roles operand dom
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (oldRun.symm.trans original))
  obtain ⟨_,_,ft,oldRun,_,_,typeSeen,_⟩ := abstract_total a operand.closed b.name d dom.live
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (oldRun.symm.trans original))
  obtain ⟨out,j,issued,healthy,e,⟨newResult⟩⟩ :=
    abstract_source good (roles.later eh) (operand.later eh) (dom.later eh)
  have same := newResult.source.unique healthy.canonical ((oldResult.later (later.trans e)).source)
  subst j
  have oldLive := (Array.getElem?_eq_some_iff.mp (later.terms oldResult.closed.row)).1
  obtain ⟨closed,bodyRun,bodyHealthy,bs,atB,bodyTy,_⟩ := closeBody_total good ((operand.later eh).closed.row) b.name d
    (lt_of_lt_of_le dom.live eh.types_size_le)
  obtain ⟨_,_,inner⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨cl,clRun,wrapped⟩ := Option.bind_eq_some_iff.mp inner
  cases Option.some.inj (clRun.symm.trans bodyRun)
  obtain ⟨br,read,wrap⟩ := Option.bind_eq_some_iff.mp wrapped
  cases Option.some.inj (read.symm.trans atB)
  obtain ⟨⟨g2,arr⟩,arrow,done⟩ := Option.bind_eq_some_iff.mp wrap
  change bs.ty = operand.typeId at bodyTy
  have originalType : closed.graph.types[ft]? = some (.op closed.graph.ops.fnOp [d,bs.ty]) := by
    simpa [bodyTy,← closed.extendsGraph.ops,← later.ops] using closed.extendsGraph.types (later.types typeSeen)
  have reused := Ordinary.reuseType bodyHealthy.canonical originalType
  unfold mkArrow mkType at arrow
  split at arrow <;> try contradiction
  rw [reused] at arrow
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj arrow)
  have types := congrArg (fun p : Graph × Id => p.1.types) (Option.some.inj done)
  change closed.graph.types = out.types at types
  have sameG := no_write good (HOLNativePreservation.intern_abstract issued) oldLive (abstract_covered issued)
    (types.symm.trans (close_types clRun))
  simpa [sameG] using issued

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission
