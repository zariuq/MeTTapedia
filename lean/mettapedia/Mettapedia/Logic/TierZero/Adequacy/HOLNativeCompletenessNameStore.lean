module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessEmission
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmissionFreezing

/-! # Exact reuse of a named input node in the authored compiler -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

private theorem cellKeys (a : NameCell v g i k t) (b : NameCell v g i l u) : k = l :=
  congrArg NamedNode.key (Option.some.inj (a.row.symm.trans b.row))

private theorem constAtEq {v : Vocabulary} (a : v.constants.findIdx? (Const.same · c) = some k)
    (b : v.constants.findIdx? (Const.same · c') = some k) : c = c' := by
  obtain ⟨_,l,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp a
  obtain ⟨_,r,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp b
  exact ((Const.same_eq_true_iff ..).mp l).symm.trans ((Const.same_eq_true_iff ..).mp r)

theorem NamedLayout.value (l : NamedLayout v g i x) (r : NamedLayout v g i y) : x = y := by
  induction l generalizing y with
  | var ty c =>
    cases r <;> rename_i z <;> have eq := cellKeys c z <;> try contradiction
    rename_i ty'
    obtain ⟨rfl,rfl⟩ := NamedKey.var.inj eq
    exact congrArg _ (ty.value ty')
  | const f ty c =>
    cases r <;> rename_i z <;> have eq := cellKeys c z <;> try contradiction
    rename_i f' ty'
    obtain ⟨rfl,rfl⟩ := NamedKey.const.inj eq
    exact congrArg₂ SourceTerm.const (constAtEq f f') (ty.value ty')
  | app _ _ c fl xl =>
    cases r <;> rename_i z <;> have eq := cellKeys c z <;> try contradiction
    rename_i fr xr
    obtain ⟨rfl,rfl⟩ := NamedKey.app.inj eq
    exact congrArg₂ SourceTerm.app (fl fr) (xl xr)
  | abs ty _ c body =>
    cases r <;> rename_i z <;> have eq := cellKeys c z <;> try contradiction
    rename_i ty' b'
    obtain ⟨rfl,rfl,rfl⟩ := NamedKey.abs.inj eq
    rw [ty.value ty',body b']

inductive NameInputs (v : Vocabulary) (g : Graph) : NamedKey → SourceTerm → Prop
  | var (type : TypeAt v g d t) : NameInputs v g (.var n d) (.var n t)
  | const (find : v.constants.findIdx? (Const.same · c) = some k) (type : TypeAt v g d t) :
      NameInputs v g (.const k d) (.const c t)
  | app (left : NamedLayout v g f fn) (right : NamedLayout v g x arg) :
      NameInputs v g (.app f x) (.app fn arg)
  | abs (dom : TypeAt v g d t) (body : NamedLayout v g b s) : NameInputs v g (.abs n d b) (.abs n t s)

theorem NameInputs.value (a : NameInputs v g k t) (b : NameInputs v g k u) : t = u := by
  cases a with
  | var t => cases b with | var t' => exact congrArg _ (t.value t')
  | const f t => cases b with | const f' t' => exact congrArg₂ SourceTerm.const (constAtEq f f') (t.value t')
  | app f x => cases b with | app f' x' => exact congrArg₂ SourceTerm.app (f.value f') (x.value x')
  | abs d body => cases b with | abs d' b' => rw [d.value d',body.value b']

theorem NameInputs.grow (a : NameInputs v g k t) (e : Growth g h) : NameInputs v h k t := by
  cases a with
  | var ty => exact .var (ty.later e.graph)
  | const f ty => exact .const f (ty.later e.graph)
  | app f x => exact .app (f.grow e) (x.grow e)
  | abs ty b => exact .abs (ty.later e.graph) (b.grow e)

theorem NamedLayout.openCell (a : NamedLayout v g i t) :
    ∃ k, Nonempty (NameCell v g i k t) ∧ NameInputs v g k t := by
  cases a with
  | var ty n => exact ⟨_,⟨n⟩,.var ty⟩
  | const f ty n => exact ⟨_,⟨n⟩,.const f ty⟩
  | app f x n => exact ⟨_,⟨n⟩,.app f x⟩
  | abs ty b n => exact ⟨_,⟨n⟩,.abs ty b⟩

theorem NameInputs.closeCell (arg : NameInputs v g k s) (c : NameCell v g i k s) : NamedLayout v g i s := by
  cases arg with
  | var ty => exact .var ty c
  | const f ty => exact .const f ty c
  | app l r => exact .app l r c
  | abs ty b => exact .abs ty b c

private theorem named_growth (g : Graph) (k : NamedKey) (id : Id) :
    Growth g (putNamed g k id).1 := ⟨⟨rfl,fun x => x,fun x => x⟩,fun _ _ h => internBy_retains NamedNode.key g.named ⟨k,id⟩ h⟩

private theorem appendLayout {v g k t} (a : Author v g) (args : NameInputs v g k t) {i : Id} {canonical : CanonicalTerm}
    (term : Resident v g i canonical) (source : canonical.term = t.toDB [])
    (stable : HOLNativeAuthoredAdmission.StableRow g g.named ⟨k,i⟩) :
    let added := putNamed g k i
    Author v added.1 ∧ Growth g added.1 ∧ Nonempty (NameCell v added.1 added.2 k t) ∧ NamedLayout v added.1 added.2 t := by
  let added := putNamed g k i
  have grow := named_growth g k i
  have actual : added.1.named[added.2]? = some ⟨k,i⟩ := by
    change (internBy NamedNode.key g.named ⟨k,i⟩).1[(internBy NamedNode.key g.named ⟨k,i⟩).2]? = _
    unfold internBy
    split
    · rename_i id hit
      obtain ⟨lt,f,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp hit
      have read := Array.getElem?_eq_getElem (xs := g.named) lt
      obtain ⟨old,layout⟩ := a.names id _ read
      obtain ⟨pk,⟨prior⟩,input⟩ := layout.openCell
      have oldEq := Option.some.inj (read.symm.trans prior.row)
      have foundKey : pk = k := (congrArg NamedNode.key oldEq).symm.trans (of_decide_eq_true f)
      have nameEq := (foundKey ▸ input).value args
      have canonEq := CanonicalTerm.ext_term (prior.source.trans ((congrArg (fun x : SourceTerm => x.toDB []) nameEq).trans source.symm))
      have termEq := prior.resident.source.unique a.healthy.canonical (canonEq.symm ▸ term.source)
      simpa [oldEq,foundKey,termEq] using read
    · simp
  let cell : NameCell v added.1 added.2 k t := ⟨i,actual,canonical,source,term.later grow.graph⟩
  have formed := (args.grow grow).closeCell cell
  refine ⟨⟨?_,?_,a.roles.later grow.graph,?_,a.formation.putName k i stable⟩,grow,⟨cell⟩,formed⟩
  · exact ⟨a.healthy.different,⟨a.healthy.canonical.types,a.healthy.canonical.terms⟩,(fun j n r => (a.healthy.rows j n r).later grow.graph),a.healthy.prior⟩
  · exact a.keys
  · intro j row r
    by_cases earlier : j < g.named.size
    · have before := Array.getElem?_eq_getElem (xs := g.named) earlier
      obtain ⟨original,layout⟩ := a.names j _ before
      exact ⟨original,layout.grow grow⟩
    · have addedId : j = added.2 := by
        change (internBy NamedNode.key g.named ⟨k,i⟩).1[j]? = some row at r
        change j = (internBy NamedNode.key g.named ⟨k,i⟩).2
        unfold internBy at r ⊢
        cases hit : g.named.findIdx? (fun n => decide (n.key = k)) with
        | some a =>
          simp only [hit] at r
          exact (earlier (Array.getElem?_eq_some_iff.mp r).1).elim
        | none =>
          simp only [hit] at r ⊢
          have bound := (Array.getElem?_eq_some_iff.mp r).1
          simp only [Array.size_push] at bound
          exact Nat.le_antisymm (Nat.le_of_lt_succ bound) (Nat.le_of_not_gt earlier)
      exact ⟨t,addedId.symm ▸ formed⟩

private theorem NameInputs.frozen {a : Author v g} (args : NameInputs v g k t)
    (build : compileNamed g k = some (mid,c)) : HOLNativeAuthoredAdmission.StableRow mid g.named ⟨k,c⟩ := by
  intro host later health
  let target := HOLNativeAuthoredAdmission.frozenGraph host g.named
  have e : Extends mid target := later.trans (HOLNativeAuthoredAdmission.frozen_ext _ _)
  have good : Healthy target := HOLNativeAuthoredAdmission.frozen_health health _
  cases args with
  | var ty => exact HOLNativeAuthoredAdmission.saturated_free build e good
  | const _ ty => exact HOLNativeAuthoredAdmission.saturated_const build e good
  | app left right =>
    obtain ⟨_,⟨l⟩⟩ := left.cell; obtain ⟨_,⟨r⟩⟩ := right.cell
    have old : mkApp g l.id r.id = some (mid,c) := by simpa [compileNamed,l.row,r.row] using build
    have h := HOLNativeAuthoredAdmission.saturated_app old e good
    simpa [compileNamed,HOLNativeAuthoredAdmission.frozenGraph,l.row,r.row,target] using h
  | @abs d ty j t n dom body =>
    obtain ⟨_,⟨b⟩⟩ := body.cell
    have old : HOLNativeTermGraph.abstract g n d b.id = some (mid,c) := by simpa [compileNamed,b.row] using build
    have h := HOLNativeAuthoredAdmission.saturated_abstract (b := ⟨n,_⟩) a.healthy a.roles dom b.resident old e good
    simpa [compileNamed,HOLNativeAuthoredAdmission.frozenGraph,b.row,target] using h

theorem author_pushName (a : Author v g) {k : NamedKey} (args : NameInputs v g k t)
    (build : compileNamed g k = some (mid,c)) (e : Interns g mid) (h : Healthy mid)
    (term : Resident v mid c canonical) (source : canonical.term = t.toDB []) :
    ∃ i out, pushNamed g k = some (out,i) ∧ Author v out ∧ Growth g out ∧
      Nonempty (NameCell v out i k t) ∧ NamedLayout v out i t := by
  have cover := HOLNativeAuthoredAdmission.compileNamed_covered build
  have current := a.interns e h (fun j lo hi =>
    (cover j lo hi).in_scope (HOLNativeDemandFormation.scope_of_source term.source))
  have stable := args.frozen (a := a) build
  obtain ⟨new,ext,cell,layout⟩ := appendLayout current (args.grow (Growth.of_interns e)) term source (e.names ▸ stable)
  have same : {mid with named := g.named} = mid := by simp [e.names]
  exact ⟨_,_,by simp [pushNamed,build,same],new,(Growth.of_interns e).trans ext,cell,layout⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
