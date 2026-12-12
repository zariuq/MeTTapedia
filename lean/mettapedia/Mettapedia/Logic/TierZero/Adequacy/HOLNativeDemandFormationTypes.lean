module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationOrdinary
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessInstType
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessTypeScope
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationAbstraction
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeSubstitution

/-! # Exact typed binder formation under type instantiation

Type rewriting can merge distinct type IDs. Every reached source occurrence
receives a translated lexical context along its actual incoming path. The
binding and bound-use types in that path use the same type action.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph
open HOLNativeInference HOLNativeCompleteness HOLNativeInference.TypeInstantiation

open private typeSameTerms from Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationAbstraction
open private Good Good.size Good.rows Good.growth terms_correct from Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeSubstitution
open private typeLive from Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessTypeScope
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness (ScopeImage)

private theorem type_write {g : Graph} {w : WrittenType g k} (built : TypeInstantiation.writeType g i k = some w) :
    w.graph.terms = g.terms := by
  unfold TypeInstantiation.writeType at built
  split at built
  · cases Option.some.inj built; rfl
  · split at built
    · contradiction
    · rename_i h j ok
      cases Option.some.inj built
      exact typeSameTerms ok

private theorem one_type_terms {src : Graph} {m n : Ledger src (TyImage es)} {valid : validTypeMap src es = true}
    (op : oneType src es valid m = some n) : n.graph.terms = m.graph.terms := by
  unfold oneType at op
  split at op
  · contradiction
  · cases Option.some.inj op; rfl
  · split at op
    · contradiction
    · obtain ⟨w,ok,last⟩ := Option.bind_eq_some_iff.mp op
      cases Option.some.inj last
      exact type_write ok

private theorem type_rows_terms {src : Graph} {m n : Ledger src (TyImage es)} {valid : validTypeMap src es = true}
    (run : typeRows src es valid keep count m = some n) : n.graph.terms = m.graph.terms := by
  induction count generalizing m with
  | zero => cases Option.some.inj run; rfl
  | succ k ih =>
    rw [typeRows] at run
    split at run
    · obtain ⟨next,step,tail⟩ := Option.bind_eq_some_iff.mp run
      exact (ih tail).trans (one_type_terms step)
    · exact ih (m := m.skip) run

private theorem type_only (run : types src es keep = some m) : m.graph.terms = src.terms := by
  unfold types at run
  split at run
  · exact type_rows_terms run
  · contradiction

private def InScope (v : Compiler.Vocabulary) (src out : Graph) (es : Maplets) (i : Id) :=
  ∃ (before after : List Id) (term : DBTerm), Reads v src before i term ∧ ScopeImage es out before after

private theorem binder_type (h : Healthy out) (ordered : TypeOrder out) (tr : TermTrace src es out i j)
    (key : keyAt? src i = some (.lam d b)) :
    ∃ d', TyImage es out d d' ∧ d' < out.types.size := by
  cases tr <;> simp_all
  exact ⟨_,by assumption,typeLive h ordered (by assumption) rfl⟩

private theorem child_scopes {src out : Graph} {es : Maplets}
    (health : Healthy out) (ordered : TypeOrder out) (tr : TermTrace src es out i j)
    (parent : InScope v src out es i) {child : Id} (mem : child ∈ termChildren src i) :
    InScope v src out es child := by
  obtain ⟨ctx,next,t,rd,rel⟩ := parent
  cases rd with
  | const _ r _ | free r _ | bound _ r =>
    obtain ⟨⟨k,ty,n⟩,atN,key⟩ := Option.map_eq_some_iff.mp r
    simp at key; subst k; simp [termChildren,atN] at mem
  | app r f x =>
    obtain ⟨⟨k,ty,n⟩,atN,key⟩ := Option.map_eq_some_iff.mp r
    simp at key; subst k
    rcases (by simpa [termChildren,atN] using mem : _ ∨ _) with rfl | rfl
    · exact ⟨_,_,_,f,rel⟩
    · exact ⟨_,_,_,x,rel⟩
  | abs r _ body =>
    obtain ⟨d',converted,live⟩ := binder_type health ordered tr r
    obtain ⟨⟨k,ty,n⟩,atN,key⟩ := Option.map_eq_some_iff.mp r
    simp at key; subst k; simp [termChildren,atN] at mem
    subst child
    exact ⟨_,d'::_,_,body,.cons ⟨converted,live⟩ rel⟩

theorem type_checked (initial : checkTerms g = some summaries) (maps : TypeMaplets v g es entries)
    (input : Exact v g ms p t) (health : Healthy out)
    (fired : fireWith graphBinding gs g (.instType es) [p] = some (out,result)) :
    (checkTerms out).isSome = true := by
  obtain ⟨_,guards,_⟩ := Option.bind_eq_some_iff.mp initial
  have keys := (Bool.and_eq_true_iff.mp (SummaryChecker.guard_true guards)).1
  have ordered := checkTypeKeys_order (HOLNativePreservation.fire_typeKeys (checkTerms_spec initial).1 keys fired)
  obtain ⟨⟨next,roots⟩,sub,finish⟩ := Option.bind_eq_some_iff.mp fired
  change substituteTypes g es (p.conclusion :: p.hypotheses) = some (next,roots) at sub
  cases roots with
  | nil => contradiction
  | cons c hs =>
    have eq : (next,(⟨hs,c,p.grants⟩ : Parts)) = (out,result) := Option.some.inj finish
    cases eq
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp sub
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
    by_cases empty : es = []
    · subst es
      have eq : (g,p.conclusion :: p.hypotheses) = (out,c::hs) := by simpa using tail
      rw [← (Prod.mk.inj eq).1,initial]; rfl
    · have active : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
      simp only [active,Bool.false_eq_true,↓reduceIte] at tail
      obtain ⟨keep,marked,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨tys,_,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨m,typed,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨after,ids⟩,ran,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨rs,_,last⟩ := Option.bind_eq_some_iff.mp tail
      have same : (after,rs) = (out,c::hs) := Option.some.inj last
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      have inv := terms_correct m _ marked ran
      have card := Good.size inv
      have prior := Good.growth inv
      have trace := Good.rows inv
      have mask := HOLNativeReachable.compute_spec marked
      have markedTrace : ∀ i, HOLNativeReachable.Seen keep i → ∃ j, TermTrace g es after i j := by
        intro i on
        have within : i < keep.size := by
          by_contra! no
          simp [HOLNativeReachable.Seen,Array.getElem?_eq_none no] at on
        have hi : i < ids.size := by rw [card,← mask.1]; exact within
        exact ⟨_,trace _ _ on (Array.getElem?_eq_getElem hi)⟩
      have rootsIn : ∀ i ∈ p.conclusion :: p.hypotheses,
          HOLNativeReachable.Seen keep i ∧ InScope v g after es i := by
        intro i hi
        refine ⟨mask.2.1 i hi,?_⟩
        rcases List.mem_cons.mp hi with rfl | used
        · obtain ⟨r⟩ := input.conclusion; exact ⟨[],[],_,r.source,.nil⟩
        · obtain ⟨_,_,⟨r⟩⟩ := input.hypotheses.1 _ used; exact ⟨[],[],_,r.source,.nil⟩
      have sc := HOLNativeReachable.compute_least marked
        (fun i => HOLNativeReachable.Seen keep i ∧ InScope v g after es i) rootsIn (by
          intro i parent c inc
          obtain ⟨j,tr⟩ := markedTrace i parent.1
          exact ⟨(mask.2.2 i parent.1 c inc).2,child_scopes health ordered tr parent.2 inc⟩)
      have terms := type_only typed
      have ext := m.extendsGraph.trans prior
      obtain ⟨s,checked⟩ := suffix_checked initial (HOLNativePreservation.fire_interns fired) health (by
        intro j lo hi
        obtain ⟨i,r,on,atR,below⟩ := rewrite_image ran j (by simpa [terms] using lo) hi
        obtain ⟨ctx,ctx',t,read,rel⟩ := (sc i on).2
        exact below.in_scope (scope_of_source (traced_readback health ordered ext maps (trace i r on atR) rel read)))
      simp [checked]

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
