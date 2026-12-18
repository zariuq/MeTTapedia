module

public import Mettapedia.GSLT.Dynamics.PolicyMixture
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProgrammedDemand

/-!
# Recovering a live policy menu and its operand from a single experiment

The operand declaration stays fixed during each run. Its multiplicities
and the queried mode rows may both be unknown to the observer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.MenuIdentification

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.GSLT.Dynamics PolicyMixture
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision
open Atlas.SelectorLiveMode
open ProgrammedDemand (meaning)
open IndexedDemand (Checker)

def counts : List Policy → ℕ × ℕ
  | [] => (0,0)
  | .share :: ps => ((counts ps).1+1,(counts ps).2)
  | .fresh :: ps => ((counts ps).1,(counts ps).2+1)

theorem length (ps : List Policy) :
    (counts ps).1 + (counts ps).2 = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [counts,List.length_cons] <;> omega

def modes (ps : List Policy) : Multiset MClosed → Multiset (MClosed × MClosed) := pairs (counts ps).1 (counts ps).2

theorem computed (ps : List Policy) (xs : List MClosed) :
    meaning ps xs = (modes ps xs).map SurfaceDemand.encode := by
  induction ps with
  | nil => simp [meaning,modes,counts,pairs]
  | cons p ps ih =>
    unfold meaning at *
    rw [List.map_cons,List.sum_cons,ih]
    cases p <;> simp only [Policy.bag,SurfaceDemand.shared, SurfaceDemand.fresh,modes,
      counts,pairs,succ_nsmul,Multiset.map_add] <;> ac_rfl

theorem menu_eq (ps qs : List Policy) :
    counts ps = counts qs ↔ ps.Perm qs := by
  classical
  have count (ps : List Policy) : counts ps =
      ((ps : Multiset Policy).count .share, (ps : Multiset Policy).count .fresh) := by
    induction ps with
    | nil => simp [counts]
    | cons h t ih =>
      cases h <;> simp [counts,ih,← Multiset.cons_coe]
  rw [count,count,← Multiset.coe_eq_coe]
  constructor
  · intro eq
    refine Multiset.ext.mpr fun p => ?_
    cases p
    · exact (Prod.mk.inj eq).1
    · exact (Prod.mk.inj eq).2
  exact fun eq => by rw [eq]

theorem identifies {ps qs : List Policy} (vs ws : List MClosed)
    (two : Diverse (vs : Multiset MClosed)) (live : ps ≠ []) (size : ps.length = qs.length) :
    meaning ps vs = meaning qs ws ↔ vs.Perm ws ∧ ps.Perm qs := by
  have total : (counts ps).1 + (counts ps).2 = (counts qs).1 + (counts qs).2 := by
    rw [length,length,size]
  have positive : 0 < (counts ps).1 + (counts ps).2 := by
    rw [length]; exact List.length_pos_iff.mpr live
  rw [computed,computed,(Multiset.map_injective SurfaceDemand.encode_injective).eq_iff,
    modes,modes,equal_menu two positive total,Multiset.coe_eq_coe,← menu_eq,Prod.ext_iff]

def source (vs : List MClosed) (w : World mkeys [] ()) :=
  SharedWorld.Outcomes D (Pat (bagBody vs)) supply ⟨w,{⟨[],.eval modeRead,[],[]⟩}⟩

def executed (api : Checker 0) (qs : List Policy) (ws : List MClosed) (fuel : ℕ) :=
  ProgrammedDemand.execute api (n := 0) (v := 0) (k := 0) Fin.elim0 Fin.elim0 Fin.elim0 qs ws fuel

theorem crossing (api : Checker 0) (vs ws : List MClosed) {ps qs : List Policy}
    (w : World mkeys [] ())
    (held : w.spaces modesAddr = ((ps.map Policy.row : List _) : Multiset _))
    (two : Diverse (vs : Multiset MClosed)) (live : ps ≠ []) (size : ps.length = qs.length) :
    ∃ cut, ∀ n ≥ cut, let out := executed api qs ws n
      out.all NeedReference.isHalted = true ∧
        (source vs w = {(IndexedDemand.collect ws out).1} ↔ vs.Perm ws ∧ ps.Perm qs) := by
  obtain ⟨cut,h⟩ := ProgrammedDemand.settles (n := 0) (v := 0) (k := 0)
    api Fin.elim0 Fin.elim0 Fin.elim0 qs ws
  refine ⟨cut,fun n le => ⟨(h n le).1,?_⟩⟩
  rw [source,modeRead_outcomes _ _ _ held,executed,(h n le).2,Set.singleton_eq_singleton_iff]
  exact identifies vs ws two live size

theorem blind_size (x : MClosed) :
    meaning [.share] [x,x,x,x] = meaning [.fresh] [x,x] := by
  rw [computed,computed]
  exact congrArg (Multiset.map SurfaceDemand.encode) (PolicyMixture.alias_at_fixed_size x).1

theorem scaled (x y : MClosed) :
    meaning [.share,.share,.fresh,.fresh,.fresh,.fresh] [x,y] =
      meaning [.share,.fresh] [x,y,x,y] := by
  have scale := rescale 1 1 2 ([x,y] : Multiset MClosed)
  rw [two_nsmul,Multiset.coe_add] at scale
  rw [computed,computed]
  exact congrArg (Multiset.map SurfaceDemand.encode) scale

end Mettapedia.Languages.MeTTa.PrimeComparisons.MenuIdentification
