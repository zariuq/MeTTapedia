module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoSelectedCommunication

/-! # Independent communications on the compiled ρ store

The original receiver and sender identifiers of an unrelated communication
remain usable without heating its successor. A newly produced continuation
may itself be unheated. The result below compares process inventories, not
fresh occurrence identifiers or intermediate traces. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Canonical (canonicalize)
open CanonicalBag LanguageDefGSLT CanonicalReaction
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

def ports (e : Event) : Finset ℕ := {e.receiver,e.sender}

abbrev Apart (e d : Event) := Disjoint (ports e) (ports d)

variable {s t : State} {P Q : RhoProcess} {v w : ReadValue}

/-- Unselected old identifiers survive with the same meaning for *any*
valid reading of the result. No requirement about fresh allocation order. -/
theorem kept {e : Event} (step : Selected s e.receiver e.sender t)
    (before : RepresentsBy s P v) (nextRep : RepresentsBy t Q w)
    {o : ℕ} (present : o ∈ s.present) (outside : o ∉ ports e) :
    o ∈ t.present ∧ Similar (v o) (w o) := by
  obtain ⟨f,_,adm,eq,rfl⟩ := step
  have keep : o ∉ f.selection.taken.toFinset := by simpa [eq,ports] using outside
  have live : o ∈ (f.result knowledge s).present := by
    rw [result_present_eq]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨present,keep⟩)
  have old : o ∉ f.selection.made := by
    intro mem
    exact Finset.disjoint_left.mp adm.2.1.fresh (List.mem_toFinset.mpr mem) present
  obtain ⟨g,solves⟩ := nextRep.solvable
  obtain ⟨u,hu,vu⟩ := before.determined _ (ground_knowledge f solves) o present
  obtain ⟨z,hz,wz⟩ := nextRep.determined _ solves o live
  have eq_ := hu.symm.trans ((ground_kept f g old).symm.trans hz)
  have relate : ObsSimilar ⟨[], .pr, u⟩ ⟨[], .pr, z⟩ := eq_ ▸ obsSimilar_refl _
  exact ⟨live, similar_trans (similar_symm vu) (similar_trans (obsSimilar_closed.mp relate) wz)⟩

theorem ready_after {e d : Event} (before : RepresentsBy s P v) (nextRep : RepresentsBy t Q w)
    (step : Selected s e.receiver e.sender t) (unrelated : Apart e d) (rd : Ready s v d) :
    Ready t w d := by
  have outside : ∀ o ∈ ports d, o ∉ ports e := fun _ h => Finset.disjoint_left.mp unrelated.symm h
  obtain ⟨mi,si⟩ := kept step before nextRep rd.receiver_mem (outside _ (by simp [ports]))
  obtain ⟨mj,sj⟩ := kept step before nextRep rd.sender_mem (outside _ (by simp [ports]))
  exact ⟨mi,mj,rd.distinct,(similar_spine si).symm.trans rd.receiver_hot,
    (similar_spine sj).symm.trans rd.sender_hot,(similar_canonical si).symm.trans rd.receiver_read,
    (similar_canonical sj).symm.trans rd.sender_read⟩

theorem account {e : Event} (before : RepresentsBy s P v) (rd : Ready s v e)
    (step : Selected s e.receiver e.sender t) :
    ∃ Q w, RepresentsBy t Q w ∧
      (fromProcess P).1 + e.rule.reactum.1 = (fromProcess Q).1 + e.rule.redex.1 := by
  obtain ⟨r,left,right,src,dst⟩ := effect before step
  have rule := CanonicalReactionOccurrences.groundComm_ext (first := r) (second := e.rule)
    (left.symm.trans rd.receiver_read) (right.symm.trans rd.sender_read)
  subst r
  let rest : Bag := ⟨inventoryOf (s.present \ ports e) v, fun p h =>
    (fromProcess P).2 p (src ▸ Multiset.mem_add.mpr (.inr h))⟩
  let Q := toProcess (append e.rule.reactum rest)
  have finish : (fromProcess Q).1 = e.rule.reactum.1 + rest.1 := by simp [Q,fromProcess_toProcess,append_inventory]
  obtain ⟨w,rep⟩ := dst Q finish
  refine ⟨Q,w,rep,?_⟩
  rw [src,finish]
  change _ + rest.1 + _ = _ + rest.1 + _
  ac_rfl

/-- Each constructor is one compiled communication. There are no silent
or administrative steps between the events of this selected round. -/
inductive Round : State → List Event → State → Prop
  | nil {s : State} : Round s [] s
  | cons {s t u e es} : Selected s e.receiver e.sender t → Round t es u → Round s (e::es) u

def taken (es : List Event) : Multiset Pattern := (es.map fun e => e.rule.redex.1).sum
def made (es : List Event) : Multiset Pattern := (es.map fun e => e.rule.reactum.1).sum

theorem round_exists (rep : RepresentsBy s P v) (es : List Event) (sep : es.Pairwise Apart)
    (readys : ∀ e ∈ es, Ready s v e) : ∃ t, Round s es t := by
  induction es generalizing s P v with
  | nil => exact ⟨s,.nil⟩
  | cons e es ih =>
    obtain ⟨indep,tail_⟩ := List.pairwise_cons.mp sep
    have rd := readys e (.head _)
    obtain ⟨mid,fires⟩ := ready_fires rep rd
    obtain ⟨Q,w,midRep,_⟩ := account rep rd fires
    obtain ⟨t,run⟩ := ih midRep tail_ (fun d hd =>
      ready_after rep midRep fires (indep d hd) (readys d (.tail _ hd)))
    exact ⟨t,.cons fires run⟩

theorem round_account {es : List Event} (rep : RepresentsBy s P v) (sep : es.Pairwise Apart)
    (readys : ∀ e ∈ es, Ready s v e) (run : Round s es t) :
    ∃ Q, Represents t Q ∧ (fromProcess P).1 + made es = (fromProcess Q).1 + taken es := by
  induction run generalizing P v with
  | nil => exact ⟨P,⟨v,rep⟩,rfl⟩
  | @cons s mid t e es fires _ ih =>
    obtain ⟨indep,tail_⟩ := List.pairwise_cons.mp sep
    obtain ⟨Q,w,midRep,one⟩ := account rep (readys e (.head _)) fires
    obtain ⟨R,done_,many⟩ := ih midRep tail_ (fun d hd =>
      ready_after rep midRep fires (indep d hd) (readys d (.tail _ hd)))
    refine ⟨R,done_,?_⟩
    change _ + (e.rule.reactum.1 + made es) = _ + (e.rule.redex.1 + taken es)
    calc
      _ = ((fromProcess P).1 + e.rule.reactum.1) + made es := by ac_rfl
      _ = ((fromProcess Q).1 + made es) + e.rule.redex.1 := by rw [one]; ac_rfl
      _ = _ := by rw [many]; ac_rfl

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
