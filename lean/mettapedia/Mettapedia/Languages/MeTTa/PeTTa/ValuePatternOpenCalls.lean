module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternCallModels

/-! # On completely open PeTTa calls, arity is the overlap boundary
Independent alternatives may bind the caller's unknowns differently.
For any two same-length argument lists, choose fresh, distinct caller
variables and use the actual cell unifier from its empty frame. Both
original attempts accept that one open call, even if they have no
common closed value. This does not merge their binding frames. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage.Cells
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ListView (Valuation patternReading tellArguments)
open Mettapedia.Logic.LP (Term)

def names (ps : List Atom) := (patterns false ps).freeVars.image Prod.snd
private theorem interp_congr (t : T) (v w : Bool × String → Atom)
    (same : ∀ n ∈ t.freeVars, v n=w n) : interp v t=interp w t := by
  induction t with
  | var x => exact same x (by simp [Term.freeVars])
  | const l => cases l <;> rfl
  | app _ ps ih =>
    have eq (i : Fin 2) := ih i (fun n mem => same n (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩))
    exact congrArg₂ pair (eq 0) (eq 1)

private theorem unchanged (ps : List Atom) (v w : Valuation) (same : ∀ n ∈ names ps, v n=w n) :
    ps.map (eval_ v)=ps.map (eval_ w) := by
  let l := fun (k : Bool × String) => v k.2
  let r := fun (k : Bool × String) => w k.2
  have eq := interp_congr (patterns false ps) l r (fun x mem => same x.2 (Finset.mem_image_of_mem _ mem))
  rw [interpret_args,interpret_args] at eq
  exact pack_inj eq

private theorem reserve (used : Finset String) (n : Nat) :
    ∃ ns : List String, ns.length=n ∧ ns.Nodup ∧ ∀ x ∈ ns, x ∉ used := by
  induction n with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨ns,len,nd,avoid⟩ := ih
    obtain ⟨x,unused⟩ := Infinite.exists_notMem_finset (used ∪ ns.toFinset)
    simp only [Finset.mem_union,List.mem_toFinset,not_or] at unused
    exact ⟨x::ns,by simp [len],List.nodup_cons.mpr ⟨unused.2,nd⟩,
      fun y mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ unused.1) (avoid y)⟩

private theorem assign (used : Finset String) (base : Valuation) (ns : List String) (args : List Atom)
    (len : ns.length=args.length) (nd : ns.Nodup) (apart : ∀ x ∈ ns, x∉used) :
    ∃ v : Valuation, (∀ x ∈ used,v x=base x) ∧ ns.map v=args := by
  induction ns generalizing args with
  | nil => cases args with | nil => exact ⟨base,by simp,rfl⟩ | cons _ _ => cases len
  | cons n ns ih =>
    cases args with
    | nil => cases len
    | cons arg args =>
      obtain ⟨v,fixed,out⟩ := ih args (Nat.succ.inj len) (List.nodup_cons.mp nd).2
        (fun x mem => apart x (List.mem_cons_of_mem _ mem))
      let new_ := Function.update v n arg
      have elsewhere (x) (diff : x≠n) : new_ x=v x := Function.update_of_ne diff ..
      have outside := apart n (List.mem_cons_self ..)
      have keep : ns.map new_=ns.map v := List.map_congr_left fun x mem =>
        elsewhere x (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ mem))
      exact ⟨new_,fun x mem => (elsewhere x (fun eq => outside (eq ▸ mem))).trans (fixed x mem),
        by simp [List.map_cons,keep,out,new_]⟩

theorem fresh_call (ps : List Atom) (ns : List String) (len : ns.length=ps.length)
    (nd : ns.Nodup) (apart : ∀ x ∈ ns, x∉names ps) :
    (tellArguments patternReading.empty ps (ns.map Atom.var)).isSome=true := by
  let base : Valuation := fun _ => .expression []
  obtain ⟨v,agrees,word⟩ := assign (names ps) base ns (ps.map (eval_ base)) (by simpa) nd apart
  refine (call_iff ..).mpr ⟨v,by rw [patternReading.empty_denotes]; trivial,?_⟩
  simpa only [List.map_map,Function.comp_def,actual_var] using (unchanged ps v base agrees).trans word.symm

theorem open_overlap_iff (ps qs : List Atom) : (∃ args, (tellArguments patternReading.empty ps args).isSome=true ∧
    (tellArguments patternReading.empty qs args).isSome=true) ↔ ps.length=qs.length := by
  constructor
  · rintro ⟨args,l,r⟩
    exact ((ListView.arguments_accept_iff ..).mp l).1.trans ((ListView.arguments_accept_iff ..).mp r).1.symm
  · intro len
    obtain ⟨ns,arity,nd,apart⟩ := reserve (names ps ∪ names qs) ps.length
    exact ⟨ns.map Atom.var,
      fresh_call ps ns arity nd (fun x m k => apart x m (Finset.mem_union_left _ k)),
      fresh_call qs ns (arity.trans len) nd (fun x m k => apart x m (Finset.mem_union_right _ k))⟩

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage.Cells

