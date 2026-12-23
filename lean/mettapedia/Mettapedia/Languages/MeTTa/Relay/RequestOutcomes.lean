module

public import Mettapedia.Languages.MeTTa.Relay.RequestTrails
public import Mettapedia.GSLT.Causality.ObservedWaves

/-!
# Compiling the possible returns of a request program

Compare a complete set of response histories with an interpretation
that discards covered results before continuing. In either case,
observe the answer and every remaining resource. Forgetting the
answer, the consumption or the residual is a different problem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestPaths.Outcome

open Handler Mettapedia.GSLT.Causality.ResourceInteraction
open WaveDemand (Offer outcome minimize)

variable {Q A X : Type} {R : Q → Type} (menu : Menu R) (use : Use R X)
variable [DecidableEq X]

def fromRow (u : Row R A) : Offer X A :=
  (Request.compile (requests use u.1), u.2)

def visible (xs : List (Offer X A)) := outcome {x | x ∈ xs}

theorem explicit (p : Program Q R A) (M : Multiset X) (a : A) (N : Multiset X) :
    visible ((table menu p).map (fromRow use)) M a N ↔
      ∃ ts, Journey menu use p M (ts,a) N := by
  constructor
  · rintro ⟨x,h,rfl,go⟩
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨u.1,(journey_iff _ _ _ _ _ _).mpr ⟨mem,(Request.compile_iff _ _ _).mp go⟩⟩
  · rintro ⟨ts,j⟩
    obtain ⟨mem,run⟩ := (journey_iff _ _ _ _ _ _).mp j
    exact ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,rfl,(Request.compile_iff _ _ _).mpr run⟩

def prepend (x : Request X) (p : Offer X A) : Offer X A :=
  (Request.precede x p.1,p.2)

theorem prepend_iff (xs : List (Offer X A)) (x : Request X) (M : Multiset X) (a : A)
    (N : Multiset X) :
    visible (xs.map (prepend x)) M a N ↔
      ∃ U, Request.Step x M U ∧ visible xs U a N := by
  constructor
  · rintro ⟨p,h,rfl,go⟩
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨U,step,run⟩ := (Request.precede_iff _ _ _ _).mp go
    exact ⟨U,step,y,mem,rfl,run⟩
  · rintro ⟨U,step,y,mem,rfl,run⟩
    exact ⟨_,List.mem_map.mpr ⟨y,mem,rfl⟩,rfl,
      (Request.precede_iff _ _ _ _).mpr ⟨_,step,run⟩⟩

omit [DecidableEq X] in
theorem append_iff (xs ys : List (Offer X A)) (M : Multiset X) (a : A) (N : Multiset X) :
    visible (xs ++ ys) M a N ↔ visible xs M a N ∨ visible ys M a N := by
  simp [visible,outcome,or_and_right,exists_or]

omit [DecidableEq X] in
theorem union_iff {B : Type} (bs : List B) (k : B → List (Offer X A))
    (M : Multiset X) (a : A) (N : Multiset X) :
    visible (bs.flatMap k) M a N ↔ ∃ b ∈ bs, visible (k b) M a N := by
  induction bs with
  | nil => simp [visible,outcome]
  | cons b bs ih =>
    rw [List.flatMap_cons,append_iff,ih]
    simp

variable [DecidableEq A]

def compile : Program Q R A → List (Offer X A)
  | .ret a => [(WaveDemand.empty,a)]
  | .fail => []
  | .choose p q => minimize (compile p ++ compile q)
  | .ask q k => minimize ((menu q).flatMap fun r =>
      (compile (k r)).map (prepend (use q r)))

theorem minimize_iff (xs : List (Offer X A)) (M : Multiset X) (a : A) (N : Multiset X) :
    visible (minimize xs) M a N ↔ visible xs M a N := by
  rw [visible,visible,WaveDemand.preserves]

theorem correct (p : Program Q R A) (M : Multiset X) (a : A) (N : Multiset X) :
    visible (compile menu use p) M a N ↔ ∃ ts, Journey menu use p M (ts,a) N := by
  induction p generalizing M with
  | ret y =>
    rw [← explicit]
    rfl
  | fail =>
    rw [← explicit]
    rfl
  | choose p q ip iq =>
    rw [compile,minimize_iff,append_iff,ip,iq]
    constructor
    · rintro (⟨t,h⟩|⟨t,h⟩)
      · exact ⟨_,.left h⟩
      · exact ⟨_,.right h⟩
    · rintro ⟨t,h⟩
      cases h with
      | left d => exact .inl ⟨t,d⟩
      | right d => exact .inr ⟨t,d⟩
  | ask q k ih =>
    rw [compile,minimize_iff,union_iff]
    simp only [prepend_iff,ih]
    constructor
    · rintro ⟨r,hr,U,step,t,h⟩
      exact ⟨_,.ask r hr step h⟩
    · rintro ⟨t,h⟩
      cases h with
      | ask r hr step run => exact ⟨r,hr,_,step,_,run⟩

theorem same (p : Program Q R A) :
    visible (compile menu use p) = visible ((table menu p).map (fromRow use)) := by
  funext M a N
  exact propext ((correct _ _ _ _ _ _).trans (explicit _ _ _ _ _ _).symm)

theorem compressed_twice (p : Program Q R A) :
    ∃ ys, compile menu use p = minimize ys := by
  cases p with
  | ret a =>
    refine ⟨[(WaveDemand.empty,a)],?_⟩
    simp [compile,minimize,WaveDemand.insert]
  | fail => exact ⟨[],rfl⟩
  | choose p q => rw [compile]; exact ⟨_,rfl⟩
  | ask q k => rw [compile]; exact ⟨_,rfl⟩

theorem least (p : Program Q R A) (ys : List (Offer X A))
    (ok : visible ys = visible ((table menu p).map (fromRow use))) :
    compile menu use p ⊆ ys := by
  obtain ⟨rows,eq⟩ := compressed_twice menu use p
  have cmp := (same menu use p).trans ok.symm
  rw [eq] at cmp ⊢
  have exactRows : visible rows = visible ys :=
    (WaveDemand.preserves rows).symm.trans cmp
  exact fun _ hx => WaveDemand.indispensable rows exactRows _ hx

variable {J : Type} (clients : J → Program Q R A) (ready : J → X) (send : J → A → X)

abbrev CompactSlot (j : J) := Fin (compile menu use (clients j)).length

def offer (j : J) (i : CompactSlot menu use clients j) : Offer X A :=
  (compile menu use (clients j)).get i

def reduced : System X where
  Site := J
  Instance := CompactSlot menu use clients
  consume := fun {j} i => {ready j} + (offer menu use clients j i).1.consume
  read := fun {j} i => (offer menu use clients j i).1.read
  produce := fun {j} i => {send j (offer menu use clients j i).2}

def compactLabel (i : (reduced menu use clients ready send).Entry) : J × A :=
  (i.1,(offer menu use clients i.1 i.2).2)

omit [DecidableEq A] in
def fullLabel (i : (live menu use clients ready (fun j _ => send j)).Entry) : J × A :=
  (i.1,((table menu (clients i.1)).get i.2).2)

theorem reduce_full :
    System.Matches (fullLabel menu use clients ready send)
      (compactLabel menu use clients ready send) := by
  rintro ⟨j,i⟩
  let choices := (table menu (clients j)).map (fromRow use)
  have covers := WaveDemand.included
    (S := {x | x ∈ choices}) (T := {x | x ∈ compile menu use (clients j)}) |>.mp
    (fun M a N => (congrFun (congrFun (congrFun (same menu use (clients j)) M) a) N).symm.mp)
  obtain ⟨y,mem,out,cons,read⟩ := covers _ (List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩)
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mem
  exact ⟨⟨j,k⟩,Prod.ext rfl out,congrArg ({ready j} + ·) cons,
    congrArg (fun x => ({send j x} : Multiset X)) out,read⟩

theorem expand_compact :
    System.Matches (compactLabel menu use clients ready send)
      (fullLabel menu use clients ready send) := by
  rintro ⟨j,i⟩
  have covers := WaveDemand.included
    (S := {x | x ∈ compile menu use (clients j)})
    (T := {x | x ∈ (table menu (clients j)).map (fromRow use)}) |>.mp
    (fun M a N => (congrFun (congrFun (congrFun (same menu use (clients j)) M) a) N).mp)
  obtain ⟨y,mem,out,cons,read⟩ := covers _ (List.get_mem _ i)
  obtain ⟨row,r,rfl⟩ := List.mem_map.mp mem
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp r
  exact ⟨⟨j,k⟩,Prod.ext rfl out,congrArg ({ready j} + ·) cons,
    congrArg (fun x => ({send j x} : Multiset X)) out,read⟩

theorem same_context (d : WaveDemand X) (out M : Multiset X) (labels : List (J × A))
    (N : Multiset X) :
    System.Context (compactLabel menu use clients ready send) d out M labels N ↔
      System.Context (fullLabel menu use clients ready send) d out M labels N := by
  exact ⟨System.Matches.context _ _ (expand_compact _ _ _ _ _) _ _ _ _ _,
    System.Matches.context _ _ (reduce_full _ _ _ _ _) _ _ _ _ _⟩

omit [DecidableEq A] in
theorem erased_label {S : System.{0,0} X} (label : S.Entry → J × A) (M N : Multiset X) :
    S.theory.rewrites M N ↔ ∃ z, System.Single label M z N := by
  constructor
  · rintro ⟨j,i,u⟩
    exact ⟨_,⟨j,i⟩,rfl,u⟩
  · rintro ⟨_,⟨j,i⟩,_,u⟩
    exact ⟨j,i,u⟩

theorem same_firing (M N : Multiset X) :
    (reduced menu use clients ready send).theory.rewrites M N ↔
      (live menu use clients ready (fun j _ => send j)).theory.rewrites M N := by
  rw [erased_label (compactLabel menu use clients ready send),
    erased_label (fullLabel menu use clients ready send)]
  apply exists_congr
  intro z
  rw [← System.together_one,← System.together_one]
  exact ⟨System.Matches.parallel _ _ (expand_compact _ _ _ _ _) _ _ _,
    System.Matches.parallel _ _ (reduce_full _ _ _ _ _) _ _ _⟩

end Mettapedia.Languages.MeTTa.Relay.RequestPaths.Outcome
