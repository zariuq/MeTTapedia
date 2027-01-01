module

public import Mettapedia.Machines.Places.Whnf

/-!
# Comparing suspended head computations

A paused machine still represents the enclosing expression. Its
pending application and strict-operation frames can be read as a
single place without constructing a syntax tree. Independent step
allowances on the two sides let one computation stop before the
other. A common residual may be encountered even in a diverging run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.Whnf.Residual

variable {H T B Node : Type} {S : BindingSyntax H T} {V : Backing S B Node}
  {role : H → HeadRole}

variable (svc : HeadService V role) (b : B) (d : Nat)

def surround (p : Place Node H) : Frame Node H → Place Node H
  | .arg a => .app svc.appHead [p,a]
  | .strictF op done todo =>
    rebuildStrictPlace svc.appHead svc.isCurried op (done.reverse ++ [p] ++ todo)

def link (st : WhnfState Node H) : Place Node H :=
  let p := match st.ctrl with
    | .ev p | .ret p => p
  st.frames.foldl (surround svc) p

theorem surround_denote (p : Place Node H) (f : Frame Node H) :
    denoteAt V b d (surround svc p f) =
      wrapFrame V b d svc.appHead svc.isCurried f (denoteAt V b d p) := by
  cases f with
  | arg a => rw [surround,denoteAt_app]; rfl
  | strictF op done todo =>
    simp only [surround,denoteAt_rebuildStrictPlace,List.map_append,List.map_cons,List.map_nil,
      wrapFrame]

theorem surround_valid {p : Place Node H} {f : Frame Node H} (ok : p.Valid S d)
    (ready : FrameValid V svc.appHead svc.isCurried svc.sourceStep svc.fireStrict b d f) :
    (surround svc p f).Valid S d := by
  have app := (svc.app_shape _).mpr rfl
  cases f with
  | arg a =>
    exact applySpinePlace_valid (args := [a]) app ok
      (fun q h => (List.mem_singleton.mp h).symm ▸ (show a.Valid S d from ready))
  | strictF op done todo =>
    obtain ⟨prior,later,shape,_⟩ := ready
    apply rebuildStrictPlace_valid app
    · simpa only [List.length_append,List.length_reverse,List.length_singleton]
        using shape
    · intro q h
      simp only [List.mem_append,List.mem_reverse,List.mem_singleton] at h
      rcases h with (h|rfl)|h
      · exact prior _ h
      · exact ok
      · exact later _ h

theorem fold_denote (fs : List (Frame Node H)) (p : Place Node H) :
    denoteAt V b d (fs.foldl (surround svc) p) =
      wrapFrames V b d svc.appHead svc.isCurried fs (denoteAt V b d p) := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih => rw [List.foldl_cons,ih,surround_denote,wrapFrames_cons]

theorem link_denote (st : WhnfState Node H) :
    denoteAt V b d (link svc st) = st.denote svc b d := by
  obtain ⟨control,fs⟩ := st
  cases control <;> exact fold_denote svc b d fs _

theorem link_valid {st : WhnfState Node H} (ok : st.Valid svc b d) :
    (link svc st).Valid S d := by
  have loop (p : Place Node H) (fs : List (Frame Node H)) (hp : p.Valid S d)
      (frames : ∀ f ∈ fs, FrameValid V svc.appHead svc.isCurried svc.sourceStep svc.fireStrict b d f) :
      (fs.foldl (surround svc) p).Valid S d := by
    induction fs generalizing p with
    | nil => exact hp
    | cons f fs ih =>
      exact ih _ (surround_valid svc b d hp (frames _ List.mem_cons_self))
        (fun a h => frames a (List.mem_cons_of_mem _ h))
  obtain ⟨ctrl,fs⟩ := st
  cases ctrl with
  | ev p => exact loop p fs ok.2 ok.1
  | ret w => exact loop w fs ok.2.1 ok.1

/-- A stop leaves every pending frame available. -/
def pause (st : WhnfState Node H) : Nat → WhnfState Node H
  | 0 => st
  | n+1 =>
    let now := pause st n
    (whnfStep svc b d now).getD now

theorem advances (st : WhnfState Node H) (n : Nat) :
    WhnfSteps svc b d st (pause svc b d st n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [pause]
    cases step : whnfStep svc b d (pause svc b d st n) with
    | none => exact ih
    | some next => exact ih.tail step

theorem takes {st next : WhnfState Node H} (moves : WhnfSteps svc b d st next) :
    ∃ n, pause svc b d st n = next := by
  induction moves with
  | refl => exact ⟨0,rfl⟩
  | tail _ step ih =>
    obtain ⟨n,rfl⟩ := ih
    exact ⟨n+1,by simp only [pause,step,Option.getD_some]⟩

def atStep (p : Place Node H) (n : Nat) := link svc (pause svc b d (.init p) n)

theorem atStep_spec {p : Place Node H} (ok : p.Valid S d) (n : Nat) :
    (atStep svc b d p n).Valid S d ∧
    SourceReduces svc b d (denoteAt V b d p) (denoteAt V b d (atStep svc b d p n)) := by
  obtain ⟨valid,red⟩ := simulate svc b d ((WhnfState.valid_init ..).mpr ok)
    (advances svc b d _ n)
  unfold atStep
  rw [link_denote]
  exact ⟨link_valid svc b d valid,red⟩

theorem atStep_exact {p : Place Node H} (ok : p.Valid S d) (y : T) :
    (∃ n, denoteAt V b d (atStep svc b d p n) = y) ↔
      SourceReduces svc b d (denoteAt V b d p) y := by
  refine ⟨fun ⟨n,h⟩ => h ▸ (atStep_spec svc b d ok n).2,?_⟩
  intro red
  obtain ⟨last,path,_,den⟩ := realize svc b d ((WhnfState.valid_init ..).mpr ok) red
  obtain ⟨n,rfl⟩ := takes svc b d path
  exact ⟨n,(link_denote ..).trans den⟩

end Mettapedia.Machines.Places.Whnf.Residual
