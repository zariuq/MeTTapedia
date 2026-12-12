module

public import Mettapedia.OSLF.Syntax.ScopedPartTransfer

/-! # A whole residual collection in its actual binding context
All members share the capture spine. Recognize it once, recover each
member over that same formal context, then instantiate the bodies at the
use site. Failure of any member refuses the whole transfer. The ordinary
intrinsically sorted terms are retained; this is not a new term syntax.
The collection kind may subsequently distinguish order, copies, or only
membership. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRestTransfer
open Mettapedia.OSLF.Binding
open PartTransfer (Spine Covered)
variable {S : Signature} {Δ Γ Θ : Ctx S} {s : S.Srt}

def capture? [DecidableEq S.Srt] (cs : Spine S Δ Γ) (xs : List (Term S Γ s)) : Option (List (Term S Δ s)) := do
  let sel ← recognizeVariableArguments cs
  xs.mapM (strengthenT sel.inverse)

def use (us : Spine S Δ Θ) (bodies : List (Term S Δ s)) : List (Term S Θ s) :=
  bodies.map (bind (argsToSub us))

def move? [DecidableEq S.Srt] (cs : Spine S Δ Γ) (us : Spine S Δ Θ) (xs : List (Term S Γ s)) :=
  (capture? cs xs).map (use us)

private theorem recover_exact {rho : Ren S Δ Γ} (inv : Strengthener rho)
    (xs : List (Term S Γ s)) (bs : List (Term S Δ s)) :
    xs.mapM (strengthenT inv) = some bs ↔ bs.map (rename rho) = xs := by
  induction xs generalizing bs with
  | nil => cases bs <;> simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail,ht,end_⟩ := Option.bind_eq_some_iff.mp rest
      cases end_
      exact congrArg₂ List.cons ((strengthenT_eq_some_iff inv ..).mp hb) ((ih _).mp ht)
    · cases bs with
      | nil => simp
      | cons b tail =>
        intro h
        obtain ⟨head_,tail_⟩ := List.cons.inj h
        exact Option.bind_eq_some_iff.mpr ⟨b,(strengthenT_eq_some_iff inv ..).mpr head_,
          Option.bind_eq_some_iff.mpr ⟨tail,(ih _).mpr tail_,rfl⟩⟩

theorem capture_exact [DecidableEq S.Srt] (cs : Spine S Δ Γ) (xs : List (Term S Γ s)) (bs : List (Term S Δ s)) :
    capture? cs xs = some bs ↔ ∃ sel : VariableArguments cs,
      recognizeVariableArguments cs = some sel ∧ bs.map (rename sel.rho) = xs := by
  cases h : recognizeVariableArguments cs with
  | none => simp [capture?,h]
  | some sel => simp [capture?,h,recover_exact]

theorem principal [DecidableEq S.Srt] {cs : Spine S Δ Γ} {xs : List (Term S Γ s)} {bodies : List (Term S Δ s)}
    (ok : capture? cs xs = some bodies) (sel : VariableArguments cs) (chosen : recognizeVariableArguments cs = some sel)
    (other : List (Term S Δ s)) (fits : other.map (rename sel.rho) = xs) : bodies = other :=
  Option.some.inj (ok.symm.trans ((capture_exact ..).mpr ⟨sel,chosen,fits⟩))

theorem move_exact [DecidableEq S.Srt] (cs : Spine S Δ Γ) (us : Spine S Δ Θ) (xs : List (Term S Γ s)) (out : List (Term S Θ s)) :
    move? cs us xs = some out ↔ ∃ (sel : VariableArguments cs) (bs : List (Term S Δ s)),
      recognizeVariableArguments cs = some sel ∧ bs.map (rename sel.rho) = xs ∧ use us bs = out := by
  constructor
  · intro h; obtain ⟨bs,recovered,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨sel,valid,pre⟩ := (capture_exact ..).mp recovered
    exact ⟨sel,bs,valid,pre,rfl⟩
  · rintro ⟨sel,bs,ok,pre,rfl⟩; simp [move?,(capture_exact ..).mpr ⟨sel,ok,pre⟩]

private theorem recover_exists {rho : Ren S Δ Γ} (inv : Strengthener rho) (xs : List (Term S Γ s)) :
    (∃ bs : List (Term S Δ s), bs.map (rename rho) = xs) ↔ ∀ x ∈ xs, Covered inv x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    constructor
    · rintro ⟨bs,h⟩; cases bs with
      | nil => cases h
      | cons b bs =>
        obtain ⟨head_,rest⟩ := List.cons.inj h
        intro v hv; rcases List.mem_cons.mp hv with rfl|inside
        · exact (PartTransfer.recovers_iff_covered inv _).mp ⟨b,(strengthenT_eq_some_iff ..).mpr head_⟩
        · exact ih.mp ⟨_,rest⟩ v inside
    · intro cover
      obtain ⟨head_,h⟩ := (PartTransfer.recovers_iff_covered inv x).mpr (cover _ (.head _))
      obtain ⟨bs,rest⟩ := ih.mpr (fun x hx => cover x (.tail _ hx))
      exact ⟨head_::bs,congrArg₂ List.cons ((strengthenT_eq_some_iff ..).mp h) rest⟩

theorem defined [DecidableEq S.Srt] (cs : Spine S Δ Γ) (us : Spine S Δ Θ) (xs : List (Term S Γ s)) :
    (move? cs us xs).isSome ↔ ∃ sel : VariableArguments cs, recognizeVariableArguments cs = some sel ∧
      ∀ x ∈ xs, Covered sel.inverse x := by
  constructor
  · intro h; obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨sel,bs,valid,pre,_⟩ := (move_exact ..).mp hit
    exact ⟨sel,valid,(recover_exists sel.inverse xs).mp ⟨bs,pre⟩⟩
  · rintro ⟨sel,valid,all_⟩
    obtain ⟨bs,pre⟩ := (recover_exists sel.inverse xs).mpr all_
    exact Option.isSome_iff_exists.mpr ⟨_,(move_exact ..).mpr ⟨sel,bs,valid,pre,rfl⟩⟩

/-- Adjacent or distant equal members retain independent multiplicity.
The inverse map is applied to the supplied occurrence, not guessed from a
printed name. A reordered bag can replay the appropriately reordered list. -/
theorem permutation [DecidableEq S.Srt] (cs : Spine S Δ Γ) (us : Spine S Δ Θ)
    {xs ys : List (Term S Γ s)} (p : xs.Perm ys) {out : List (Term S Θ s)} (done_ : move? cs us xs = some out) :
    ∃ out', move? cs us ys = some out' ∧ out.Perm out' := by
  obtain ⟨sel,bs,valid,pre,rfl⟩ := (move_exact ..).mp done_
  let bs' := ys.filterMap (strengthenT sel.inverse)
  have every := (recover_exists sel.inverse xs).mp ⟨bs,pre⟩
  have recover (l : List (Term S Γ s)) (all_ : ∀ x ∈ l, Covered sel.inverse x) :
      l.mapM (strengthenT sel.inverse) = some (l.filterMap (strengthenT sel.inverse)) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨v,hv⟩ := (PartTransfer.recovers_iff_covered sel.inverse x).mpr (all_ _ (.head _))
      simp [hv,ih (fun u h => all_ u (.tail _ h))]
  have rx := recover xs every
  have ry := recover ys (fun y h => every y (p.mem_iff.mpr h))
  have before := (recover_exact sel.inverse xs bs).mpr pre
  have order : bs.Perm bs' := (Option.some.inj (before.symm.trans rx)) ▸ p.filterMap (strengthenT sel.inverse)
  exact ⟨use us bs',(move_exact ..).mpr ⟨sel,bs',valid,(recover_exact ..).mp ry,rfl⟩,order.map _⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRestTransfer
