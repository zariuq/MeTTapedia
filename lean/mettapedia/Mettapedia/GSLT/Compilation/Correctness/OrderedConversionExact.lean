module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionLevels

/-!
# Exact evidence for finite conversion levels

At level zero comparison is literal. In the successor case the only
costly inference is one application of a collection law or of an
authored equation. Its conditions are justified at the preceding level.
The actual positions and substitutions stay in the certificate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting.Proof

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Engine (RelationEnv)
open EngineCoded.Schematic.Uniform Conversion
open EquationClosure (level)

variable (env : RelationEnv) (lang : LanguageDef.Source)

theorem identical (n : ℕ) (x : Pattern) : Within env lang n (.conv x x) :=
  inside env lang n (label := .refl) rfl (premises := []) (by simp [rules])
    fun _ m => nomatch m

theorem converts (n : ℕ) (x y : Pattern) (eq : (level .schematic env lang n).r x y) :
    Within env lang n (.conv x y) := by
  induction n generalizing x y with
  | zero =>
    change x = y at eq
    exact eq ▸ identical env lang 0 x
  | succ n ih =>
    change Relation.EqvGen (EquationClosure.Edge .schematic env lang (level .schematic env lang n))
      x y at eq
    induction eq with
    | rel _ _ edge =>
      cases edge with
      | @apply context redex contractum generated =>
        obtain ⟨path,source,dest⟩ :=
          (fill_iff_position redex contractum _ _).mp ⟨context,rfl,rfl⟩
        obtain ⟨generator,claims,ruled,children⟩ :=
          generator_within (inside env lang n) (T := level .schematic env lang n) ih generated
        exact assemble env lang (l := .edge path redex contractum generator) (qs := claims)
          (by simp [rules,edgeRule,source,dest,ruled]) children
    | refl a => exact identical env lang _ _
    | symm a b _ first =>
      exact inside env lang (n+1) (label := .symm) rfl (premises := [.conv a b]) rfl
        (by simpa using first)
    | trans a b c _ _ first last =>
      refine inside env lang (n+1) (label := .trans b) rfl
        (premises := [.conv a b,.conv b c]) rfl ?_
      simpa using And.intro first last

/-- At each stratum the same proof language is complete. A bound on
generations is not a bound on the number of transitivity steps,
the number of witnesses, or the size of the proof. -/
theorem within_iff (n : ℕ) (q : Claim) :
    Within env lang n q ↔ q.HoldsAt env lang (level .schematic env lang n) := by
  constructor
  · rintro ⟨p,ok,limit⟩
    exact sound_at env lang p ok limit
  · intro yes
    have read := converts env lang n
    have build : Internal env lang (Within env lang n) := inside env lang n
    cases q with
    | conv x y => exact read x y yes
    | step _ w _ => exact step_within build (T := level .schematic env lang n) read w yes
    | premise _ _ _ w _ => exact premise_within build (T := level .schematic env lang n) read w yes
    | premises _ _ _ ws _ =>
      exact premises_within build (T := level .schematic env lang n) read ws yes
    | members _ _ _ _ _ ws =>
      exact members_within build (T := level .schematic env lang n) read ws yes
    | modulo x y =>
      obtain ⟨s,t,before,⟨w,step⟩,after⟩ := yes
      refine build (label := .modulo s w t) rfl
        (premises := [.conv x s,.step s w t,.conv t y]) rfl ?_
      intro q m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact read _ _ before
      · exact step_within build (T := level .schematic env lang n) read w step
      · exact read _ _ after

def checkAt (n : ℕ) (q : Claim) (p : Proof) :=
  decide (p.depth ≤ n) && p.verify env lang q

theorem checkAt_iff (n : ℕ) (q : Claim) :
    (∃ p, checkAt env lang n q p) ↔ q.HoldsAt env lang (level .schematic env lang n) := by
  rw [← within_iff]
  simp only [checkAt,Within,Bool.and_eq_true,decide_eq_true_eq,and_comm]

theorem checkAt_sound {n : ℕ} {q : Claim} {p : Proof} (yes : checkAt env lang n q p) :
    q.HoldsAt env lang (level .schematic env lang n) :=
  (checkAt_iff env lang n q).mp ⟨p,yes⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting.Proof
