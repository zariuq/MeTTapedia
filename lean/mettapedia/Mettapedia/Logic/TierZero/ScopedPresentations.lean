module

public import Mettapedia.Logic.TierZero.ScopedFlat
public import Mettapedia.Logic.TierZero.ScopedFrames
public import Mettapedia.Logic.TierZero.Adequacy.CertificateGSLT
public import Mettapedia.Logic.TierZero.Adequacy.NativeRulePresentations

@[expose] public section

/-! # Existing presentations as guests of the scoped kernels

A presentation may use its own computable side judgments. In its embedding,
non-side premises inherit the entire caller context. Each open hypothesis is
available at its original index. This admits an independent comparison with the
static Micromath calculus and the protected Transform execution of a validated
certificate GSLT.
-/

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped
open TierZero PresentationTransport
universe u

abbrev embed (P : Presentation.{u}) : Theory where
  Decl := P.J
  J := P.J
  Rule := P.R × P.A
  lookupLocal Γ i := Γ[i]?
  instanceAt _ k := (P.inst k.1 k.2).map fun (ps,c) =>
    ((obligations P ps).map (fun p => ([],p)),c)

theorem embed_iff (P : Presentation.{u}) (Γ : List P.J) (j : P.J) :
    Derives (embed P) [] (Γ,j) ↔ Derivable P Γ j := by
  constructor
  · intro h
    refine Derives.rec (T := embed P) (lib := []) (motive := fun s _ => Derivable P s.1 s.2)
      (fun m => False.elim (List.not_mem_nil m)) ?_ ?_ h
    · intro ctx i claim read
      exact .hyp (List.mem_of_getElem? read)
    · intro ctx k ps c hit _ ih
      obtain ⟨r,a⟩ := k
      cases src : P.inst r a with
      | none => simp [embed,src] at hit
      | some row =>
        obtain ⟨qs,d⟩ := row
        simp [embed,src] at hit
        obtain ⟨rfl,rfl⟩ := hit
        apply Derivable.rule src
        intro p mem side
        exact ih ([],p) (List.mem_map.mpr ⟨p,mem_obligations.mpr ⟨mem,side⟩,rfl⟩)
  · intro h
    induction h with
    | hyp mem =>
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
      exact .localAt hi
    | @rule r a ps c hit _ ih =>
      apply Derives.applyRule (T := embed P) (r := (r,a))
        (ps := (obligations P ps).map fun p => ([],p)) (by simp [embed,hit])
      intro q mem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      obtain ⟨m,side⟩ := mem_obligations.mp hp
      exact ih p m side

/-- A fixed schematic flat program may cover infinitely many ground instances.
Its open walk and a family of finite specializations have exactly the same scope. -/
theorem schematic_iff_specializations (P : Presentation.{u}) [DecidableEq P.J]
    (Γ : List P.J) (j : P.J) :
    (∃ g root, check (P := P) Γ g root j = true) ↔
      ∃ keys : List (Flat.Key (embed P)), ∃ tape root,
        check (P := Flat.machine (Flat.install (embed P) keys)) []
          (Flat.code _ tape) root (Γ,j) = true :=
  (check_iff_derivable (P := P) Γ j).trans
    ((embed_iff P Γ j).symm.trans (Flat.flat_iff (T := embed P) [] (Γ,j)).symm)

open Mettapedia.Languages.Micromath in
/-- Each actual static Micromath theorem has a finite specialized image and conversely. -/
theorem flat_iff_micromath (axioms : List Claim) (claim : Claim) :
    let T := embed (ofWitness (Checking.interface axioms))
    (∃ keys : List (Flat.Key T), ∃ tape root,
      check (P := Flat.machine (Flat.install T keys)) [] (Flat.code _ tape) root ([],claim) = true) ↔
    Mettapedia.Languages.Micromath.Derives (Checking.basis axioms) claim := by
  exact (Flat.flat_iff (T := embed (ofWitness (Checking.interface axioms))) [] ([],claim)).trans ((embed_iff (ofWitness (Checking.interface axioms)) [] claim).trans
    ((ofWitness_derives_iff (Checking.interface axioms) claim).trans
      (Checking.generic_derives_iff_source axioms claim)))

open Mettapedia.Languages

/-- Borrowed MM0 proof cursors expose the signature, definitions, theorem table,
context and hypotheses used by the source judgment. -/
theorem frames_iff_mm0 (scope : MM0.Kernel.BorrowedProofCursor.Scope) (goal : MM0.Kernel.Preterm) :
    (∃ tape, Frames.exec (T := embed (ofWitness (MM0.Kernel.BorrowedProofCursor.interface scope)))
      [] [[([],goal)]] tape = some []) ↔ MM0.Kernel.Derives scope.signature scope.definitions
        scope.theorems scope.context scope.hypotheses goal := by
  let P := ofWitness (MM0.Kernel.BorrowedProofCursor.interface scope)
  exact (Frames.frames_iff (T := embed P) [] ([],goal)).trans
    ((embed_iff P [] goal).trans ((check_iff_derivable (P := P) [] goal).symm.trans
      (Adequacy.NativeRulePresentations.mm0 scope goal)))

/-- The selected HOL Light axiom policy remains part of the proof authority. -/
theorem graph_iff_hol (policy : OpenTheory.AxiomPolicy) [DecidablePred policy] (goal : OpenTheory.Theorem) :
    (∃ dag root, checkGraph (T := embed (ofWitness (HOLLight.ruleWitness policy)))
      [] dag root ([],goal) = true) ↔ Mettapedia.Logic.Derives (HOLLight.Rule policy) goal := by
  let P := ofWitness (HOLLight.ruleWitness policy)
  exact (graph_iff (T := embed P) [] ([],goal)).trans
    ((embed_iff P [] goal).trans (ofWitness_derives_iff (HOLLight.ruleWitness policy) goal))

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.GSLT.LanguageDef Mettapedia.GSLT.LanguageDef.CertificateGSLT
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceKernelReachability in
/-- For validated certificate languages, scoped frame acceptance has an actual
protected Transform reachability semantics. -/
theorem frames_iff_protected_transform (d : ValidatedCalculusLanguageDef) (j : Pattern) :
    (∃ cs, Frames.exec (T := embed (Adequacy.GSLT.presentation d)) [] [[([],j)]] cs = some []) ↔
    Reaches d j :=
  (Frames.frames_iff (T := embed (Adequacy.GSLT.presentation d)) [] ([],j)).trans ((embed_iff (Adequacy.GSLT.presentation d) [] j).trans
    ((check_iff_derivable (P := Adequacy.GSLT.presentation d) [] j).symm.trans
      (Adequacy.GSLT.accepts_iff_protected_run d j)))

end Mettapedia.Logic.TierZero.Scoped

end
