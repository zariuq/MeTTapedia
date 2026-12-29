module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternMatching
public import Mettapedia.Logic.LP.DirectionalMatching

/-!
# Fusing adjacent pattern matches

Suppose an outer pattern binds a fresh variable and the next match
takes that variable apart. If the variable is private to the two
patterns it can be eliminated. We prove equality of solutions on
all the remaining variables, including shared variables and repeated
occurrences. No enumeration of ground values is involved.

The syntactic check uses the PeTTa pattern interpretation. Substitution
of text alone would be unsound when it changes the role of `cons`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PatternFusion

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (matchValue matchValue_sound matchValue_complete)
open ValuePatternLanguage

abbrev Assignment := (Bool × String) → Atom

def encode (σ : Assignment) : Env := fun k => value (σ k)

def Agrees (σ : Assignment) (e : Subst) :=
  ∀ n a, e.lookup n = some a → σ (false,n) = a

def Fits (e : Subst) (p v : Atom) (σ : Assignment) :=
  ∃ b, matchValue e p v = some b ∧ Agrees σ b

theorem fits_iff (e : Subst) (p v : Atom) (σ : Assignment) :
    Fits e p v σ ↔ Agrees σ e ∧ (encode σ).applyTerm (pattern false p) = value v := by
  constructor
  · rintro ⟨b,h,g⟩
    have m := matchValue_sound h
    exact ⟨fun n a old => g _ _ (m.lookupExtends _ _ old),
      matched_image m false (encode σ) fun n a hit => congrArg value (g _ _ hit)⟩
  · rintro ⟨g,h⟩
    obtain ⟨b,m,readback⟩ := image_matched e p v false (encode σ)
      (fun n a e => by simp [encode,g n a e]) (h ▸ read_value v)
    exact ⟨b,matchValue_complete m,fun n a k => by simpa [encode] using readback n a k⟩

private theorem update_agrees {e : Subst} {x : String} (fresh : e.lookup x = none)
    (σ : Assignment) (u : Atom) :
    Agrees (Function.update σ (false,x) u) e ↔ Agrees σ e := by
  have unchanged (n : String) (a : Atom) (h : e.lookup n = some a) :
      Function.update σ (false,x) u (false,n) = σ (false,n) := by
    have ne : n ≠ x := by rintro rfl;rw [fresh] at h;cases h
    simp [ne]
  exact ⟨fun a n t h => (unchanged n t h).symm.trans (a n t h),
    fun a n t h => (unchanged n t h).trans (a n t h)⟩

/-- The selected variable really receives a PeTTa value. This excludes
an improper list tail masquerading as an arbitrary substitution. -/
private theorem proper {d : Env} {t : T} {v : Atom} {x : Bool × String}
    (used : x ∈ t.freeVars) (hit : d.applyTerm t = value v) :
    ∃ a, d x = value a := by
  induction t generalizing v with
  | var y =>
    obtain rfl : x = y := by simpa [Mettapedia.Logic.LP.Term.freeVars] using used
    exact ⟨v,hit⟩
  | const _ => simp [Mettapedia.Logic.LP.Term.freeVars] at used
  | app f args ih =>
    cases f
    cases v with
    | symbol _ | grounded _ | var _ => cases hit
    | expression vs =>
      cases vs with
      | nil => cases hit
      | cons a rest =>
        have same : (fun i : Fin 2 => d.applyTerm (args i)) =
            Fin.cases (value a) (Fin.cases (values rest) Fin.elim0) :=
          eq_of_heq (Mettapedia.Logic.LP.Term.app.inj hit).2
        obtain ⟨i,inside⟩ := Mettapedia.Logic.LP.Term.mem_freeVars_app.mp used
        change Fin 2 at i
        fin_cases i
        · exact ih 0 inside (v := a) (congrFun same 0)
        · exact ih 1 inside (v := .expression rest) (congrFun same 1)

/-- This condition is a test on the two patterns and the proposed
replacement. It makes no reference to a subject or a successful match. -/
def replace (x : String) (inner : Atom) : Env :=
  fun k => if k = (false,x) then pattern false inner else .var k

structure Fusion (x : String) (outer inner combined : Atom) : Prop where
  used : (false,x) ∈ (pattern false outer).freeVars
  fresh : (false,x) ∉ (pattern false inner).freeVars
  structure_eq : pattern false combined = (replace x inner).applyTerm (pattern false outer)

variable {e : Subst} {x : String} {outer inner combined : Atom}

private theorem updated_inner (ok : Fusion x outer inner combined) (σ : Assignment) (a : Atom) :
    (encode (Function.update σ (false,x) a)).applyTerm (pattern false inner) =
      (encode σ).applyTerm (pattern false inner) := by
  apply Mettapedia.Logic.LP.Narrowing.Subst.applyTerm_congr
  intro k mem
  have ne : k ≠ (false,x) := fun eq => ok.fresh (eq ▸ mem)
  simp [encode,Function.update_of_ne ne]

private theorem materialized (σ : Assignment) {a : Atom}
    (hit : (encode σ).applyTerm (pattern false inner) = value a) (x : String) :
    (encode σ).comp (replace x inner) = encode (Function.update σ (false,x) a) := by
  funext k
  by_cases same : k = (false,x)
  · subst k
    simp only [Mettapedia.Logic.LP.Subst.comp,replace,↓reduceIte,hit]
    simp [encode]
  · simp [Mettapedia.Logic.LP.Subst.comp,replace,same,encode,
      Mettapedia.Logic.LP.Subst.applyTerm,Function.update_of_ne same]

theorem fused (ok : Fusion x outer inner combined) (fresh : e.lookup x = none)
    (v : Atom) (σ : Assignment) :
    Fits e combined v σ ↔
      ∃ a, Fits e outer v (Function.update σ (false,x) a) ∧
        (encode σ).applyTerm (pattern false inner) = value a := by
  simp only [fits_iff,update_agrees fresh,ok.structure_eq,← Mettapedia.Logic.LP.Subst.applyTerm_comp]
  constructor
  · rintro ⟨same,hit⟩
    obtain ⟨a,atX⟩ := proper ok.used hit
    have inside : (encode σ).applyTerm (pattern false inner) = value a := by
      simpa only [Mettapedia.Logic.LP.Subst.comp,replace,↓reduceIte] using atX
    rw [materialized σ inside] at hit
    exact ⟨a,⟨same,hit⟩,inside⟩
  · rintro ⟨a,⟨same,hit⟩,inside⟩
    rw [materialized σ inside]
    exact ⟨same,hit⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.PatternFusion
