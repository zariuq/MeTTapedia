module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityComposition

/-!
# The two indices of the shifted request

The closed function takes Down as an explicit argument. In its
open context, J is neutral and the term depends on the argument.
A separate closed beta example supplies an actual proof between
syntactically distinct indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

open AccessibleRecursion (transportMotive)

variable {n : Nat}

def Down : Term n := .id nat (succ zero) zero
def offered : Term n := succ (succ zero)
def asked : Term n := succ zero

def context : Context 1 := (.nil : Context 0).snoc Down

theorem down_type {Γ : Context n} : Has Γ Down (.head U) :=
  .idForm natural (.sort _) (successor origin) origin

theorem formed : CtxFormed extension context := .snoc .nil ⟨U,.sort _,down_type⟩

def raised (d : Term n) := shift (succ zero) zero d
def delivered (d : Term n) := along offered asked (raised d) (tag offered)
def witness (d : Term n) := compare offered asked (raised d)

theorem raised_typed {Γ : Context n} {d : Term n} (h : Has Γ d Down) :
    Has Γ (raised d) (.id nat offered asked) :=
  shift_typed (successor origin) origin h

theorem delivered_typed {Γ : Context n} {d : Term n} (h : Has Γ d Down) :
    Has Γ (delivered d) (value asked) :=
  along_typed (successor (successor origin)) (successor origin)
    (raised_typed h) (section_typed (successor (successor origin)))

theorem witness_typed {Γ : Context n} {d : Term n} (h : Has Γ d Down) :
    Has Γ (witness d) (.id (value asked) (delivered d) (tag asked)) :=
  compare_typed (successor (successor origin)) (successor origin) (raised_typed h)

theorem parameter :
    Has context (raised (.var 0)) (.id nat offered asked) ∧
    Has context (delivered (.var 0)) (value asked) ∧
    Has context (witness (.var 0)) (.id (value asked) (delivered (.var 0)) (tag asked)) :=
  ⟨raised_typed (.var 0),delivered_typed (.var 0),witness_typed (.var 0)⟩

theorem abstracted :
    Has .nil (.lam (delivered (.var 0))) (.pi Down (value asked)) ∧
    Has .nil (.lam (witness (.var 0)))
      (.pi Down (.id (value asked) (delivered (.var 0)) (tag asked))) := by
  have result : Has context (value asked) (.head U) := family (successor origin)
  have compareType : Has context (.id (value asked) (delivered (.var 0)) (tag asked))
      (.head U) := .idForm result (.sort _) parameter.2.1 (section_typed (successor origin))
  exact ⟨.lamIntro (.piForm down_type (.sort _) result (.sort _) (.sorts _ _))
      (.sort _) parameter.2.1,
    .lamIntro (.piForm down_type (.sort _) compareType (.sort _) (.sorts _ _))
      (.sort _) parameter.2.2⟩

theorem neutral :
    Neutral setting.roles (delivered (.var 0 : Term 1)) ∧
    Whnf extension setting.roles (delivered (.var 0 : Term 1)) := by
  let B : Term 2 := .id nat (succ (rename wk (succ zero))) (succ (.var 0))
  have p : Neutral setting.roles (raised (.var 0 : Term 1)) :=
    Neutral.stuck_single (before := [nat,succ zero,transportMotive B,.refl offered,zero])
      (after := []) declared.role rfl (.var 0)
  have u : Neutral setting.roles (delivered (.var 0 : Term 1)) :=
    Neutral.stuck_single
      (before := [nat,offered,transportMotive (value (.var 0)),tag offered,asked])
      (after := []) declared.role rfl p
  exact ⟨u,u.whnf setting.shape⟩

theorem different_proofs {p q : Term n} : delivered p = delivered q ↔ p = q := by
  constructor
  · intro eq
    exact (Tm.app.inj (Tm.app.inj eq).2).2
  · exact congrArg delivered

def redex : Term 0 := .app (.lam (succ (.var 0))) zero

theorem beta :
    Has .nil redex nat ∧ Has .nil (.refl redex) (.id nat redex asked) := by
  have body : Has (.snoc .nil nat) (succ (.var 0)) nat := successor (.var 0)
  have typed : Has .nil redex nat :=
    TypedEquality.Derivable.appElim (.lamIntro arrow (.sort _) body) origin
  have eq : Equal extension .nil redex asked nat :=
    TypedEquality.Derivable.betaPi arrow (.sort _) body origin
  exact ⟨typed,.conv (.reflIntro typed)
    (.idCong (.refl natural) (.sort _) (.refl typed) eq) (.sort _)⟩

theorem closed :
    redex ≠ asked ∧
    Has .nil (along redex asked (.refl redex) (tag redex)) (value asked) ∧
    Has .nil (compare redex asked (.refl redex))
      (.id (value asked) (along redex asked (.refl redex) (tag redex)) (tag asked)) :=
  ⟨(by intro eq; cases eq),
    along_typed beta.1 (successor origin) beta.2 (section_typed beta.1),
    compare_typed beta.1 (successor origin) beta.2⟩

#print axioms formed
#print axioms abstracted
#print axioms neutral
#print axioms different_proofs
#print axioms closed

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
