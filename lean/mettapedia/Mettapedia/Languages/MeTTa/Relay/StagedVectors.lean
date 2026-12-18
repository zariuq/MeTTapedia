module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ClosedCode
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerVectorsIdentity

/-!
# Staging in the vector-by-length presentation

This is the package where a vector at zero is unit and at successor is
a dependent pair. Its lookup checks a natural index together with a
bound. The signature contains identity elimination and the dependent
eliminator of vectors. It is not the package with free vector constructors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.StagedVectors

open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ClosedCode TypedEquality TypedEquality.Normalization
open TowerVectorsModel TowerVectorsLookup

variable (lv : LevelExpr Nat)

theorem no_void (t : Term Tower.Head 0) :
    ¬ Proof (rules lv) (.has .nil t (Term.embed voidC)) := by
  intro p
  apply void_empty lv (t := t.forget)
  simpa only [Judgment.forget,Context.forget,Term.forget_embed] using p.interpret

theorem no_empty_index (q : Term Tower.Head 0) :
    ¬ Proof (rules lv) (.has .nil q (.code (Term.embed (finC zeroC)))) := by
  intro p
  apply fin_zero_empty lv (t := q.forget)
  have run := (Proof.run p).interpret
  simpa only [Judgment.forget,Context.forget,Term.forget,Term.forget_embed] using run

theorem first_index :
    Proof (rules lv) (.has .nil (.literal (Term.embed fzC))
      (.code ((Term.embed (finC (succC zeroC))).reindex Fin.elim0))) :=
  Proof.literal (Proof.base (j := .typing .nil fzC (finC (succC zeroC)))
    (fin_one_inhabited lv))

variable {n : Nat} {Γ : Context Tower.Head n}

abbrev Object (n : Nat) := Term Tower.Head n

def arguments (a k xs i : Object n) : Term.Env Tower.Head 4 n :=
  Fin.cases (.run i) (Fin.cases (.run xs)
    (Fin.cases (.run k) (Fin.cases (.run a) Fin.elim0)))

def vector (a k : Object n) : Object n := .app (.app (.const vec) a) k
def indexType (k : Object n) : Object n :=
  .sigma (Term.embed numC) (.app (.app (.const below) (k.reindex wk)) (.var 0))

def lookup (a k xs i : Object n) : Object n :=
  (Term.embed (lookupTm (.var 3) (.var 2) (.var 1) (.var 0))).plug (arguments a k xs i)

/-- The vector and its index must refer to the *same* run of the
length code. No equality reflection or global code substitution. -/
theorem lookup_checked {a k xs i : Object n}
    (A : Proof (rules lv) (.has Γ a (.code (Term.embed U0))))
    (K : Proof (rules lv) (.has Γ k (.code (Term.embed numC))))
    (X : Proof (rules lv) (.has Γ xs (.code (vector (.run a) (.run k)))))
    (I : Proof (rules lv) (.has Γ i (.code (indexType (.run k))))) :
    Proof (rules lv) (.has Γ (lookup a k xs i) (.run a)) := by
  have original := Proof.base (j := .typing lookupCtx
    (lookupTm (.var 3) (.var 2) (.var 1) (.var 0)) (.var 3)) (lookup_typed lv)
  refine Proof.plug (σ := arguments a k xs i) original ?_
  intro j
  match j with
  | 0 => exact .run I
  | 1 => exact .run X
  | 2 => exact .run K
  | 3 => exact .run A

/-- Weak-head normalization concerns execution after interpreting the
stages. It need not give a normal form for the syntax held by a literal. -/
theorem whnf_after_forgetting {x A : Object 0}
    (given : Proof (rules lv) (.has .nil x A)) :
    ∃ r, WhRed (rules lv) roles x.forget r ∧ Whnf (rules lv) roles r :=
  TowerVectors.whnf_exists (T := A.forget) given.interpret .nil

theorem lookup_first {a k x xs : Object n}
    (A : Proof (rules lv) (.has Γ a (.code (Term.embed U0))))
    (K : Proof (rules lv) (.has Γ k (.code (Term.embed numC))))
    (X : Proof (rules lv) (.has Γ x (.code (.run a))))
    (T : Proof (rules lv) (.has Γ xs (.code (vector (.run a) (.run k))))) :
    Proof (rules lv) (.eqAt Γ
      ((Term.embed (lookupTm (.var 3) (succC (.var 2)) (.pair (.var 1) (.var 0)) fzC)).plug
        (arguments a k x xs))
      (.run x) (.run a)) := by
  have original := Proof.base (j := .equality fzCtx
    (lookupTm (.var 3) (succC (.var 2)) (.pair (.var 1) (.var 0)) fzC) (.var 1) (.var 3))
    (lookup_fz lv)
  refine Proof.plugEq (σ := arguments a k x xs) original ?_
  intro j
  match j with
  | 0 => exact .run T
  | 1 => exact .run X
  | 2 => exact .run K
  | 3 => exact .run A

open TowerVectorsIdentity

/-- Eliminate an alleged equality by transport, not by treating its
endpoints as convertible. A nonempty vector of empty elements would
supply an element by projection. -/
theorem impossible_length {k path : Tm Tower.Head 0}
    (tk : Typed (rules lv) .nil k numC) :
    ¬ Typed (rules lv) .nil path (.id numC zeroC (succC k)) := by
  intro tp
  have D := vecDeclared_rules lv
  have te : Typed (rules lv) .nil voidC U0 := void_typed lv
  have empty : SubstMor (rules lv) .nil .nil (fun i => i.elim0) := fun i => i.elim0
  have mor : SubstMor (rules lv) transportCtx .nil
      (consSub ttC (consSub path (consSub (succC k) (consSub zeroC
        (consSub voidC (fun i => i.elim0)))))) :=
    SubstMor.cons (SubstMor.cons (SubstMor.cons (SubstMor.cons (SubstMor.cons empty te)
      D.zero_typed) (D.succ_typed tk)) tp) (D.nil_typed te)
  have impossible := (transport_typed lv).substitute mor
  exact void_empty lv (D.fst_typed te tk impossible)

theorem no_staged_path {k : Tm Tower.Head 0} (q : Object 0)
    (tk : Typed (rules lv) .nil k numC) :
    ¬ Proof (rules lv) (.has .nil q (.code (Term.embed (.id numC zeroC (succC k))))) := by
  intro p
  apply impossible_length lv (path := q.forget) tk
  simpa only [Judgment.forget, Context.forget, Term.forget, Term.forget_embed]
    using (Proof.run p).interpret

theorem no_computed_path {k q : Object 0}
    (tk : Proof (rules lv) (.has .nil k (.code (Term.embed numC)))) :
    ¬ Proof (rules lv) (.has .nil q (.code (.id (Term.embed numC) (Term.embed zeroC)
      (.app (.const TowerNumbersModel.succ) (.run k))))) := by
  intro tp
  exact impossible_length lv (k := k.forget) (path := q.forget)
    (Proof.run tk).interpret (Proof.run tp).interpret

end Mettapedia.Languages.MeTTa.Relay.StagedVectors
