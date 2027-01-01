module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPathCodes

/-!
# One numerical test for all primitive premise certificates
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

open Mettapedia.OSLF.MeTTaIL Syntax
open Engine (RelationEnv)
open EngineCoded.Schematic (TuplesComputable)
open EngineCoded.Schematic.Uniform
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Claim)
open Mettapedia.Computability CodeComputable

def kind : Claim → Nat
  | .holds .step => 0
  | .holds .equation => 1
  | .path => 2
  | .apart => 3

scoped instance : Coded Claim := ⟨kind⟩

theorem kind_computable : CodeComputable kind := code'

variable {ι α : Type} [Coded ι] [Coded α]
    {env : ι → RelationEnv} {language : ι → LanguageDef.Source}
    (relations : TuplesComputable env) (data : CodeComputable fun i => Conversion.dataOf (language i))

def branch (c : Claim) (step equation path apart : Bool) :=
  match c with
  | .holds .step => step
  | .holds .equation => equation
  | .path => path
  | .apart => apart

private theorem branches {c : α → Claim} {s l p a : α → Bool}
    (which : CodeComputable c) (one : CodeComputable s) (law : CodeComputable l)
    (trace : CodeComputable p) (different : CodeComputable a) :
    CodeComputable fun i => branch (c i) (s i) (l i) (p i) (a i) := by
  have tag := kind_computable.comp which
  refine (CodeComputable.ite (nat_eq tag (const 0)) one
    (CodeComputable.ite (nat_eq tag (const 1)) law
      (CodeComputable.ite (nat_eq tag (const 2)) trace different))).of_eq ?_
  intro i
  cases h : c i with
  | holds r => cases r <;> simp [kind,branch]
  | path | apart => simp [kind,branch]

set_option maxHeartbeats 350000

include relations data

theorem test_of (m : Mode) {index : α → ι} {offers : α → m.Offers} {c : α → Claim}
    {x y : α → State} {depth : α → Nat} (idx : CodeComputable index)
    (supply : CodeComputable offers) (claim : CodeComputable c) (left : CodeComputable x)
    (right : CodeComputable y) (context : CodeComputable depth) :
    CodeComputable fun a => m.test (env (index a)) (language (index a))
      (offers a) (c a) (x a) (y a) (depth a) := by
  have step := list_any
    (test := fun a p => m.step (env (index a)) (language (index a)) (x a) p (y a))
    (fst.comp supply)
    (((step_computable relations data m).comp
      (pair (idx.comp fst) (pair (left.comp fst) (pair snd (right.comp fst))))).of_eq fun _ => rfl)
  have law := list_any
    (test := fun a p => equation (env (index a)) (language (index a)) (x a) p (y a))
    (fst.comp (snd.comp supply))
    (((equation_computable relations data).comp
      (pair (idx.comp fst) (pair (left.comp fst) (pair snd (right.comp fst))))).of_eq fun _ => rfl)
  have path := list_any
    (test := fun a p => replay (m.step (env (index a)) (language (index a))) (x a) p (y a))
    (snd.comp (snd.comp supply))
    (((path_computable relations data m).comp
      (pair (idx.comp fst) (pair (left.comp fst) (pair snd (right.comp fst))))).of_eq fun _ => rfl)
  have separation := apart_computable.comp (pair context (pair left right))
  refine (branches claim step law path separation).of_eq ?_
  intro i
  cases h : c i with
  | holds r => cases r <;> rfl
  | path | apart => rfl

theorem test_computable (m : Mode) :
    CodeComputable fun z : ι × m.Offers × Claim × Nat × State × State =>
      m.test (env z.1) (language z.1) z.2.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 z.2.2.2.1 :=
  test_of relations data m fst (fst.comp snd) (fst.comp (snd.comp snd))
    (fst.comp (snd.comp (snd.comp (snd.comp snd))))
    (snd.comp (snd.comp (snd.comp (snd.comp snd)))) (fst.comp (snd.comp (snd.comp snd)))

theorem bounded_computable (m : Mode) :
    CodeComputable fun z : ι × Nat × Claim × Nat × State × State =>
      m.test (env z.1) (language z.1) (m.generate z.2.1) z.2.2.1
        z.2.2.2.2.1 z.2.2.2.2.2 z.2.2.2.1 :=
  (test_computable relations data m).comp (pair fst
    (pair (m.generate_computable.comp (fst.comp snd)) (snd.comp snd)))

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
