module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagReadback

/-! # Open-bag state identity: separating examples
A path is independent of root order. Local port profiles cannot tell a
four-cycle from two two-cycles; a single global name witness can.
Normalized bags are not keys for arbitrary outstanding equations. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagControls
open Mettapedia.Logic.LP UnificationRenaming NameAlignment OpenBagVariants OpenBagProfiles OpenBagKey
abbrev S : LPSignature := ⟨Nat,Nat,Empty,Empty.elim,Unit,fun _ => 2⟩
def edge (a b : Nat) : Term S := .app () (fun i => if i.val=0 then .var a else .var b)
def chain := [edge 0 1,edge 1 2]
def other := [edge 0 1,edge 2 0]
def ring := [edge 0 1,edge 1 2,edge 2 3,edge 3 0]
def pairs := [edge 0 1,edge 1 0,edge 2 3,edge 3 2]

theorem edge_rename (e : Equiv.Perm Nat) (a b : Nat) : rename e (edge a b) = edge (e a) (e b) := by
  simp only [edge,rename_app]; congr 1; funext i; split <;> rfl

theorem edge_same (a b c d : Nat) : edge a b = edge c d ↔ a=c ∧ b=d := by
  constructor
  · intro eq
    obtain ⟨_,children⟩ := Term.app.inj eq
    have ch := eq_of_heq children
    have l := congrFun ch (0 : Fin 2)
    have r := congrFun ch (1 : Fin 2)
    simpa using And.intro l r
  · rintro ⟨rfl,rfl⟩; rfl

theorem same_chain : Same ∅ chain other := by
  let e := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
  refine ⟨e,by simp [Fixes],?_⟩
  have shape : chain.map (rename e) = [edge 2 0,edge 0 1] := by
    simp only [chain,List.map_cons,List.map_nil,edge_rename]
    simp [e,Equiv.swap_apply_def]
  rw [shape]; exact List.Perm.swap _ _ []

theorem ring_separates : ¬ Same ∅ ring pairs := by
  rintro ⟨e,h⟩
  have back := (inverse h).2
  have obs (x y : Nat) (mem : edge x y ∈ pairs) : edge (e.symm x) (e.symm y) ∈ ring :=
    edge_rename e.symm x y ▸ back.mem_iff.mp (List.mem_map_of_mem mem)
  have f := obs 0 1 (by simp [pairs])
  have g := obs 1 0 (by simp [pairs])
  simp only [ring,List.mem_cons,List.mem_nil_iff,or_false,edge_same] at f g
  omega

/-- All four names have the same unary incidence data on either side. -/
theorem profiles_do_not_decide :
    (∀ i j : Fin 4, (incidence ∅ ring i.val).Perm (incidence ∅ pairs j.val)) ∧ ¬ Same ∅ ring pairs := by
  refine ⟨?_,ring_separates⟩
  decide +kernel

theorem protected_interface :
    Same ∅ [edge 0 1] [edge 1 0] ∧ ¬ Same {0} [edge 0 1] [edge 1 0] := by
  constructor
  · refine ⟨Equiv.swap 0 1,by simp [Fixes],?_⟩; simp [edge_rename]
  · rintro ⟨e,fix,p⟩
    have k := fix 0 (by simp)
    simp [List.map_cons,edge_rename,edge_same,k] at p

/-- The state with one live unknown and two different residual equations
has identical raw atoms. Their observable readbacks cannot agree. -/
theorem raw_bag_omits_tells :
    let t : Term S := .var 0
    let a : Term S := .const 1
    let b : Term S := .const 2
    Same {0} [t] [t] ∧ (∃ δ, Unifies δ [(t,a)] ∧ δ.applyTerm t = a) ∧
      ¬ ∃ δ, Unifies δ [(t,b)] ∧ δ.applyTerm t = a := by
  refine ⟨reflexive _ _,⟨fun _ => .const 1,by simp [Unifies,Subst.applyTerm],rfl⟩,?_⟩
  rintro ⟨δ,ok,read⟩
  have h := ok _ (.head _)
  change δ 0 = .const 2 at h
  change δ 0 = .const 1 at read
  rw [read] at h; cases h

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagControls
