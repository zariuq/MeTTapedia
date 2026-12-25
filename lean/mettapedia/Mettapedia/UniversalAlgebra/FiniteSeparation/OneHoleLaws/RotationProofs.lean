module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.MirrorAndRotation

/-!
# Implications in finite magmas from rotations (generated)

Each theorem says that no finite model of a law separates the two terms
of the conclusion (its variables are parameters). The numbers are those of the Equational Theories Project. Proof: `rotation_criterion` with the law's
rotations, each certified by its context split, and an explicit chain of single rewrite steps.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.OneHoleLaws.RotationProofs

open Magma Magma.MirrorAndRotation

/-- Law 1086, `X = (Y*((X*(Y*Y))*Y))`, implies law 1832, `a = ((a*(a*a))*(a*a))`, in every finite magma. -/
theorem not_finSepM_1086_1832 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))] (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.var 1))), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.ap (.var 1) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.var 10))))

/-- Law 1086, `X = (Y*((X*(Y*Y))*Y))`, implies law 1898, `a = ((b*(a*b))*(b*b))`, in every finite magma. -/
theorem not_finSepM_1086_1898 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))] (.var 10) (.ap (.ap (.var 11) (.ap (.var 10) (.var 11))) (.ap (.var 11) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.var 1))), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.ap (.var 1) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.ap (.var 10) (.var 11))) (.ap (.var 11) (.var 11))))

/-- Law 1086, `X = (Y*((X*(Y*Y))*Y))`, implies law 2644, `a = (((a*a)*(a*a))*a)`, in every finite magma. -/
theorem not_finSepM_1086_2644 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))] (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.var 10)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.var 1))), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.var 10)))

/-- Law 1086, `X = (Y*((X*(Y*Y))*Y))`, implies law 2710, `a = (((b*a)*(b*b))*b)`, in every finite magma. -/
theorem not_finSepM_1086_2710 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.var 11))) (.var 11)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.ap (.var 1) (.var 1))) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.var 1))), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.left .hole (.ap (.var 1) (.var 1))) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.var 11))) (.var 11)))

/-- Law 1113, `X = (Y*((Y*(X*Y))*Y))`, implies law 2441, `a = ((a*((a*a)*a))*a)`, in every finite magma. -/
theorem not_finSepM_1113_2441 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))))] (.var 10) (.ap (.ap (.var 10) (.ap (.ap (.var 10) (.var 10)) (.var 10))) (.var 10)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.right (.var 1) (.left .hole (.var 1))) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.right (.var 1) (.left .hole (.var 1))) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.var 1))), (.right (.var 1) (.left .hole (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.right (.var 1) .hole) (.var 1))), (.left .hole (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.right (.var 1) (.left .hole (.var 1))) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.ap (.ap (.var 10) (.var 10)) (.var 10))) (.var 10)))

/-- Law 1113, `X = (Y*((Y*(X*Y))*Y))`, implies law 2534, `a = ((b*((b*a)*b))*b)`, in every finite magma. -/
theorem not_finSepM_1113_2534 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))))] (.var 10) (.ap (.ap (.var 11) (.ap (.ap (.var 11) (.var 10)) (.var 11))) (.var 11)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.right (.var 1) (.left .hole (.var 1))) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.right (.var 1) (.left .hole (.var 1))) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.var 1))), (.right (.var 1) (.left .hole (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.right (.var 1) .hole) (.var 1))), (.left .hole (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.right (.var 1) (.left .hole (.var 1))) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.ap (.ap (.var 11) (.var 10)) (.var 11))) (.var 11)))

/-- Law 118, `X = (Y*((X*Y)*Y))`, implies law 274, `a = (((b*a)*b)*b)`, in every finite magma. -/
theorem not_finSepM_118_274 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 10)) (.var 11)) (.var 11)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.left .hole (.var 1)) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.left .hole (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.var 1))), (.left .hole (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.left .hole (.var 1)) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 10)) (.var 11)) (.var 11)))

/-- Law 118, `X = (Y*((X*Y)*Y))`, implies law 4435, `(a*(b*a)) = ((a*b)*a)`, in every finite magma. -/
theorem not_finSepM_118_4435 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))] (.ap (.var 10) (.ap (.var 11) (.var 10))) (.ap (.ap (.var 10) (.var 11)) (.var 10)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.left .hole (.var 1)) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.left .hole (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.var 1))), (.left .hole (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.left .hole (.var 1)) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans (Derives.cong (Derives.refl (.var 10)) (Derives.cong ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 11) (.ap (.ap (.ap (.var 10) (.var 11)) (.var 10)) (.var 10))) (Derives.refl (.var 10)))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))) (by decide) (fun n => if n = 0 then (.ap (.ap (.var 10) (.var 11)) (.var 10)) else if n = 1 then (.var 10) else MagmaTerm.var n))) : Derives LAWS (.ap (.var 10) (.ap (.ap (.ap (.ap (.var 10) (.var 11)) (.var 10)) (.var 10)) (.var 10))) (.ap (.ap (.var 10) (.var 11)) (.var 10))))

/-- Law 1289, `X = (Y*(((X*Y)*Y)*Y))`, implies law 3116, `a = ((((b*a)*b)*b)*b)`, in every finite magma. -/
theorem not_finSepM_1289_3116 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1))))] (.var 10) (.ap (.ap (.ap (.ap (.var 11) (.var 10)) (.var 11)) (.var 11)) (.var 11)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 0) (.var 1))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.left (.left .hole (.var 1)) (.var 1)) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.left (.left .hole (.var 1)) (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.var 1))), (.left (.left .hole (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.left .hole (.var 1)) (.var 1))), (.left .hole (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.left (.left .hole (.var 1)) (.var 1)) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 11) (.var 10)) (.var 11)) (.var 11)) (.var 11)))

/-- Law 1519, `X = ((Y*Y)*(X*(Y*Y)))`, implies law 2035, `a = (((a*a)*a)*(a*a))`, in every finite magma. -/
theorem not_finSepM_1519_2035 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))] (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 10) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))] ++ [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))]) (R := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) .hole), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 1) (.var 1)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 10) (.var 10))))

/-- Law 1519, `X = ((Y*Y)*(X*(Y*Y)))`, implies law 2128, `a = (((b*b)*a)*(b*b))`, in every finite magma. -/
theorem not_finSepM_1519_2128 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 11) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))] ++ [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))]) (R := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) .hole), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 1) (.var 1)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 11) (.var 11))))

/-- Law 1523, `X = ((Y*Y)*(X*(Z*Z)))`, implies law 2035, `a = (((a*a)*a)*(a*a))`, in every finite magma. -/
theorem not_finSepM_1523_2035 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))] (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 10) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))] ++ [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]) (R := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) .hole), (.left .hole (.ap (.var 2) (.var 2))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 2) (.var 2)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else if n = 2 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 10) (.var 10))))

/-- Law 1523, `X = ((Y*Y)*(X*(Z*Z)))`, implies law 2038, `a = (((a*a)*a)*(b*b))`, in every finite magma. -/
theorem not_finSepM_1523_2038 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))] (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 11) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))] ++ [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]) (R := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) .hole), (.left .hole (.ap (.var 2) (.var 2))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 2) (.var 2)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 11) (.var 11))))

/-- Law 1523, `X = ((Y*Y)*(X*(Z*Z)))`, implies law 2124, `a = (((b*b)*a)*(a*a))`, in every finite magma. -/
theorem not_finSepM_1523_2124 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 10) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))] ++ [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]) (R := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) .hole), (.left .hole (.ap (.var 2) (.var 2))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 2) (.var 2)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 10) (.var 10))))

/-- Law 1523, `X = ((Y*Y)*(X*(Z*Z)))`, implies law 2128, `a = (((b*b)*a)*(b*b))`, in every finite magma. -/
theorem not_finSepM_1523_2128 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 11) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))] ++ [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]) (R := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) .hole), (.left .hole (.ap (.var 2) (.var 2))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 2) (.var 2)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 11) (.var 11))))

/-- Law 1523, `X = ((Y*Y)*(X*(Z*Z)))`, implies law 2132, `a = (((b*b)*a)*(c*c))`, in every finite magma. -/
theorem not_finSepM_1523_2132 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 12) (.var 12))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))] ++ [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]) (R := [((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) .hole), (.left .hole (.ap (.var 2) (.var 2))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.ap (.var 1) (.var 1)) (.left .hole (.ap (.var 2) (.var 2)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 12) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 12) (.var 12))))

/-- Law 2128, `X = (((Y*Y)*X)*(Y*Y))`, implies law 1426, `a = ((a*a)*(a*(a*a)))`, in every finite magma. -/
theorem not_finSepM_2128_1426 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))] (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.var 10) (.var 10)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.ap (.var 1) (.var 1))), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 1) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.var 10) (.var 10)))))

/-- Law 2128, `X = (((Y*Y)*X)*(Y*Y))`, implies law 1519, `a = ((b*b)*(a*(b*b)))`, in every finite magma. -/
theorem not_finSepM_2128_1519 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))] (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 11) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 1) (.var 1))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.ap (.var 1) (.var 1))), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 1) (.var 1))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 1) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 11) (.var 11)))))

/-- Law 2132, `X = (((Y*Y)*X)*(Z*Z))`, implies law 1426, `a = ((a*a)*(a*(a*a)))`, in every finite magma. -/
theorem not_finSepM_2132_1426 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))] (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.var 10) (.var 10)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 2) (.var 2))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.ap (.var 2) (.var 2))), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 2) (.var 2))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else if n = 2 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.var 10) (.var 10)))))

/-- Law 2132, `X = (((Y*Y)*X)*(Z*Z))`, implies law 1429, `a = ((a*a)*(a*(b*b)))`, in every finite magma. -/
theorem not_finSepM_2132_1429 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))] (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.var 11) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 2) (.var 2))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.ap (.var 2) (.var 2))), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 2) (.var 2))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.var 11) (.var 11)))))

/-- Law 2132, `X = (((Y*Y)*X)*(Z*Z))`, implies law 1515, `a = ((b*b)*(a*(a*a)))`, in every finite magma. -/
theorem not_finSepM_2132_1515 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))] (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 10) (.var 10)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 2) (.var 2))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.ap (.var 2) (.var 2))), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 2) (.var 2))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 10) (.var 10)))))

/-- Law 2132, `X = (((Y*Y)*X)*(Z*Z))`, implies law 1519, `a = ((b*b)*(a*(b*b)))`, in every finite magma. -/
theorem not_finSepM_2132_1519 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))] (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 11) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 2) (.var 2))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.ap (.var 2) (.var 2))), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 2) (.var 2))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 11) (.var 11)))))

/-- Law 2132, `X = (((Y*Y)*X)*(Z*Z))`, implies law 1523, `a = ((b*b)*(a*(c*c)))`, in every finite magma. -/
theorem not_finSepM_2132_1523 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))] (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 12) (.var 12)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2)))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.ap (.var 2) (.var 2))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 2) (.var 2))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.ap (.var 2) (.var 2))), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.ap (.var 2) (.var 2))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 12) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 12) (.var 12)))))

/-- Law 229, `X = ((Y*(Y*X))*Y)`, implies law 125, `a = (b*((b*a)*b))`, in every finite magma. -/
theorem not_finSepM_229_125 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)))] (.var 10) (.ap (.var 11) (.ap (.ap (.var 11) (.var 10)) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)))] ++ [((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.var 1) (.right (.var 1) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) .hole) (.var 1)), (.right (.var 1) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.var 11) (.ap (.ap (.var 11) (.var 10)) (.var 11))))

/-- Law 2338, `X = ((Y*(Y*(Y*X)))*Y)`, implies law 4435, `(a*(b*a)) = ((a*b)*a)`, in every finite magma. -/
theorem not_finSepM_2338_4435 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0)))) (.var 1)))] (.ap (.var 10) (.ap (.var 11) (.var 10))) (.ap (.ap (.var 10) (.var 11)) (.var 10)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0)))) (.var 1)))] ++ [((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0)))) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0)))) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0)))) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.var 1) (.right (.var 1) (.right (.var 1) .hole))) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.var 1) (.right (.var 1) (.right (.var 1) .hole))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) .hole) (.var 1)), (.right (.var 1) (.right (.var 1) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)), (.right (.var 1) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) (.right (.var 1) (.right (.var 1) .hole))) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans (Derives.cong (Derives.refl (.var 10)) (Derives.cong ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 11) (.ap (.var 10) (.ap (.var 10) (.ap (.ap (.var 10) (.var 11)) (.var 10))))) (Derives.refl (.var 10)))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1))))) (by decide) (fun n => if n = 0 then (.ap (.ap (.var 10) (.var 11)) (.var 10)) else if n = 1 then (.var 10) else MagmaTerm.var n))) : Derives LAWS (.ap (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.ap (.ap (.var 10) (.var 11)) (.var 10)))) (.var 10))) (.ap (.ap (.var 10) (.var 11)) (.var 10))))

/-- Law 2541, `X = ((Y*((Y*Y)*X))*Y)`, implies law 1629, `a = ((a*a)*((a*a)*a))`, in every finite magma. -/
theorem not_finSepM_2541_1629 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))] (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))] ++ [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 1) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 1) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) .hole) (.var 1)), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 1) (.var 0)) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.var 10))))

/-- Law 2541, `X = ((Y*((Y*Y)*X))*Y)`, implies law 1729, `a = ((b*b)*((b*a)*b))`, in every finite magma. -/
theorem not_finSepM_2541_1729 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))] (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 11) (.var 10)) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))] ++ [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 1) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 1) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) .hole) (.var 1)), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 1) (.var 0)) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 11) (.var 10)) (.var 11))))

/-- Law 2541, `X = ((Y*((Y*Y)*X))*Y)`, implies law 817, `a = (a*((a*a)*(a*a)))`, in every finite magma. -/
theorem not_finSepM_2541_817 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))] (.var 10) (.ap (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))] ++ [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 1) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 1) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) .hole) (.var 1)), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))))

/-- Law 2541, `X = ((Y*((Y*Y)*X))*Y)`, implies law 917, `a = (b*((b*b)*(a*b)))`, in every finite magma. -/
theorem not_finSepM_2541_917 : ¬ FinSepM [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))] (.var 10) (.ap (.var 11) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))] ++ [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 1) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 1) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.var 0))) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) .hole) (.var 1)), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.var 1) (.right (.ap (.var 1) (.var 1)) .hole)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.var 11) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.var 11)))))

/-- Law 2744, `X = (((Y*Y)*(Y*X))*Y)`, implies law 1223, `a = (a*(((a*a)*a)*a))`, in every finite magma. -/
theorem not_finSepM_2744_1223 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 1) (.var 0))) (.var 1)))] (.var 10) (.ap (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 1) (.var 0))) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 1) (.var 0))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 1) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 1) (.var 0))) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 1) (.var 0))) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 1) (.var 0))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.var 1) (.ap (.var 0) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 1) (.var 0))) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.var 1) (.var 1)) (.right (.var 1) .hole)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.ap (.var 1) (.var 1)) (.right (.var 1) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)), (.right (.var 1) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.var 1)) (.right (.var 1) .hole)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.var 10))))

/-- Law 2940, `X = (((Y*(Y*X))*Y)*Y)`, implies law 1223, `a = (a*(((a*a)*a)*a))`, in every finite magma. -/
theorem not_finSepM_2940_1223 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))] (.var 10) (.ap (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left .hole (.var 1)) (.var 1)), (.right (.var 1) (.right (.var 1) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.var 1) .hole) (.var 1)) (.var 1)), (.right (.var 1) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.var 10))))

/-- Law 2940, `X = (((Y*(Y*X))*Y)*Y)`, implies law 2238, `a = ((a*(a*(a*a)))*a)`, in every finite magma. -/
theorem not_finSepM_2940_2238 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))] (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.ap (.var 10) (.var 10)))) (.var 10)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left .hole (.var 1)) (.var 1)), (.right (.var 1) (.right (.var 1) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.var 1) .hole) (.var 1)) (.var 1)), (.right (.var 1) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.ap (.var 10) (.var 10)))) (.var 10)))

/-- Law 2940, `X = (((Y*(Y*X))*Y)*Y)`, implies law 2331, `a = ((b*(b*(a*b)))*b)`, in every finite magma. -/
theorem not_finSepM_2940_2331 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))] (.var 10) (.ap (.ap (.var 11) (.ap (.var 11) (.ap (.var 10) (.var 11)))) (.var 11)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left .hole (.var 1)) (.var 1)), (.right (.var 1) (.right (.var 1) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.var 1) .hole) (.var 1)) (.var 1)), (.right (.var 1) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.ap (.var 11) (.ap (.var 10) (.var 11)))) (.var 11)))

/-- Law 2940, `X = (((Y*(Y*X))*Y)*Y)`, implies law 707, `a = (b*(b*((a*b)*b)))`, in every finite magma. -/
theorem not_finSepM_2940_707 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))] (.var 10) (.ap (.var 11) (.ap (.var 11) (.ap (.ap (.var 10) (.var 11)) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left .hole (.var 1)) (.var 1)), (.right (.var 1) (.right (.var 1) .hole)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.var 1) .hole) (.var 1)) (.var 1)), (.right (.var 1) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.var 1) (.right (.var 1) .hole)) (.var 1)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.var 11) (.ap (.var 11) (.ap (.ap (.var 10) (.var 11)) (.var 11)))))

/-- Law 2947, `X = (((Y*(Y*Y))*X)*Y)`, implies law 1832, `a = ((a*(a*a))*(a*a))`, in every finite magma. -/
theorem not_finSepM_2947_1832 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1)))] (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.ap (.var 0) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.ap (.var 0) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.var 1) (.ap (.var 1) (.var 1))) .hole) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.ap (.var 1) (.ap (.var 1) (.var 1))) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.ap (.var 1) (.var 1))) .hole) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.ap (.var 0) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.var 10))))

/-- Law 2947, `X = (((Y*(Y*Y))*X)*Y)`, implies law 1932, `a = ((b*(b*b))*(a*b))`, in every finite magma. -/
theorem not_finSepM_2947_1932 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1)))] (.var 10) (.ap (.ap (.var 11) (.ap (.var 11) (.var 11))) (.ap (.var 10) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.ap (.var 0) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.ap (.var 0) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.var 0)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.var 1) (.ap (.var 1) (.var 1))) .hole) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.ap (.var 1) (.ap (.var 1) (.var 1))) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.var 1) (.ap (.var 1) (.var 1))) .hole) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 1))) (.ap (.var 0) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.ap (.var 11) (.var 11))) (.ap (.var 10) (.var 11))))

/-- Law 3143, `X = ((((Y*Y)*X)*Y)*Y)`, implies law 1629, `a = ((a*a)*((a*a)*a))`, in every finite magma. -/
theorem not_finSepM_3143_1629 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))] (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left .hole (.var 1)) (.var 1)), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.var 10))))

/-- Law 3143, `X = ((((Y*Y)*X)*Y)*Y)`, implies law 1722, `a = ((b*b)*((a*b)*b))`, in every finite magma. -/
theorem not_finSepM_3143_1722 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))] (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 10) (.var 11)) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left .hole (.var 1)) (.var 1)), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 10) (.var 11)) (.var 11))))

/-- Law 3143, `X = ((((Y*Y)*X)*Y)*Y)`, implies law 1832, `a = ((a*(a*a))*(a*a))`, in every finite magma. -/
theorem not_finSepM_3143_1832 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))] (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left .hole (.var 1)) (.var 1)), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.var 10)) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.var 10)))) (Derives.cong (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.var 10)) (.var 10)) (Derives.refl (.ap (.var 10) (.var 10)))) (Derives.refl (.ap (.var 10) (.var 10)))))

/-- Law 3143, `X = ((((Y*Y)*X)*Y)*Y)`, implies law 2644, `a = (((a*a)*(a*a))*a)`, in every finite magma. -/
theorem not_finSepM_3143_2644 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))] (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.var 10)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left .hole (.var 1)) (.var 1)), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.var 10)))

/-- Law 3143, `X = ((((Y*Y)*X)*Y)*Y)`, implies law 2737, `a = (((b*b)*(a*b))*b)`, in every finite magma. -/
theorem not_finSepM_3143_2737 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.var 11))) (.var 11)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.var 1)) (.ap (.ap (.var 0) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left .hole (.var 1)) (.var 1)), (.right (.ap (.var 1) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.left (.right (.ap (.var 1) (.var 1)) .hole) (.var 1)) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.ap (.var 0) (.var 1))) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.var 11))) (.var 11)))

/-- Law 3150, `X = ((((Y*Y)*Y)*X)*Y)`, implies law 2035, `a = (((a*a)*a)*(a*a))`, in every finite magma. -/
theorem not_finSepM_3150_2035 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1)))] (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 10) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.ap (.var 0) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.ap (.var 0) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 1)) .hole) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 1)) .hole) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.ap (.var 0) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 10) (.var 10))))

/-- Law 3150, `X = ((((Y*Y)*Y)*X)*Y)`, implies law 2135, `a = (((b*b)*b)*(a*b))`, in every finite magma. -/
theorem not_finSepM_3150_2135 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1)))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.ap (.var 10) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.ap (.var 0) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.ap (.var 0) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.var 0)) (.var 1)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 1)) .hole) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 1)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 1)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 1)) .hole) (.var 1)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 1)) (.ap (.var 0) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.ap (.var 10) (.var 11))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 1426, `a = ((a*a)*(a*(a*a)))`, in every finite magma. -/
theorem not_finSepM_3161_1426 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.var 10) (.var 10)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 10) (.var 10)) else if n = 2 then (.ap (.var 10) (.ap (.var 10) (.var 10))) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.ap (.var 10) (.var 10)))) (.var 10)) (.ap (.var 10) (.ap (.var 10) (.var 10))))) (Derives.cong (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else if n = 2 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.ap (.var 10) (.var 10)))) (.var 10)) (Derives.refl (.var 10))) (Derives.refl (.ap (.var 10) (.ap (.var 10) (.var 10))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 1429, `a = ((a*a)*(a*(b*b)))`, in every finite magma. -/
theorem not_finSepM_3161_1429 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.var 11) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.ap (.var 10) (.ap (.var 11) (.var 11))) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 10) (.ap (.var 11) (.var 11)))) (.var 10)) (.ap (.var 10) (.ap (.var 11) (.var 11))))) (Derives.cong (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 10) (.ap (.var 11) (.var 11)))) (.var 10)) (Derives.refl (.var 10))) (Derives.refl (.ap (.var 10) (.ap (.var 11) (.var 11))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 1488, `a = ((b*a)*(b*(a*a)))`, in every finite magma. -/
theorem not_finSepM_3161_1488 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 10) (.var 10)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 10) (.var 10)) else if n = 2 then (.ap (.var 11) (.ap (.var 10) (.var 10))) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.ap (.var 11) (.ap (.var 10) (.var 10)))) (.var 10)) (.ap (.var 11) (.ap (.var 10) (.var 10))))) (Derives.cong (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.var 10) else if n = 2 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.ap (.var 11) (.ap (.var 10) (.var 10)))) (.var 11)) (Derives.refl (.var 10))) (Derives.refl (.ap (.var 11) (.ap (.var 10) (.var 10))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 1492, `a = ((b*a)*(b*(b*b)))`, in every finite magma. -/
theorem not_finSepM_3161_1492 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 11) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.ap (.var 11) (.ap (.var 11) (.var 11))) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 11) (.ap (.var 11) (.var 11)))) (.var 10)) (.ap (.var 11) (.ap (.var 11) (.var 11))))) (Derives.cong (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.var 11) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 11) (.ap (.var 11) (.var 11)))) (.var 11)) (Derives.refl (.var 10))) (Derives.refl (.ap (.var 11) (.ap (.var 11) (.var 11))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 1496, `a = ((b*a)*(b*(c*c)))`, in every finite magma. -/
theorem not_finSepM_3161_1496 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 12) (.var 12)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 12) (.var 12)) else if n = 2 then (.ap (.var 11) (.ap (.var 12) (.var 12))) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.ap (.var 12) (.var 12)) (.ap (.var 12) (.var 12))) (.ap (.var 11) (.ap (.var 12) (.var 12)))) (.var 10)) (.ap (.var 11) (.ap (.var 12) (.var 12))))) (Derives.cong (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.var 12) else if n = 2 then (.ap (.var 12) (.var 12)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 12) (.var 12)) (.ap (.var 12) (.var 12))) (.ap (.var 11) (.ap (.var 12) (.var 12)))) (.var 11)) (Derives.refl (.var 10))) (Derives.refl (.ap (.var 11) (.ap (.var 12) (.var 12))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 1515, `a = ((b*b)*(a*(a*a)))`, in every finite magma. -/
theorem not_finSepM_3161_1515 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 10) (.var 10)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else if n = 2 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.ap (.var 10) (.var 10))))) (Derives.cong (Derives.cong ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.ap (.var 10) (.var 10)) else if n = 1 then (.var 11) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n)) : Derives LAWS (.ap (.var 10) (.var 10)) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 10) (.var 10))) (.ap (.var 11) (.var 11)))) (Derives.refl (.ap (.var 10) (.var 10)))) (Derives.refl (.ap (.var 10) (.ap (.var 10) (.var 10)))))) (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.ap (.var 11) (.var 11)) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 10) (.var 10))) (.ap (.var 11) (.var 11))) (.ap (.var 10) (.var 10))) (.ap (.var 11) (.var 11))) (Derives.refl (.ap (.var 10) (.ap (.var 10) (.var 10))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 1519, `a = ((b*b)*(a*(b*b)))`, in every finite magma. -/
theorem not_finSepM_3161_1519 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 11) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 10) (.ap (.var 11) (.var 11))))) (Derives.cong (Derives.cong ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.ap (.var 11) (.var 11)) else if n = 1 then (.var 11) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n)) : Derives LAWS (.ap (.var 11) (.var 11)) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 11) (.var 11))) (.ap (.var 11) (.var 11)))) (Derives.refl (.ap (.var 11) (.var 11)))) (Derives.refl (.ap (.var 10) (.ap (.var 11) (.var 11)))))) (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.ap (.var 11) (.var 11)) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 11) (.var 11))) (.ap (.var 11) (.var 11))) (.ap (.var 11) (.var 11))) (.ap (.var 11) (.var 11))) (Derives.refl (.ap (.var 10) (.ap (.var 11) (.var 11))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 1523, `a = ((b*b)*(a*(c*c)))`, in every finite magma. -/
theorem not_finSepM_3161_1523 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 10) (.ap (.var 12) (.var 12)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 12) else if n = 2 then (.ap (.var 12) (.var 12)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 12) (.var 12)) (.ap (.var 12) (.var 12))) (.ap (.var 10) (.ap (.var 12) (.var 12))))) (Derives.cong (Derives.cong ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.ap (.var 12) (.var 12)) else if n = 1 then (.var 11) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n)) : Derives LAWS (.ap (.var 12) (.var 12)) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 12) (.var 12))) (.ap (.var 11) (.var 11)))) (Derives.refl (.ap (.var 12) (.var 12)))) (Derives.refl (.ap (.var 10) (.ap (.var 12) (.var 12)))))) (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))) (by decide) (fun n => if n = 0 then (.ap (.var 11) (.var 11)) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.ap (.var 12) (.var 12)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 12) (.var 12))) (.ap (.var 11) (.var 11))) (.ap (.var 12) (.var 12))) (.ap (.var 11) (.var 11))) (Derives.refl (.ap (.var 10) (.ap (.var 12) (.var 12))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 2041, `a = (((a*a)*b)*(a*b))`, in every finite magma. -/
theorem not_finSepM_3161_2041 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.ap (.var 10) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.ap (.var 10) (.var 11))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 2135, `a = (((b*b)*b)*(a*b))`, in every finite magma. -/
theorem not_finSepM_3161_2135 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.ap (.var 10) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.ap (.var 10) (.var 11))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 2146, `a = (((b*b)*c)*(a*c))`, in every finite magma. -/
theorem not_finSepM_3161_2146 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.ap (.var 10) (.var 12))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 12) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.ap (.var 10) (.var 12))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 411, `a = (a*(a*(a*(a*a))))`, in every finite magma. -/
theorem not_finSepM_3161_411 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.var 10) (.ap (.var 10) (.ap (.var 10) (.ap (.var 10) (.var 10))))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 10) (.var 10)) else if n = 2 then (.ap (.var 10) (.ap (.var 10) (.var 10))) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.ap (.var 10) (.var 10)))) (.ap (.var 10) (.ap (.var 10) (.ap (.var 10) (.var 10)))))) (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else if n = 2 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.ap (.var 10) (.var 10)))) (.var 10)) (Derives.refl (.ap (.var 10) (.ap (.var 10) (.ap (.var 10) (.var 10)))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 414, `a = (a*(a*(a*(b*b))))`, in every finite magma. -/
theorem not_finSepM_3161_414 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.var 10) (.ap (.var 10) (.ap (.var 10) (.ap (.var 11) (.var 11))))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.ap (.var 10) (.ap (.var 11) (.var 11))) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 10) (.ap (.var 11) (.var 11)))) (.ap (.var 10) (.ap (.var 10) (.ap (.var 11) (.var 11)))))) (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 10) (.ap (.var 11) (.var 11)))) (.var 10)) (Derives.refl (.ap (.var 10) (.ap (.var 10) (.ap (.var 11) (.var 11)))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 473, `a = (b*(a*(b*(a*a))))`, in every finite magma. -/
theorem not_finSepM_3161_473 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.var 11) (.ap (.var 10) (.ap (.var 11) (.ap (.var 10) (.var 10))))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 10) (.var 10)) else if n = 2 then (.ap (.var 11) (.ap (.var 10) (.var 10))) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.ap (.var 11) (.ap (.var 10) (.var 10)))) (.ap (.var 10) (.ap (.var 11) (.ap (.var 10) (.var 10)))))) (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.var 10) else if n = 2 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))) (.ap (.var 11) (.ap (.var 10) (.var 10)))) (.var 11)) (Derives.refl (.ap (.var 10) (.ap (.var 11) (.ap (.var 10) (.var 10)))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 477, `a = (b*(a*(b*(b*b))))`, in every finite magma. -/
theorem not_finSepM_3161_477 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.var 11) (.ap (.var 10) (.ap (.var 11) (.ap (.var 11) (.var 11))))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.ap (.var 11) (.ap (.var 11) (.var 11))) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 11) (.ap (.var 11) (.var 11)))) (.ap (.var 10) (.ap (.var 11) (.ap (.var 11) (.var 11)))))) (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.var 11) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))) (.ap (.var 11) (.ap (.var 11) (.var 11)))) (.var 11)) (Derives.refl (.ap (.var 10) (.ap (.var 11) (.ap (.var 11) (.var 11)))))))

/-- Law 3161, `X = ((((Y*Y)*Z)*X)*Z)`, implies law 481, `a = (b*(a*(b*(c*c))))`, in every finite magma. -/
theorem not_finSepM_3161_481 : ¬ FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] (.var 10) (.ap (.var 11) (.ap (.var 10) (.ap (.var 11) (.ap (.var 12) (.var 12))))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))] ++ [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]
  refine rotation_criterion (E := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) (R := [((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)))), ((.var 0), (.ap (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 2)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left .hole (.var 2)), (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.left (.right (.ap (.ap (.var 1) (.var 1)) (.var 2)) .hole) (.var 2)), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 12) (.var 12)) else if n = 2 then (.ap (.var 11) (.ap (.var 12) (.var 12))) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 12) (.var 12)) (.ap (.var 12) (.var 12))) (.ap (.var 11) (.ap (.var 12) (.var 12)))) (.ap (.var 10) (.ap (.var 11) (.ap (.var 12) (.var 12)))))) (Derives.cong ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.var 12) else if n = 2 then (.ap (.var 12) (.var 12)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 12) (.var 12)) (.ap (.var 12) (.var 12))) (.ap (.var 11) (.ap (.var 12) (.var 12)))) (.var 11)) (Derives.refl (.ap (.var 10) (.ap (.var 11) (.ap (.var 12) (.var 12)))))))

/-- Law 477, `X = (Y*(X*(Y*(Y*Y))))`, implies law 1426, `a = ((a*a)*(a*(a*a)))`, in every finite magma. -/
theorem not_finSepM_477_1426 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))))] (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.var 10) (.var 10)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 1) (.var 1))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 1) (.var 1))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 1) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.var 10) (.var 10)))))

/-- Law 477, `X = (Y*(X*(Y*(Y*Y))))`, implies law 1492, `a = ((b*a)*(b*(b*b)))`, in every finite magma. -/
theorem not_finSepM_477_1492 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))))] (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 11) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 1) (.var 1))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 1) (.var 1))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 1) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 11) (.var 11)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 1488, `a = ((b*a)*(b*(a*a)))`, in every finite magma. -/
theorem not_finSepM_481_1488 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 10) (.var 10)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 10) (.var 10)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 1492, `a = ((b*a)*(b*(b*b)))`, in every finite magma. -/
theorem not_finSepM_481_1492 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 11) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 11) (.var 11)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 1496, `a = ((b*a)*(b*(c*c)))`, in every finite magma. -/
theorem not_finSepM_481_1496 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 12) (.var 12)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else if n = 2 then (.var 12) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.ap (.var 12) (.var 12)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 2035, `a = (((a*a)*a)*(a*a))`, in every finite magma. -/
theorem not_finSepM_481_2035 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 10) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.ap (.var 10) (.var 10)) (.var 10)) else if n = 2 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))))))) (Derives.cong (Derives.refl (.ap (.ap (.var 10) (.var 10)) (.var 10))) (Derives.cong (Derives.refl (.var 10)) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 10) (.var 10)) else if n = 2 then (.var 10) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))) (.var 10)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 2038, `a = (((a*a)*a)*(b*b))`, in every finite magma. -/
theorem not_finSepM_481_2038 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.var 11) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 10) (.var 10)) else if n = 2 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))))) (Derives.cong (Derives.refl (.ap (.ap (.var 10) (.var 10)) (.var 10))) (Derives.cong (Derives.refl (.ap (.var 10) (.var 10))) ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.ap (.var 10) (.var 10)) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.ap (.var 10) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))))))))) (Derives.cong (Derives.refl (.ap (.ap (.var 10) (.var 10)) (.var 10))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.ap (.var 11) (.var 11)) else if n = 1 then (.ap (.var 10) (.var 10)) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))))) (.ap (.var 11) (.var 11)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 2041, `a = (((a*a)*b)*(a*b))`, in every finite magma. -/
theorem not_finSepM_481_2041 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.ap (.var 10) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.ap (.var 10) (.var 10)) (.var 11)) else if n = 2 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.ap (.var 10) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))))))) (Derives.cong (Derives.refl (.ap (.ap (.var 10) (.var 10)) (.var 11))) (Derives.cong (Derives.refl (.var 10)) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.ap (.var 10) (.var 10)) else if n = 2 then (.var 10) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))) (.var 11)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 2124, `a = (((b*b)*a)*(a*a))`, in every finite magma. -/
theorem not_finSepM_481_2124 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 10) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.ap (.var 11) (.var 11)) (.var 10)) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))))))) (Derives.cong (Derives.refl (.ap (.ap (.var 11) (.var 11)) (.var 10))) (Derives.cong (Derives.refl (.var 10)) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.var 11) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))) (.var 10)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 2128, `a = (((b*b)*a)*(b*b))`, in every finite magma. -/
theorem not_finSepM_481_2128 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 11) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))))) (Derives.cong (Derives.refl (.ap (.ap (.var 11) (.var 11)) (.var 10))) (Derives.cong (Derives.refl (.ap (.var 11) (.var 11))) ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.ap (.var 11) (.var 11)) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.ap (.var 11) (.var 11)) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))))))))) (Derives.cong (Derives.refl (.ap (.ap (.var 11) (.var 11)) (.var 10))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.ap (.var 11) (.var 11)) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))))) (.ap (.var 11) (.var 11)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 2132, `a = (((b*b)*a)*(c*c))`, in every finite magma. -/
theorem not_finSepM_481_2132 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.var 12) (.var 12))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))))) (Derives.cong (Derives.refl (.ap (.ap (.var 11) (.var 11)) (.var 10))) (Derives.cong (Derives.refl (.ap (.var 11) (.var 11))) ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.ap (.var 11) (.var 11)) else if n = 1 then (.ap (.var 12) (.var 12)) else if n = 2 then (.var 12) else MagmaTerm.var n)) : Derives LAWS (.ap (.var 11) (.var 11)) (.ap (.ap (.var 12) (.var 12)) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 12) (.var 12)) (.ap (.var 12) (.var 12))))))))) (Derives.cong (Derives.refl (.ap (.ap (.var 11) (.var 11)) (.var 10))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.ap (.var 12) (.var 12)) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.ap (.var 12) (.var 12)) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 12) (.var 12)) (.ap (.ap (.var 11) (.var 11)) (.ap (.ap (.var 12) (.var 12)) (.ap (.var 12) (.var 12)))))) (.ap (.var 12) (.var 12)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 2135, `a = (((b*b)*b)*(a*b))`, in every finite magma. -/
theorem not_finSepM_481_2135 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.ap (.var 10) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.ap (.var 11) (.var 11)) (.var 11)) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.ap (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))))))) (Derives.cong (Derives.refl (.ap (.ap (.var 11) (.var 11)) (.var 11))) (Derives.cong (Derives.refl (.var 10)) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.var 11) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))) (.var 11)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 2146, `a = (((b*b)*c)*(a*c))`, in every finite magma. -/
theorem not_finSepM_481_2146 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.ap (.var 10) (.var 12))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.ap (.var 11) (.var 11)) (.var 12)) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.ap (.var 10) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11))))))) (Derives.cong (Derives.refl (.ap (.ap (.var 11) (.var 11)) (.var 12))) (Derives.cong (Derives.refl (.var 10)) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 12) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.var 11) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))) (.var 12)))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 3050, `a = ((((a*a)*a)*a)*a)`, in every finite magma. -/
theorem not_finSepM_481_3050 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.var 10)) (.var 10)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.ap (.var 10) (.var 10)) (.var 10)) else if n = 2 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.var 10)) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))))) (Derives.cong (Derives.refl (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.var 10))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 10) (.var 10)) else if n = 2 then (.var 10) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 10) (.var 10)) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))) (.var 10))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 3056, `a = ((((a*a)*b)*a)*b)`, in every finite magma. -/
theorem not_finSepM_481_3056 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.var 10)) (.var 11)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.ap (.var 10) (.var 10)) (.var 11)) else if n = 2 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.var 10)) (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))))) (Derives.cong (Derives.refl (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.var 10))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.ap (.var 10) (.var 10)) else if n = 2 then (.var 10) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 10) (.var 10)) (.var 11)) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))) (.var 11))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 3139, `a = ((((b*b)*a)*a)*a)`, in every finite magma. -/
theorem not_finSepM_481_3139 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.var 10)) (.var 10)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.ap (.var 11) (.var 11)) (.var 10)) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.var 10)) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))))) (Derives.cong (Derives.refl (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.var 10))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.var 11) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 11) (.var 11)) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))) (.var 10))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 3150, `a = ((((b*b)*b)*a)*b)`, in every finite magma. -/
theorem not_finSepM_481_3150 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.var 10)) (.var 11)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.ap (.var 11) (.var 11)) (.var 11)) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.var 10)) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))))) (Derives.cong (Derives.refl (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.var 10))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 11) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.var 11) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 11) (.var 11)) (.var 11)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))) (.var 11))))

/-- Law 481, `X = (Y*(X*(Y*(Z*Z))))`, implies law 3161, `a = ((((b*b)*c)*a)*c)`, in every finite magma. -/
theorem not_finSepM_481_3161 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] (.var 10) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.var 10)) (.var 12)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2)))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2))))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 2) (.var 2))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.ap (.var 2) (.var 2))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.ap (.var 11) (.var 11)) (.var 12)) else if n = 2 then (.ap (.var 11) (.var 11)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.var 10)) (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))))) (Derives.cong (Derives.refl (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.var 10))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.ap (.var 2) (.var 2)))))) (by decide) (fun n => if n = 0 then (.var 12) else if n = 1 then (.ap (.var 11) (.var 11)) else if n = 2 then (.var 11) else MagmaTerm.var n))) : Derives LAWS (.ap (.ap (.ap (.var 11) (.var 11)) (.var 12)) (.ap (.ap (.var 11) (.var 11)) (.ap (.var 11) (.var 11)))) (.var 12))))

/-- Law 504, `X = (Y*(Y*(X*(Y*Y))))`, implies law 1629, `a = ((a*a)*((a*a)*a))`, in every finite magma. -/
theorem not_finSepM_504_1629 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))] (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) .hole)), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact (Derives.trans ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.ap (.var 10) (.var 10)) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10))))))) (Derives.cong (Derives.refl (.ap (.var 10) (.var 10))) (Derives.cong (Derives.refl (.ap (.var 10) (.var 10))) ((Derives.symm (Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n))) : Derives LAWS (.ap (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))) (.var 10)))))

/-- Law 504, `X = (Y*(Y*(X*(Y*Y))))`, implies law 1832, `a = ((a*(a*a))*(a*a))`, in every finite magma. -/
theorem not_finSepM_504_1832 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))] (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) .hole)), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.var 10))) (.ap (.var 10) (.var 10))))

/-- Law 504, `X = (Y*(Y*(X*(Y*Y))))`, implies law 1925, `a = ((b*(b*a))*(b*b))`, in every finite magma. -/
theorem not_finSepM_504_1925 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))] (.var 10) (.ap (.ap (.var 11) (.ap (.var 11) (.var 10))) (.ap (.var 11) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) .hole)), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.ap (.var 11) (.var 10))) (.ap (.var 11) (.var 11))))

/-- Law 504, `X = (Y*(Y*(X*(Y*Y))))`, implies law 817, `a = (a*((a*a)*(a*a)))`, in every finite magma. -/
theorem not_finSepM_504_817 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))] (.var 10) (.ap (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) .hole)), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.var 10) (.var 10)))))

/-- Law 504, `X = (Y*(Y*(X*(Y*Y))))`, implies law 910, `a = (b*((b*a)*(b*b)))`, in every finite magma. -/
theorem not_finSepM_504_910 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))] (.var 10) (.ap (.var 11) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.var 11)))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1))))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1))))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) .hole)), (.left .hole (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1))))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.var 1) (.ap (.ap (.var 1) (.var 0)) (.ap (.var 1) (.var 1)))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.var 11) (.ap (.ap (.var 11) (.var 10)) (.ap (.var 11) (.var 11)))))

/-- Law 680, `X = (Y*(X*((Y*Y)*Y)))`, implies law 1629, `a = ((a*a)*((a*a)*a))`, in every finite magma. -/
theorem not_finSepM_680_1629 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1)))))] (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.var 10))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1)))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.ap (.var 1) (.var 1)) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1)))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.ap (.var 1) (.var 1)) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.ap (.var 1) (.var 1)) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.ap (.var 1) (.var 1)) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.ap (.var 1) (.var 1)) (.var 1)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.ap (.var 1) (.var 1)) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.var 10)) (.ap (.ap (.var 10) (.var 10)) (.var 10))))

/-- Law 680, `X = (Y*(X*((Y*Y)*Y)))`, implies law 1695, `a = ((b*a)*((b*b)*b))`, in every finite magma. -/
theorem not_finSepM_680_1695 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1)))))] (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1)))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.ap (.var 1) (.var 1)) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1)))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1))))), ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.ap (.var 1) (.var 1)) (.var 1)))), ((.var 0), (.ap (.var 1) (.ap (.var 0) (.ap (.ap (.var 1) (.var 1)) (.var 1)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left .hole (.ap (.ap (.var 1) (.var 1)) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left .hole (.ap (.ap (.var 1) (.var 1)) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.ap (.var 1) (.var 1)) (.var 1)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.var 0)) (.ap (.ap (.var 1) (.var 1)) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 11) (.var 10)) (.ap (.ap (.var 11) (.var 11)) (.var 11))))

/-- Law 707, `X = (Y*(Y*((X*Y)*Y)))`, implies law 2940, `a = (((b*(b*a))*b)*b)`, in every finite magma. -/
theorem not_finSepM_707_2940 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))))] (.var 10) (.ap (.ap (.ap (.var 11) (.ap (.var 11) (.var 10))) (.var 11)) (.var 11)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))))] ++ [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1))))), ((.var 0), (.ap (.var 1) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)))), ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 1) (.ap (.var 0) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.right (.var 1) (.left (.left .hole (.var 1)) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.right (.var 1) (.left (.left .hole (.var 1)) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) .hole)), (.left (.left .hole (.var 1)) (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) (.left .hole (.var 1)))), (.left .hole (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.right (.var 1) (.left (.left .hole (.var 1)) (.var 1)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.ap (.var 1) (.var 0))) (.var 1)) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.ap (.var 11) (.var 10))) (.var 11)) (.var 11)))

/-- Law 883, `X = (Y*((X*Y)*(Y*Y)))`, implies law 2101, `a = (((b*a)*b)*(b*b))`, in every finite magma. -/
theorem not_finSepM_883_2101 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1)))))] (.var 10) (.ap (.ap (.ap (.var 11) (.var 10)) (.var 11)) (.ap (.var 11) (.var 11))) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1)))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1)))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.left .hole (.var 1)) (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.left .hole (.var 1)) (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1)))), (.left .hole (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.left .hole (.var 1)) (.ap (.var 1) (.var 1)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.ap (.var 1) (.var 1))))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 11) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.ap (.var 11) (.var 10)) (.var 11)) (.ap (.var 11) (.var 11))))

/-- Law 883, `X = (Y*((X*Y)*(Y*Y)))`, implies law 2238, `a = ((a*(a*(a*a)))*a)`, in every finite magma. -/
theorem not_finSepM_883_2238 : ¬ FinSepM [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1)))))] (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.ap (.var 10) (.var 10)))) (.var 10)) := by
  let LAWS : List (MagmaTerm × MagmaTerm) := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1)))))] ++ [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1)))))]
  refine rotation_criterion (E := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1)))))]) (R := [((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1))))), ((.var 0), (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.ap (.var 1) (.var 1)))), ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))) (.var 1))), ((.var 0), (.ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.ap (.var 1) (.var 1)))))]) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, .hole, (.right (.var 1) (.left (.left .hole (.var 1)) (.ap (.var 1) (.var 1)))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) .hole), (.left (.left .hole (.var 1)) (.ap (.var 1) (.var 1))), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left .hole (.ap (.var 1) (.var 1)))), (.left .hole (.var 1)), by decide, by decide, by decide, by decide⟩
    · exact ⟨0, (.right (.var 1) (.left (.left .hole (.var 1)) (.ap (.var 1) (.var 1)))), .hole, by decide, by decide, by decide, by decide⟩
  · exact ((Derives.ax (r := ((.var 0), (.ap (.ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.var 1)))) (.var 1)))) (by decide) (fun n => if n = 0 then (.var 10) else if n = 1 then (.var 10) else MagmaTerm.var n)) : Derives LAWS (.var 10) (.ap (.ap (.var 10) (.ap (.var 10) (.ap (.var 10) (.var 10)))) (.var 10)))

end Mettapedia.UniversalAlgebra.FiniteSeparation.OneHoleLaws.RotationProofs
