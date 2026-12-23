module

public import Lean4Lean.Theory.Typing.Rules

@[expose] public section

/-!
# Declaring a well-formed inductive block keeps the environment ordered

The type formers' and constructors' types are types, the recursors' types are types, and the
computation rules are well formed; so declaring a well-formed block keeps the environment
ordered, given that its η rules are well formed in the environment with its computation rules
(which `Theory/Typing/Eta.lean` proves).
-/

namespace Lean4Lean
open VExpr

namespace VInductDecl
variable {decl : VInductDecl} {env : VEnv}

end VInductDecl

namespace VEnv
open VInductDecl

/-- Declaring a well-formed block keeps the environment ordered, given that its η rules are well
formed once its type formers, constructors, recursors and computation rules are declared. -/
theorem addInduct_WF_of_etaRules {env env' : VEnv} {decl : VInductDecl} (henv : Ordered env)
    (hdecl : decl.WF env) (henv' : env.addInduct decl = some env')
    (heta : ∀ {envT envC envR : VEnv}, env.addConstList decl.typeConstants = some envT →
      envT.Ordered → envT.addConstList decl.ctorConstants = some envC → envC.Ordered →
      envC.addConstList decl.recConstants = some envR → envR.Ordered →
      (decl.iotaRules.foldl addDefEq envR).Ordered →
      ∀ df ∈ decl.etaRules, df.WF (decl.iotaRules.foldl addDefEq envR)) :
    Ordered env' := by
  unfold addInduct at henv'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at henv'
  obtain ⟨envT, hT, envC, hC, envR, hR, rfl⟩ := henv'
  -- the type formers
  have henvT : envT.Ordered := addConstList_ordered henv (fun c hc => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
    have htm : t ∈ decl.types := List.mem_of_mem_take ht
    obtain ⟨_, _, _, hk⟩ := hdecl.type htm
    rw [container_of_take ht] at hk
    obtain ⟨v, hty⟩ := hk
    exact ⟨v, hty.hasType.1⟩) hT
  -- the constructors
  have henvC : envC.Ordered := addConstList_ordered henvT (fun c hc => by
    obtain ⟨⟨d, ctor⟩, hm, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hdc, hlt⟩ := List.mem_filter.1 hm
    obtain ⟨-, -, -, hk⟩ := hdecl.ctor hT hdc
    have hcont : decl.containerOf d = none := by
      have hd : d < decl.ntypes := by
        simp only [ctors, List.mem_flatMap, List.mem_map] at hdc
        obtain ⟨⟨t, d'⟩, hm', c', _, he⟩ := hdc
        cases he; simpa [ntypes] using (List.mem_zipIdx hm').2.1
      have hlt' : d < decl.norig := by simpa using hlt
      unfold containerOf
      rw [List.getElem?_eq_getElem hd]
      have hd2 : d < decl.types.length := hd
      have hmem : decl.types[d] ∈ decl.types.take decl.norig := by
        have hlt2 : d < (decl.types.take decl.norig).length := by simp [List.length_take]; omega
        have := List.getElem_mem hlt2
        rwa [List.getElem_take] at this
      exact container_of_take hmem
    dsimp only at hk
    rw [hcont] at hk
    exact hk.2) hC
  -- the recursors
  have henvR : envR.Ordered := addConstList_ordered henvC (fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have hd' : d < decl.types.length := by simpa [ntypes] using List.mem_range.1 hd
    exact recType_isType hT henvT hC henvC hdecl (List.getElem?_eq_getElem hd')) hR
  -- the computation rules, then the η rules
  have henvI : (decl.iotaRules.foldl addDefEq envR).Ordered :=
    foldl_addDefEq_ordered henvR (fun df hdf => by
      obtain ⟨m, hm, rfl⟩ := List.mem_mapIdx.1 hdf
      exact iotaRule_WF hT henvT hC henvC hR henvR hdecl (List.getElem?_eq_getElem hm))
  rw [List.foldl_append]
  exact foldl_addDefEq_ordered henvI (heta hT henvT hC henvC hR henvR henvI)

end VEnv
end Lean4Lean
