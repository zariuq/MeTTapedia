module

public import Mettapedia.OSLF.Syntax.DerivedSignatureComposition

/-!
# Recovering an interpretation from its action

A single application to the generic arguments determines each operation
template. This works even for a sort with no closed terms. Recovering a
template uses all the local parameters of every argument, in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DerivedSigMor

open ContextualFamily (signature OpenAssignment)
open ContextualFamily.OpenAssignment (act actArgs applySlots)

variable {S T : Signature} {V : Type} {d : V → MetaArity S}

/-- A tuple in declaration order. -/
def tuple {Γ : Ctx S} : {M : List (MetaArity S)} →
    ContextualAssignment S M Γ → Args S M Γ
  | [],_ => .nil
  | _::_,xs => .cons (xs ⟨0,Nat.succ_pos _⟩) (tuple fun i => xs i.succ)

theorem slots_tuple {Γ : Ctx S} : ∀ {M : List (MetaArity S)} (xs : ContextualAssignment S M Γ),
    slots (tuple xs) = xs
  | [],_ => funext fun i => Fin.elim0 i
  | _::_,xs => by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (slots_tuple (fun k => xs k.succ)) j

variable (F : DerivedSigMor S T)

/-- A signature interpretation preserves the parameter projections. -/
theorem map_prefix {Γ : Ctx S} {Γ' : Ctx T} (μ : VarMap F.sortMap Γ Γ') :
    ∀ bs : Ctx S,
    castArgsArity (T := signature T (F.mapDeclaration d)) (mapFlatArity F.sortMap bs)
      (F.mapArgs d (liftVarMap F.sortMap μ bs)
        (prefixArgs (T := signature S d) (Γ := Γ) bs)) =
      prefixArgs (T := signature T (F.mapDeclaration d)) (Γ := Γ') (bs.map F.sortMap)
  | [] => rfl
  | b::bs => by
    rw [prefixArgs,F.mapArgs_flat_cons]
    refine congrArg (Args.cons (S := signature T (F.mapDeclaration d)) (bs := [])
      (Γ := F.sortMap b :: bs.map F.sortMap ++ Γ') (.var .zero)) ?_
    have ih := congrArg (renameArgs (S := signature T (F.mapDeclaration d))
      (fun _ x => Var.succ (t := F.sortMap b) x)) (map_prefix μ bs)
    rw [F.mapArgs_rename]
    rw [renameArgs_castArgsArity,F.renameArgs_mapArgs] at ih
    exact ih

theorem map_generic {M : List (MetaArity S)} (i : Fin M.length) :
    F.mapOpen (mapVar F.sortMap) (d := M.get) (genericValues S M) i =
      Term.op (S := signature T (F.mapDeclaration M.get)) (.inr (.mk i))
        (prefixArgs (T := signature T (F.mapDeclaration M.get)) (Γ := [])
          ((M.get i).1.map F.sortMap)) := by
  simp only [mapOpen,genericValues,mapTerm]
  rw [map_prefix]

theorem positions_apply {U : Signature} {X Y Z : Type}
    {d : X → MetaArity U} {e : Y → MetaArity U} {c : Z → MetaArity U}
    {N : List (MetaArity U)} (p : Positions d N) (a : OpenAssignment e c [])
    (xs : ContextualAssignment (signature U e) N []) (i : X) :
    p.values (applySlots a (fun _ x => .var x) (emptySub (Δ := [])) xs) i =
      act a (ContextualAssignment.weakenSub (S := signature U c) (d i).1
        (fun _ x => Term.var (Γ := []) x))
        (liftSub (emptySub (U := signature U c) (Δ := [])) (d i).1)
        (p.values xs i) := by
  have align (b : MetaArity U) (same : N.get (p.slot i) = b) :
      castContextualMetaBody (V := signature U c) (Θ := []) same
        (applySlots a (fun _ x => .var x) (emptySub (Δ := [])) xs (p.slot i)) =
      act a (ContextualAssignment.weakenSub (S := signature U c) b.1
        (fun _ x => Term.var (Γ := []) x)) (liftSub (emptySub (U := signature U c) (Δ := [])) b.1)
        (castContextualMetaBody (V := signature U e) (Θ := []) same (xs (p.slot i))) := by
    subst b
    rfl
  exact align (d i) (p.valid i)

theorem act_generic {W : Type} {e : W → MetaArity T} {M : List (MetaArity S)}
    (a : OpenAssignment (F.mapDeclaration M.get) e []) :
    (F.mapped M).values (applySlots a (fun _ v => .var v) (emptySub (Δ := []))
      (slots (F.mapArgs M.get (mapVar F.sortMap) (tuple (genericValues S M))))) =
      a := by
  funext i
  let bs := (M.get i).1.map F.sortMap
  let target := signature T e
  let source := signature T (F.mapDeclaration M.get)
  let ρ := ContextualAssignment.weakenSub (S := target) bs
    (fun _ x => Term.var (Γ := []) x)
  let σ := liftSub (emptySub (U := target) (Δ := [])) bs
  let params := prefixArgs (T := source) (Γ := []) bs
  have axes : argsToSub (actArgs a ρ σ params) =
      fun _ i => Term.var (S := target) (injPrefix (S := target) (Γ := []) bs i) := by
    funext s j
    rw [OpenAssignment.arguments]
    unfold params
    rw [argsToSub_prefixArgs]
    exact (congrArg (σ s) ((injPrefix_signature (Γ := []) (U := T) (F.mapDeclaration M.get)
      bs j).trans (injPrefix_signature (Γ := []) (U := T) e bs j).symm)).trans
        (liftSub_injPrefix (emptySub (U := target) (Δ := [])) bs j)
  rw [positions_apply]
  rw [F.mapped_slot,slots_tuple,F.map_generic]
  change bind (ContextualAssignment.joinSub (argsToSub (actArgs a ρ σ params)) ρ) (a i) = a i
  rw [axes]
  exact (congrArg (fun env => bind env (a i))
    (joinSub_injPrefix_weakenVar (V := target) (Δ := []) bs fun _ i => i)).trans (bind_id _)

theorem mapped_values_injective {W : Type} {e : W → MetaArity T} {M : List (MetaArity S)}
    {Γ : Ctx T} :
    Function.Injective ((F.mapped M).values (e := e) (Γ := Γ)) := by
  intro xs ys same
  funext j
  let i : Fin M.length := ⟨j.val, by simpa [mapArities] using j.isLt⟩
  have hits : (F.mapped M).slot i = j := Fin.ext rfl
  rw [← hits]
  have atSlot := congrFun same i
  unfold Positions.values at atSlot
  have undo := congrArg (castContextualMetaBody (V := signature T e) (Θ := Γ)
    ((F.mapped M).valid i).symm) atSlot
  simpa only [castContextualMetaBody_symm] using undo

theorem generic_slots {M : List (MetaArity S)} :
    let N := mapArities F.sortMap M
    let a := (F.mapped M).values (genericValues T N)
    applySlots a (fun _ x => .var x) (emptySub (Δ := []))
      (slots (F.mapArgs M.get (mapVar F.sortMap) (tuple (genericValues S M)))) =
      genericValues T N := by
  intro N a
  exact F.mapped_values_injective (F.act_generic a)

def form {s : S.Srt} (op : S.Op s) :
    Term (signature S (S.arity op).get) [] s :=
  .op (.inl op) (tuple (genericValues S (S.arity op)))

/-- The operation template can be read back from its action, including
the order of the argument slots and of every binding dependency. -/
theorem recover_action {s : S.Srt} (op : S.Op s) :
    (F.mapped (S.arity op)).abstractTerm
      (F.mapTerm (S.arity op).get (mapVar F.sortMap) (form op)) = F.template op := by
  apply probe_injective
  let M := S.arity op
  let N := mapArities F.sortMap M
  unfold probe fill
  rw [(F.mapped M).read (genericValues T N) (fun _ i => .var i) emptySub
    (F.mapTerm M.get (mapVar F.sortMap) (form op))]
  simp only [form,mapTerm]
  rw [OpenAssignment.act_fill,F.generic_slots]
  rfl

theorem recover_arguments {M : List (MetaArity S)} {as : List (MetaArity T)}
    (args : Args (withMetas T (mapArities F.sortMap M)) as []) :
    (F.mapped M).abstractArgs (F.applyArgs M.get (mapVar F.sortMap)
      (tuple (genericValues S M)) args) = args := by
  apply probeArgs_injective
  let N := mapArities F.sortMap M
  unfold probeArgs fillArgs
  rw [(F.mapped M).readArgs (genericValues T N) (fun _ i => .var i) emptySub
    (F.applyArgs M.get (mapVar F.sortMap) (tuple (genericValues S M)) args)]
  unfold applyArgs
  rw [OpenAssignment.act_fillArgs,F.generic_slots]
  rfl

/-- Extensionality using actual terms of the source signature. -/
theorem ext_action {F G : DerivedSigMor S T} (sorts : F.sortMap = G.sortMap)
    (test : ∀ s (op : S.Op s),
      HEq (F.mapTerm (S.arity op).get (mapVar F.sortMap) (form op))
          (G.mapTerm (S.arity op).get (mapVar G.sortMap) (form op))) :
    F = G := by
  obtain ⟨f,x⟩ := F
  obtain ⟨g,y⟩ := G
  change f = g at sorts
  subst g
  have result : @x = @y := by
    funext s op
    let L : DerivedSigMor S T := ⟨f,x⟩
    let R : DerivedSigMor S T := ⟨f,y⟩
    exact (L.recover_action op).symm.trans ((congrArg (L.mapped (S.arity op)).abstractTerm
      (eq_of_heq (test s op))).trans (R.recover_action op))
  cases result
  rfl

#print axioms ext_action
#print axioms recover_arguments

end Mettapedia.OSLF.Binding.DerivedSigMor
