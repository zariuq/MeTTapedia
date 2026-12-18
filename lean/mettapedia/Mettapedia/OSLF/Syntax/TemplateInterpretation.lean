module

public import Mettapedia.OSLF.Syntax.OpenAssignmentTransport
public import Mettapedia.OSLF.Syntax.DerivedSignatureExtensionality

/-!
# Images of binding templates

Expose each formal slot as a fresh contextual generator, interpret the
open expression, then put the slots back in their original positions.
Their declarations travel along the sort map. Different positions remain
distinct even if their declarations become equal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DerivedSigMor

open ContextualFamily (OpenAssignment signature)
open ContextualFamily.OpenAssignment (act actArgs)

variable {S T : Signature} {V W : Type} {d : V → MetaArity S} {e : W → MetaArity S}
  {M : List (MetaArity S)}

/-- Assign declared variables to the slots of a template. -/
structure Positions (d : V → MetaArity S) (M : List (MetaArity S)) where
  slot : V → Fin M.length
  valid : ∀ i, M.get (slot i) = d i

namespace Positions

variable (p : Positions d M)

/-- Reinstating a slot must transport its arguments and its result sort
together. -/
def call {b : MetaArity S} {Ξ : Ctx S} (j : Fin M.length) (h : M.get j = b)
    (xs : Args (withMetas S M) (b.1.map (fun x => ([],x))) Ξ) :
    Term (withMetas S M) Ξ b.2 :=
  .op (.inr (castMetaOp h (.mk j)))
    (castArgsArity (T := withMetas S M) (castMetaOp_arity j h).symm xs)

mutual
def abstractTerm : {Ξ : Ctx S} → {s : S.Srt} →
    Term (signature S d) Ξ s → Term (withMetas S M) Ξ s
  | _,_,.var i => .var i
  | _,_,.op (.inl op) xs => .op (.inl op) (abstractArgs xs)
  | _,_,.op (.inr (.mk i)) xs => call (p.slot i) (p.valid i) (abstractArgs xs)

def abstractArgs : {as : List (MetaArity S)} → {Ξ : Ctx S} →
    Args (signature S d) as Ξ → Args (withMetas S M) as Ξ
  | _,_,.nil => .nil
  | _,_,.cons x xs => .cons (abstractTerm x) (abstractArgs xs)
end

variable {Γ : Ctx S} (v : ContextualAssignment (signature S e) M Γ)

def values : OpenAssignment d e Γ :=
  fun i => castContextualMetaBody (V := signature S e) (p.valid i) (v (p.slot i))

private theorem call_eq {Ξ Δ : Ctx S} (ρ : Sub (signature S e) Γ Δ)
    (σ : Sub (signature S e) Ξ Δ) {b : MetaArity S} (j : Fin M.length) (h : M.get j = b)
    (xs : Args (withMetas S M) (b.1.map (fun x => ([],x))) Ξ) :
    ContextualAssignment.instantiate v ρ σ (relabel e (call j h xs)) =
      bind (ContextualAssignment.joinSub
        (argsToSub (ContextualAssignment.instantiateArgs v ρ σ (relabelArgs e xs))) ρ)
        (castContextualMetaBody (V := signature S e) h (v j)) := by
  subst b
  rfl

mutual
theorem read :
    ∀ {Ξ Δ : Ctx S} {s : S.Srt} (ρ : Sub (signature S e) Γ Δ)
      (σ : Sub (signature S e) Ξ Δ) (x : Term (signature S d) Ξ s),
      ContextualAssignment.instantiate v ρ σ (relabel e (p.abstractTerm x)) =
        act (p.values v) ρ σ x
  | _,_,_,_,_,.var _ => rfl
  | _,_,_,ρ,σ,.op (.inl op) xs =>
    congrArg (Term.op (S := signature S e) (.inl op)) (readArgs ρ σ xs)
  | _,_,_,ρ,σ,.op (.inr (.mk i)) xs => by
    refine (call_eq v ρ σ _ (p.valid i) (p.abstractArgs xs)).trans ?_
    rw [readArgs ρ σ xs]
    rfl

theorem readArgs :
    ∀ {Ξ Δ : Ctx S} {as : List (MetaArity S)} (ρ : Sub (signature S e) Γ Δ)
      (σ : Sub (signature S e) Ξ Δ) (xs : Args (signature S d) as Ξ),
      ContextualAssignment.instantiateArgs v ρ σ (relabelArgs e (p.abstractArgs xs)) =
        actArgs (p.values v) ρ σ xs
  | _,_,_,_,_,.nil => rfl
  | _,_,_,ρ,σ,.cons (bs := bs) x xs =>
    congrArg₂ Args.cons (read (ContextualAssignment.weakenSub (S := signature S e) bs ρ)
      (liftSub σ bs) x) (readArgs ρ σ xs)
end

def original (M : List (MetaArity S)) : Positions M.get M := ⟨id,fun _ => rfl⟩

mutual
theorem original_term :
    ∀ {Ξ : Ctx S} {s : S.Srt} (x : Term (signature S M.get) Ξ s),
      (original M).abstractTerm x = recover x
  | _,_,.var _ => rfl
  | _,_,.op (.inl op) xs => congrArg (Term.op (S := withMetas S M) (.inl op)) (original_args xs)
  | _,_,.op (.inr (.mk i)) xs =>
    congrArg (Term.op (S := withMetas S M) (.inr (.mk i))) (original_args xs)

theorem original_args :
    ∀ {Ξ : Ctx S} {as : List (MetaArity S)} (xs : Args (signature S M.get) as Ξ),
      (original M).abstractArgs xs = recoverArgs xs
  | _,_,.nil => rfl
  | _,_,.cons x xs => congrArg₂ Args.cons (original_term x) (original_args xs)
end

theorem read_probe {s : S.Srt} (t : Term (withMetas S M) [] s) :
    fill v (relabel e t) = act (d := M.get) v (fun _ i => .var i) emptySub (probe t) := by
  have eq := (original M).read v (fun _ i => .var i) emptySub (probe t)
  rw [original_term,recover_probe] at eq
  exact eq

theorem read_probeArgs {as : List (MetaArity S)} (ts : Args (withMetas S M) as []) :
    fillArgs v (relabelArgs e ts) =
      actArgs (d := M.get) v (fun _ i => .var i) emptySub (probeArgs ts) := by
  have eq := (original M).readArgs v (fun _ i => .var i) emptySub (probeArgs ts)
  rw [original_args,recover_probeArgs] at eq
  exact eq

end Positions

variable (F : DerivedSigMor S T)

/-- Transport the declaration of a slot, keeping its position. -/
def mapped (M : List (MetaArity S)) :
    Positions (F.mapDeclaration M.get) (mapArities F.sortMap M) where
  slot i := ⟨i.val,by simp [mapArities]⟩
  valid i := by simp [mapArities,mapArity,mapDeclaration,List.get_eq_getElem]

theorem mapped_slot {Γ : Ctx S} {Γ' : Ctx T} (μ : VarMap F.sortMap Γ Γ') :
    ∀ {N : List (MetaArity S)} (xs : Args (signature S d) N Γ) (i : Fin N.length),
      (F.mapped N).values (slots (F.mapArgs d μ xs)) i =
        F.mapOpen μ (d := N.get) (slots xs) i
  | [],.nil,i => Fin.elim0 i
  | _::_,.cons _ _,⟨0,_⟩ => rfl
  | _::_,.cons _ xs,⟨_+1,h⟩ => mapped_slot μ xs ⟨_,Nat.lt_of_succ_lt_succ h⟩

def mapTemplate {s : S.Srt} (t : Term (withMetas S M) [] s) :
    Term (withMetas T (mapArities F.sortMap M)) [] (F.sortMap s) :=
  (F.mapped M).abstractTerm (F.mapTerm M.get (mapVar F.sortMap) (probe t))

def mapTemplates {as : List (MetaArity S)} (ts : Args (withMetas S M) as []) :
    Args (withMetas T (mapArities F.sortMap M)) (mapArities F.sortMap as) [] :=
  (F.mapped M).abstractArgs (F.mapArgs M.get (mapVar F.sortMap) (probeArgs ts))

/-- The caller may use any ambient context and any declared family.
Occurrences of the same slot remain shared throughout the template. -/
theorem mapTerm_fill {Γ : Ctx S} {Γ' : Ctx T} (μ : VarMap F.sortMap Γ Γ')
    (xs : Args (signature S d) M Γ) {s : S.Srt} (t : Term (withMetas S M) [] s) :
    F.mapTerm d μ (fill (slots xs) (relabel d t)) =
      fill (slots (F.mapArgs d μ xs)) (relabel (F.mapDeclaration d) (F.mapTemplate t)) := by
  rw [Positions.read_probe]
  unfold mapTemplate fill
  rw [(F.mapped M).read (slots (F.mapArgs d μ xs)) (fun _ i => .var i) emptySub
    (F.mapTerm M.get (mapVar F.sortMap) (probe t)),funext (F.mapped_slot μ xs)]
  exact (F.act_mapTerm μ (d := M.get) (slots xs) (mapVar F.sortMap) μ
    (fun _ i => .var i) (fun _ i => .var i) emptySub emptySub
    (fun _ _ => rfl) (fun _ i => nomatch i) (probe t)).symm

theorem mapArgs_fillArgs {Γ : Ctx S} {Γ' : Ctx T} (μ : VarMap F.sortMap Γ Γ')
    (xs : Args (signature S d) M Γ) {as : List (MetaArity S)} (ts : Args (withMetas S M) as []) :
    F.mapArgs d μ (fillArgs (slots xs) (relabelArgs d ts)) =
      fillArgs (slots (F.mapArgs d μ xs)) (relabelArgs (F.mapDeclaration d) (F.mapTemplates ts)) := by
  rw [Positions.read_probeArgs]
  unfold mapTemplates fillArgs
  rw [(F.mapped M).readArgs (slots (F.mapArgs d μ xs)) (fun _ i => .var i) emptySub
    (F.mapArgs M.get (mapVar F.sortMap) (probeArgs ts)),funext (F.mapped_slot μ xs)]
  exact (F.actArgs_mapArgs μ (d := M.get) (slots xs) (mapVar F.sortMap) μ
    (fun _ i => .var i) (fun _ i => .var i) emptySub emptySub
    (fun _ _ => rfl) (fun _ i => nomatch i) (probeArgs ts)).symm

#print axioms mapTerm_fill
#print axioms mapArgs_fillArgs

end Mettapedia.OSLF.Binding.DerivedSigMor
