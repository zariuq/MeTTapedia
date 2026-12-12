module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportedNames

/-! # Renumbering activations preserves typed part reads and path copies
The changed head has the same binding signature, even when it is itself
an applied unknown. No subtree is substituted for a head. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedEncoding (Scope argumentsAt assembleArguments)
open ScopedAddress (At read put setArg)
open PartTransfer (atAs? locate)
open Activation (decl key)
variable {S : Signature} {L C : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
local notation "D" => decl locals captures
local notation "E" => Ext S (decl locals captures)

private structure HeadImage (S : Signature) (s : S.Srt) (ar : List (MetaArity S)) where
  head : S.Op s
  shape : S.arity head = ar

private def HeadImage.node {ar : List (MetaArity S)} {s : S.Srt} {Γ : Ctx S}
    (h : HeadImage S s ar) (xs : Args S ar Γ) : Term S Γ s := .op h.head (h.shape.symm ▸ xs)

private def image (π : Equiv.Perm Nat) {s : S.Srt} (h : (E).Op s) : HeadImage E s ((E).arity h) :=
  match h with
  | .inl base => ⟨.inl base,rfl⟩
  | .inr (.mk (.inl ⟨n,k⟩)) => ⟨.inr (.mk (key (π n) k)),rfl⟩
  | .inr (.mk (.inr c)) => ⟨Sum.inr (Operator.mk (declaration:=D) (Sum.inr c)),rfl⟩

private theorem node_action (π : Equiv.Perm Nat) {Γ : Ctx S} {s : S.Srt} (o : (E).Op s) (xs : Args E ((E).arity o) Γ) :
    instantiate (action π) (.op o xs) = (image π o).node (instantiateArgs (action π) xs) := by
  cases o with
  | inl o => rfl
  | inr op =>
    cases op with
    | mk x =>
      cases x with
      | inl n =>
        obtain ⟨n,k⟩ := n
        change Term.op (S:=E) (.inr (.mk (key (π n) k))) (bindArgs _ (selfArgs _)) = .op _ _
        exact congrArg _ (bindArgs_selfArgs _ _)
      | inr c =>
        change Term.op (S:=E) (.inr (.mk (.inr c))) (bindArgs _ (selfArgs _)) = .op _ _
        exact congrArg _ (bindArgs_selfArgs _ _)

private theorem child_action (π : Equiv.Perm Nat) {ar : List (MetaArity S)} {Γ : Ctx S}
    (xs : Args E ar Γ) (i : Fin ar.length) :
    argumentsAt (instantiateArgs (action π) xs) i = instantiate (action π) (argumentsAt xs i) := by
  induction ar with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    cases xs using @Args.casesOn E with | cons v vs => exact Fin.cases rfl (fun j => ih vs j) i

private theorem set_action (π : Equiv.Perm Nat) {ar : List (MetaArity S)} {Γ : Ctx S}
    (xs : Args E ar Γ) (i : Fin ar.length) (v : Term E ((ar.get i).1 ++ Γ) (ar.get i).2) :
    instantiateArgs (action π) (setArg xs i v) = setArg (instantiateArgs (action π) xs) i (instantiate (action π) v) := by
  have inj : Function.Injective (@argumentsAt E ar Γ) := by
    intro x y heq
    simpa only [ScopedEncoding.assemble_argumentsAt] using congrArg (assembleArguments (S:=E) Γ ar) heq
  apply inj
  funext j
  rw [child_action π,ScopedAddress.get_set,ScopedAddress.get_set]
  by_cases eq : j=i
  · subst j; simp
  · simp [Function.update_of_ne eq,child_action]

private theorem read_node [DecidableEq S.Srt] {ar : List (MetaArity S)} {s : S.Srt} {Γ : Ctx S}
    (o : HeadImage S s ar) (xs : Args S ar Γ) (i : Fin ar.length) (p : Path) (h : Scope S) :
    read (o.node xs) (i.val::p) h = read (argumentsAt xs i) p h := by
  obtain ⟨o,rfl⟩ := o
  exact ScopedAddress.read_child ..

private theorem put_node [DecidableEq S.Srt] {ar : List (MetaArity S)} {s : S.Srt} {Γ : Ctx S}
    (o : HeadImage S s ar) (xs : Args S ar Γ) (i : Fin ar.length) (p : Path) (h : Scope S) (v : At h) :
    put (o.node xs) (i.val::p) h v = (put (argumentsAt xs i) p h v).map (fun t => o.node (setArg xs i t)) := by
  obtain ⟨o,rfl⟩ := o
  exact ScopedAddress.put_child ..

private theorem outside_node [DecidableEq S.Srt] {ar : List (MetaArity S)} {s : S.Srt} {Γ : Ctx S}
    (o : HeadImage S s ar) (xs : Args S ar Γ) {i : Nat} (p : Path) (h : Scope S) (no : ¬ i<ar.length) :
    atAs? (o.node xs) (i::p) h = none := by
  obtain ⟨o,rfl⟩ := o
  exact ScopedAddress.outside _ _ p h no

variable [DecidableEq S.Srt]
local instance addressSortEq : DecidableEq (Ext S (decl locals captures)).Srt := inferInstanceAs (DecidableEq S.Srt)

theorem read_action (π : Equiv.Perm Nat) {Γ : Ctx S} {s : S.Srt} (t : Term E Γ s) (p : Path) (h : Scope E) :
    read (instantiate (action π) t) p h = (read t p h).map (instantiate (action π)) := by
  induction p generalizing Γ s with
  | nil =>
    by_cases same : (Γ,s)=h
    · subst h; simp [ScopedAddress.read,atAs?,locate]
    · simp [ScopedAddress.read,atAs?,locate,same]
  | cons i p ih =>
    cases t using @Term.casesOn E with
    | var x => rfl
    | op o xs =>
      rw [node_action]
      by_cases good : i < ((E).arity o).length
      · rw [read_node _ _ ⟨i,good⟩,ScopedAddress.read_child o xs ⟨i,good⟩,child_action π xs ⟨i,good⟩,ih]
      · simp [ScopedAddress.read,outside_node _ _ p h good,ScopedAddress.outside o xs p h good]

theorem put_action (π : Equiv.Perm Nat) {Γ : Ctx S} {s : S.Srt} (t : Term E Γ s) (p : Path) (h : Scope E) (v : At h) :
    put (instantiate (action π) t) p h (instantiate (action π) v) = (put t p h v).map (instantiate (action π)) := by
  induction p generalizing Γ s with
  | nil =>
    by_cases same : (Γ,s)=h
    · subst h; simp [put,atAs?,locate]; rfl
    · simp [put,atAs?,locate,same]
  | cons i p ih =>
    cases t using @Term.casesOn E with
    | var x => rfl
    | op o xs =>
      rw [node_action]
      by_cases good : i < ((E).arity o).length
      · rw [put_node _ _ ⟨i,good⟩,ScopedAddress.put_child o xs ⟨i,good⟩,child_action π xs ⟨i,good⟩,ih]
        cases sub : put (argumentsAt xs ⟨i,good⟩) p h v with
        | none => rfl
        | some w =>
          simp only [Option.map_some,node_action π,set_action π]
      · simp [put,outside_node _ _ p h good,ScopedAddress.outside o xs p h good]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
