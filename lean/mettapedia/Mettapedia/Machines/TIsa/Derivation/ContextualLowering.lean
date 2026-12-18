module

public import Mettapedia.Machines.TIsa.Derivation.ContextualSemantics
public import Mettapedia.OSLF.Syntax.ContextualRigidTerms
public import Mettapedia.OSLF.Syntax.ContextualFamilySupport
public import Mettapedia.OSLF.Syntax.ContextualFamilyObservations
public import Mettapedia.OSLF.Syntax.BindingSignatureABTSubstitution
public import Mettapedia.OSLF.Syntax.BindingSignatureABTReadback
public import Mettapedia.OSLF.Syntax.BindingRenamingInverse
public import Mettapedia.GSLT.LanguageDef.SignatureIndexedABTHeadMap

/-!
# Terms at declaration frames as contextual patterns over binding trees

At declaration frames a term is an observation: a context, a sort, and an intrinsically scoped term
whose operators are those of the signature and the frame's metavariables, each applied to as many
arguments as it has parameters. The derived machine reads binding trees, whose heads are data and
whose variables are de Bruijn indices. This module relates the two.

* **Raw heads** (`RawHead`): an operator with its result sort, or the context and sort of an
  observation. A term of the signature lowers to a tree whose heads are its operators
  (`lowerTerm`); a ground observation (`Ground`, a term without metavariables at a context and a
  sort) lowers to the closed tree whose root carries its context and sort and binds the context
  (`lowerGround`). Lowering is injective (`lowerGround_injective`), so the context and the sort are
  observed by the machine as they are by observation equality.
* **Patterns** (`lowerPat`, `lowerObs`): an operator lowers to a node, a variable to its index, and
  a metavariable applied to variables to an occurrence carrying its name, its number of parameters
  and the indices of those variables (`varSpine`, `spineIndices`). A metavariable applied to a term
  that is not a variable has no lowering. `translateTerm` is the term of the checked fragment of
  `ContextualSemantics`: the lowering when it passes the input check, the failed term otherwise.
  The names of a lowered pattern are the term's metavariables (`lowerObs_vars`).
* **Ground instantiation** (`ginst`): a partial assignment of ground bodies instantiates a term to a
  term of the signature when it assigns every metavariable the term uses. Any assignment patched by
  those bodies instantiates the term to the included ground term (`ginst_patch`).
* **Lowering commutes with ground instantiation** (`lowerPat_inst`, `lowerObs_inst`): the pattern of
  a term, instantiated by the trees of ground bodies, is the tree of the ground instance. Instances
  of lowered patterns stay in scope (`lowerPat_inst_scoped`).
* **Readback from the machine** (`readback`, `lowerObs_readback`): a substitution of trees solving
  the pattern of a checked term against the tree of a ground term reads back as ground bodies, found
  by strengthening the matched subterm along the distinct variables each metavariable is applied to
  (`strengthen_isSome`: strengthening succeeds exactly where the inverse renaming of trees stays in
  scope).
* **Readback from declaration frames** (`readback_intrinsic`): an assignment, into any frame, solving
  a pattern against a ground term assigns each of its metavariables a term without metavariables
  (`strip`).
* **Uniqueness** (`instantiate_unique`, `unique_obs`): two assignments instantiating a checked term
  to one result agree on its metavariables, since a metavariable applied to distinct variables is a
  renaming with a partial inverse.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.ContextualLowering

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources (Subst)
open Derivation.ContextualSemantics (Fragment Closed)

variable {S : Signature}

/-! ## Raw heads and ground observations -/

/-- **The heads of the machine's trees**: an operator with its result sort, or the context and sort of
an observation. -/
abbrev RawHead (S : Signature) := CommonABT.Head S ⊕ (Ctx S × S.Srt)

/-- The machine's trees. -/
abbrev Raw (S : Signature) := SignatureIndexedABT.Term (RawHead S)

/-- A term of the signature as a tree: its operators as heads, its variables as indices. -/
def lowerTerm {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : Raw S :=
  SignatureIndexedABT.mapHeads Sum.inl (CommonABT.lower t)

theorem lowerTerm_scoped {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    SignatureIndexedABT.Term.supportedAt Γ.length (lowerTerm t) = true := by
  rw [lowerTerm, SignatureIndexedABT.mapHeads_scope]
  exact CommonABT.lower_scoped t

theorem lowerTerm_injective {Γ : Ctx S} {s : S.Srt} :
    Function.Injective (lowerTerm (S := S) (Γ := Γ) (s := s)) := fun a b same =>
  CommonABT.lower_injective a b (SignatureIndexedABT.mapHeads_injective Sum.inl Sum.inl_injective _ _ same)

@[simp] theorem lowerTerm_var {Γ : Ctx S} {s : S.Srt} (x : Var Γ s) :
    lowerTerm (Term.var x) = .idx (CommonABT.index x) := rfl

/-- The arguments of an operator as the fields of its node. -/
def lowerFields {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args S as Γ) :
    SignatureIndexedABT.Fields (RawHead S) :=
  SignatureIndexedABT.mapFieldHeads Sum.inl (CommonABT.lowerArgs args)

theorem lowerTerm_op {Γ : Ctx S} {s : S.Srt} (o : S.Op s) (args : Args S (S.arity o) Γ) :
    lowerTerm (Term.op o args) = .node (.inl ⟨s, o⟩) (lowerFields args) := rfl

theorem lowerFields_cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    (head : Term S (bs ++ Γ) s) (tail : Args S as Γ) :
    lowerFields (Args.cons head tail) = .cons bs.length (lowerTerm head) (lowerFields tail) := rfl

/-- **A ground observation**: a term of the signature, without metavariables, at a context and a
sort. -/
abbrev Ground (S : Signature) := (Γ : Ctx S) × (s : S.Srt) × Term S Γ s

/-- The tree of a ground observation: its context and sort at the root, which binds the context. -/
def groundTree (v : Ground S) : Raw S :=
  .node (.inr (v.1, v.2.1)) (.cons v.1.length (lowerTerm v.2.2) .nil)

theorem groundTree_closed (v : Ground S) : SignatureIndexedABT.Term.supportedAt 0 (groundTree v) = true := by
  simp [groundTree, SignatureIndexedABT.Term.supportedAt, SignatureIndexedABT.Term.Fields.supportedAt,
    lowerTerm_scoped]

/-- **A ground observation as a value of the derived machine**: a closed tree. -/
def lowerGround (v : Ground S) : Closed (RawHead S) := ⟨groundTree v, groundTree_closed v⟩

theorem groundTree_injective : Function.Injective (groundTree (S := S)) := by
  rintro ⟨Γ, s, t⟩ ⟨Γ', s', t'⟩ same
  obtain ⟨heads, fields⟩ := SignatureIndexedABT.Term.node.inj same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heads)
  obtain ⟨_, terms, _⟩ := SignatureIndexedABT.Fields.cons.inj fields
  have equal : t = t' := lowerTerm_injective terms
  subst equal
  rfl

/-- **Lowering observes the context, the sort and the term.** -/
theorem lowerGround_injective : Function.Injective (lowerGround (S := S)) := fun _ _ same =>
  groundTree_injective (congrArg Subtype.val same)

/-! ## Contextual patterns -/

variable {Name : Type} {arity : Name → MetaArity S}

/-- A renaming of `p :: ps`: `x` for the first parameter, `ρ` for the others. -/
def consRen {Γ ps : Ctx S} {p : S.Srt} (x : Var Γ p) (ρ : Ren S ps Γ) : Ren S (p :: ps) Γ
  | _, .zero => x
  | _, .succ j => ρ _ j

/-- **The variables a metavariable occurrence is applied to**, when each argument is a variable. -/
def varSpine : {ps Γ : Ctx S} → Args (signature S arity) (ps.map fun s => ([], s)) Γ → Option (Ren S ps Γ)
  | [], _, .nil => some fun _ j => nomatch j
  | _ :: _, _, .cons (.var x) tail => (varSpine tail).map (consRen x)
  | _ :: _, _, .cons (.op _ _) _ => none

/-- The indices of a renaming's images, in the order of its parameters. -/
def spineIndices : {ps Γ : Ctx S} → Ren S ps Γ → List ℕ
  | [], _, _ => []
  | p :: _, _, ρ => CommonABT.index (ρ p .zero) :: spineIndices (fun s j => ρ s (.succ j))

mutual
/-- **A term at a declaration frame as a tree pattern.** An operator is a node with its sort, a
variable its index, a metavariable applied to variables an occurrence. -/
def lowerPat : {Γ : Ctx S} → {s : S.Srt} → Term (signature S arity) Γ s →
    Option (TreePat (RawHead S) (Occurrence (RawHead S) Name))
  | _, _, .var x => some (.idx (CommonABT.index (S := S) x))
  | _, s, .op (.inl o) args => (lowerPatArgs args).map (.node (.inl ⟨s, o⟩))
  | _, _, .op (.inr (.mk n)) args =>
      (varSpine (ps := (arity n).1) args).map fun ρ =>
        .mvar ⟨n, (arity n).1.length, (spineIndices ρ).map .idx⟩

def lowerPatArgs : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args (signature S arity) as Γ →
    Option (TreePatFields (RawHead S) (Occurrence (RawHead S) Name))
  | _, _, .nil => some .nil
  | _, _, .cons (bs := bs) head tail =>
      match lowerPat head, lowerPatArgs tail with
      | some p, some rest => some (.cons bs.length p rest)
      | _, _ => none
end

/-- **An observation as a contextual pattern**: its context and sort at the root, which binds the
context. -/
def lowerObs (t : Observation S arity) : Option (Pattern (RawHead S) Name) :=
  (lowerPat t.2.2).map fun tree => ⟨0, .node (.inr (t.1, t.2.1)) (.cons t.1.length tree .nil)⟩

theorem filter_all {α : Type} (q : α → Bool) : ∀ o : Option α, (o.filter q).all q = true
  | none => rfl
  | some a => by
      cases checked : q a
      · simp [Option.filter, checked]
      · simp [Option.filter, checked]

section Checked

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name]

/-- **An observation as a term of the checked fragment**: its pattern when it passes the input check,
the failed term otherwise. -/
def translateTerm (t : Observation S arity) : Fragment (RawHead S) Name :=
  ⟨(lowerObs t).filter Pattern.inputCheck, filter_all _ _⟩

theorem translateTerm_val {t : Observation S arity} {p : Pattern (RawHead S) Name}
    (lowered : lowerObs t = some p) (checked : p.inputCheck = true) : (translateTerm t).val = some p := by
  simp [translateTerm, lowered, Option.filter, checked]

end Checked

/-! ## Ground instantiation -/

/-- A partial assignment of ground bodies to the metavariables of a frame. -/
abbrev GroundAssignment (arity : Name → MetaArity S) := (n : Name) → Option (Term S (arity n).1 (arity n).2)

mutual
/-- **Ground instantiation**: a term of the signature, when every metavariable the term uses has a
ground body. -/
def ginst (g : GroundAssignment arity) : {Γ : Ctx S} → {s : S.Srt} → Term (signature S arity) Γ s →
    Option (Term S Γ s)
  | _, _, .var x => some (.var x)
  | _, _, .op (.inl o) args => (ginstArgs g args).map (.op o)
  | _, _, .op (.inr (.mk n)) args =>
      match g n, ginstArgs g args with
      | some body, some values => some (bind (argsToSub values) body)
      | _, _ => none

def ginstArgs (g : GroundAssignment arity) : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args (signature S arity) as Γ → Option (Args S as Γ)
  | _, _, .nil => some .nil
  | _, _, .cons head tail =>
      match ginst g head, ginstArgs g tail with
      | some h, some t => some (.cons h t)
      | _, _ => none
end

/-- An assignment whose image at each name with a ground body is that body. -/
def patch {W : Type} {target : W → MetaArity S} (h : Assignment arity target) (g : GroundAssignment arity) :
    Assignment arity target := fun n =>
  match g n with
  | some b => Rigid.includeTerm target b
  | none => h n

theorem argsToSub_includeArgs {W : Type} (target : W → MetaArity S) :
    ∀ (ps : Ctx S) {Γ : Ctx S} (values : Args S (ps.map fun s => ([], s)) Γ) (s : S.Srt) (j : Var ps s),
      argsToSub (Rigid.includeArgs target values) s j = Rigid.includeTerm target (argsToSub values s j)
  | [], _, _, _, j => nomatch j
  | _ :: _, _, .cons _ _, _, .zero => rfl
  | _ :: rest, _, .cons _ tail, s, .succ j => argsToSub_includeArgs target rest tail s j

mutual
/-- **A patched assignment instantiates a term to its ground instance.** -/
theorem ginst_patch {W : Type} {target : W → MetaArity S} (h : Assignment arity target)
    (g : GroundAssignment arity) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S arity) Γ s) (v : Term S Γ s), ginst g t = some v →
      instantiate (patch h g) t = Rigid.includeTerm target v
  | _, _, .var x, v, found => by
      simp only [ginst, Option.some.injEq] at found
      subst found
      rfl
  | _, _, .op (.inl o) args, v, found => by
      simp only [ginst] at found
      obtain ⟨values, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      simp only [instantiate, Rigid.includeTerm, ginstArgs_patch h g args values inner]
  | _, _, .op (.inr (.mk n)) args, v, found => by
      simp only [ginst] at found
      cases gn : g n with
      | none => simp [gn] at found
      | some body =>
          cases ga : ginstArgs g args with
          | none => simp [gn, ga] at found
          | some values =>
              simp only [gn, ga, Option.some.injEq] at found
              subst found
              simp only [instantiate, ginstArgs_patch h g args values ga, patch, gn, Rigid.include_bind]
              congr 1
              funext s j
              exact argsToSub_includeArgs target (arity n).1 values s j

theorem ginstArgs_patch {W : Type} {target : W → MetaArity S} (h : Assignment arity target)
    (g : GroundAssignment arity) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S arity) as Γ) (values : Args S as Γ),
      ginstArgs g args = some values → instantiateArgs (patch h g) args = Rigid.includeArgs target values
  | _, _, .nil, values, found => by
      simp only [ginstArgs, Option.some.injEq] at found
      subst found
      rfl
  | _, _, .cons head tail, values, found => by
      simp only [ginstArgs] at found
      cases gh : ginst g head with
      | none => simp [gh] at found
      | some h' =>
          cases gt : ginstArgs g tail with
          | none => simp [gh, gt] at found
          | some t' =>
              simp only [gh, gt, Option.some.injEq] at found
              subst found
              simp only [instantiateArgs, Rigid.includeArgs, ginst_patch h g head h' gh,
                ginstArgs_patch h g tail t' gt]
end


/-! ## Variable spines -/

/-- The variables of a renaming as arguments. -/
def varArgs : {ps Γ : Ctx S} → Ren S ps Γ → Args S (ps.map fun s => ([], s)) Γ
  | [], _, _ => .nil
  | p :: _, _, ρ => .cons (.var (ρ p .zero)) (varArgs fun s j => ρ s (.succ j))

theorem argsToSub_varArgs : ∀ {ps Γ : Ctx S} (ρ : Ren S ps Γ) (s : S.Srt) (j : Var ps s),
    argsToSub (varArgs ρ) s j = .var (ρ s j)
  | [], _, _, _, j => nomatch j
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, _, ρ, s, .succ j => argsToSub_varArgs (fun s j => ρ s (.succ j)) s j

theorem bind_varArgs {ps Γ : Ctx S} (ρ : Ren S ps Γ) {s : S.Srt} (b : Term S ps s) :
    bind (argsToSub (varArgs ρ)) b = rename ρ b := by
  have same : argsToSub (varArgs ρ) = fun r y => Term.var (ρ r y) := by
    funext r y
    exact argsToSub_varArgs ρ r y
  rw [same]
  exact bind_var_eq_rename ρ b

theorem varSpine_argsToSub : ∀ {ps Γ : Ctx S} (args : Args (signature S arity) (ps.map fun s => ([], s)) Γ)
    (ρ : Ren S ps Γ), varSpine args = some ρ → ∀ (s : S.Srt) (j : Var ps s), argsToSub args s j = .var (ρ s j)
  | [], _, .nil, _, _, _, j => nomatch j
  | _ :: _, _, .cons (.var x) tail, ρ, spine, s, j => by
      simp only [varSpine] at spine
      obtain ⟨ρ', inner, rfl⟩ := Option.map_eq_some_iff.mp spine
      cases j with
      | zero => rfl
      | succ j => exact varSpine_argsToSub tail ρ' inner s j
  | _ :: _, _, .cons (.op _ _) _, _, spine, _, _ => by simp [varSpine] at spine

theorem varSpine_support : ∀ {ps Γ : Ctx S} (args : Args (signature S arity) (ps.map fun s => ([], s)) Γ)
    (ρ : Ren S ps Γ), varSpine args = some ρ → supportArgs args = []
  | [], _, .nil, _, _ => rfl
  | _ :: _, _, .cons (.var _) tail, _, spine => by
      simp only [varSpine] at spine
      obtain ⟨ρ', inner, rfl⟩ := Option.map_eq_some_iff.mp spine
      simp only [supportArgs, support, varSpine_support tail ρ' inner, List.append_nil]
  | _ :: _, _, .cons (.op _ _) _, _, spine => by simp [varSpine] at spine

theorem ginstArgs_varSpine (g : GroundAssignment arity) :
    ∀ {ps Γ : Ctx S} (args : Args (signature S arity) (ps.map fun s => ([], s)) Γ) (ρ : Ren S ps Γ),
      varSpine args = some ρ → ginstArgs g args = some (varArgs ρ)
  | [], _, .nil, _, _ => rfl
  | _ :: _, _, .cons (.var x) tail, _, spine => by
      simp only [varSpine] at spine
      obtain ⟨ρ', inner, rfl⟩ := Option.map_eq_some_iff.mp spine
      simp only [ginstArgs, ginst, ginstArgs_varSpine g tail ρ' inner]
      rfl
  | _ :: _, _, .cons (.op _ _) _, _, spine => by simp [varSpine] at spine

theorem instantiateArgs_varSpine {W : Type} {target : W → MetaArity S} (h : Assignment arity target)
    {ps Γ : Ctx S} (args : Args (signature S arity) (ps.map fun s => ([], s)) Γ) (ρ : Ren S ps Γ)
    (spine : varSpine args = some ρ) :
    argsToSub (instantiateArgs h args) = fun r y => Term.var (S := signature S target) (ρ r y) := by
  funext r y
  rw [argsToSub_instantiateArgs h ps args r y, varSpine_argsToSub args ρ spine r y]
  rfl

theorem spineIndices_length : ∀ {ps Γ : Ctx S} (ρ : Ren S ps Γ), (spineIndices ρ).length = ps.length
  | [], _, _ => rfl
  | _ :: _, _, ρ => congrArg Nat.succ (spineIndices_length (fun s j => ρ s (.succ j)))

theorem spineIndices_getElem : ∀ {ps Γ : Ctx S} (ρ : Ren S ps Γ) {s : S.Srt} (j : Var ps s),
    (spineIndices ρ)[CommonABT.index j]? = some (CommonABT.index (ρ s j))
  | [], _, _, _, j => nomatch j
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, _, ρ, _, .succ j => spineIndices_getElem (fun s j => ρ s (.succ j)) j

theorem mem_spineIndices : ∀ {ps Γ : Ctx S} (ρ : Ren S ps Γ) {i : ℕ}, i ∈ spineIndices ρ →
    ∃ (r : S.Srt) (j : Var ps r), CommonABT.index (ρ r j) = i
  | [], _, _, _, member => by simp [spineIndices] at member
  | p :: _, _, ρ, i, member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨p, .zero, rfl⟩
      · obtain ⟨r, j, same⟩ := mem_spineIndices (fun s j => ρ s (.succ j)) later
        exact ⟨r, .succ j, same⟩

theorem lowerSpine_varArgs : ∀ {ps Γ : Ctx S} (ρ : Ren S ps Γ),
    (CommonABT.lowerSpine (varArgs ρ)).map (SignatureIndexedABT.mapHeads Sum.inl) =
      ((spineIndices ρ).map .idx : List (Raw S))
  | [], _, _ => rfl
  | _ :: _, _, ρ => by
      simp only [varArgs, CommonABT.lowerSpine, spineIndices, List.map_cons]
      exact congrArg₂ List.cons rfl (lowerSpine_varArgs (fun s j => ρ s (.succ j)))

/-- Two variables of one context at the same index are one variable, of one sort. -/
theorem index_eq : ∀ {Γ : Ctx S} {r s : S.Srt} (x : Var Γ r) (y : Var Γ s),
    CommonABT.index x = CommonABT.index y → r = s ∧ HEq x y
  | _, _, _, .zero, .zero, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, .zero, .succ _, same => by simp [CommonABT.index] at same
  | _, _, _, .succ _, .zero, same => by simp [CommonABT.index] at same
  | _, _, _, .succ x, .succ y, same => by
      obtain ⟨rfl, inner⟩ := index_eq x y (by simpa [CommonABT.index] using same)
      cases eq_of_heq inner
      exact ⟨rfl, HEq.rfl⟩

/-- **Distinct indices make an injective spine.** -/
theorem spine_injective {ps Γ : Ctx S} (ρ : Ren S ps Γ) (distinct : (spineIndices ρ).Nodup) (s : S.Srt) :
    Function.Injective (ρ s) := by
  intro x y same
  have first := spineIndices_getElem ρ x
  have second := spineIndices_getElem ρ y
  rw [same] at first
  obtain ⟨boundX, valueX⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨boundY, valueY⟩ := List.getElem?_eq_some_iff.mp second
  have indices : CommonABT.index x = CommonABT.index y :=
    (List.Nodup.getElem_inj_iff distinct).mp (valueX.trans valueY.symm)
  exact CommonABT.index_injective indices

/-- **A grafted body of the signature is the lowering of its renaming.** -/
theorem graft_lowerTerm {ps Γ : Ctx S} (ρ : Ren S ps Γ) {s : S.Srt} (b : Term S ps s) :
    SignatureIndexedABT.ScopedApplication.graft ps.length ((spineIndices ρ).map .idx) (lowerTerm b) =
      some (lowerTerm (rename ρ b)) := by
  have lowered := CommonABT.graft_lower b (varArgs ρ)
  have mapped := SignatureIndexedABT.graft_mapHeads (Sum.inl (β := Ctx S × S.Srt)) ps.length
    (CommonABT.lowerSpine (varArgs ρ)) (CommonABT.lower b)
  rw [lowerSpine_varArgs, lowered, Option.map_some] at mapped
  rw [lowerTerm, mapped, lowerTerm, bind_varArgs]

/-! ## Lowering commutes with ground instantiation -/

/-- The bodies of a ground assignment as trees. -/
def lowerAssign (g : GroundAssignment arity) : Subst Name (Raw S) := fun n => (g n).map lowerTerm

mutual
/-- **Lowering commutes with ground instantiation**: the pattern of a term, instantiated by the trees
of a ground assignment, is the tree of the ground instance. -/
theorem lowerPat_inst (g : GroundAssignment arity) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S arity) Γ s) (tree : TreePat (RawHead S) (Occurrence (RawHead S) Name))
      (v : Term S Γ s), lowerPat t = some tree → ginst g t = some v →
      tree.inst (Pattern.atOccurrence (lowerAssign g)) = some (lowerTerm v)
  | _, _, .var x, tree, v, lowered, found => by
      simp only [lowerPat, Option.some.injEq] at lowered
      simp only [ginst, Option.some.injEq] at found
      subst lowered found
      rfl
  | _, _, .op (.inl o) args, tree, v, lowered, found => by
      simp only [lowerPat] at lowered
      obtain ⟨fields, inner, rfl⟩ := Option.map_eq_some_iff.mp lowered
      simp only [ginst] at found
      obtain ⟨values, ginner, rfl⟩ := Option.map_eq_some_iff.mp found
      simp only [TreePat.inst, lowerPatArgs_inst g args fields values inner ginner, Option.map_some]
      rfl
  | _, _, .op (.inr (.mk n)) args, tree, v, lowered, found => by
      simp only [lowerPat] at lowered
      obtain ⟨ρ, spine, rfl⟩ := Option.map_eq_some_iff.mp lowered
      simp only [ginst, ginstArgs_varSpine g args ρ spine] at found
      cases gn : g n with
      | none => simp [gn] at found
      | some body =>
          simp only [gn, Option.some.injEq] at found
          subst found
          simp only [TreePat.inst, Pattern.atOccurrence, lowerAssign, gn, Option.map_some, Option.bind_some]
          rw [graft_lowerTerm, bind_varArgs]

theorem lowerPatArgs_inst (g : GroundAssignment arity) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S arity) as Γ)
      (fields : TreePatFields (RawHead S) (Occurrence (RawHead S) Name)) (values : Args S as Γ),
      lowerPatArgs args = some fields → ginstArgs g args = some values →
      fields.inst (Pattern.atOccurrence (lowerAssign g)) =
        some (lowerFields values)
  | _, _, .nil, fields, values, lowered, found => by
      simp only [lowerPatArgs, Option.some.injEq] at lowered
      simp only [ginstArgs, Option.some.injEq] at found
      subst lowered found
      rfl
  | _, _, .cons head tail, fields, values, lowered, found => by
      simp only [lowerPatArgs] at lowered
      cases lh : lowerPat head with
      | none => simp [lh] at lowered
      | some p =>
          cases lt : lowerPatArgs tail with
          | none => simp [lh, lt] at lowered
          | some rest =>
              simp only [lh, lt, Option.some.injEq] at lowered
              subst lowered
              simp only [ginstArgs] at found
              cases gh : ginst g head with
              | none => simp [gh] at found
              | some h' =>
                  cases gt : ginstArgs g tail with
                  | none => simp [gh, gt] at found
                  | some t' =>
                      simp only [gh, gt, Option.some.injEq] at found
                      subst found
                      simp only [TreePatFields.inst, lowerPat_inst g head p h' lh gh,
                        lowerPatArgs_inst g tail rest t' lt gt]
                      rfl
end

/-! ## The names of a lowered pattern are the term's metavariables -/

mutual
theorem lowerPat_names :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S arity) Γ s) (tree : TreePat (RawHead S) (Occurrence (RawHead S) Name)),
      lowerPat t = some tree → ∀ n, (∃ o ∈ occurrences tree, o.name = n) ↔ n ∈ support t
  | _, _, .var x, tree, lowered, n => by
      simp only [lowerPat, Option.some.injEq] at lowered
      subst lowered
      simp [occurrences, support]
  | _, _, .op (.inl o) args, tree, lowered, n => by
      simp only [lowerPat] at lowered
      obtain ⟨fields, inner, rfl⟩ := Option.map_eq_some_iff.mp lowered
      simp only [occurrences, support]
      exact lowerPatArgs_names args fields inner n
  | _, _, .op (.inr (.mk m)) args, tree, lowered, n => by
      simp only [lowerPat] at lowered
      obtain ⟨ρ, spine, rfl⟩ := Option.map_eq_some_iff.mp lowered
      simp only [occurrences, support, varSpine_support args ρ spine]
      simp [eq_comm]

theorem lowerPatArgs_names :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S arity) as Γ)
      (fields : TreePatFields (RawHead S) (Occurrence (RawHead S) Name)),
      lowerPatArgs args = some fields → ∀ n, (∃ o ∈ fieldOccurrences fields, o.name = n) ↔ n ∈ supportArgs args
  | _, _, .nil, fields, lowered, n => by
      simp only [lowerPatArgs, Option.some.injEq] at lowered
      subst lowered
      simp [fieldOccurrences, supportArgs]
  | _, _, .cons head tail, fields, lowered, n => by
      simp only [lowerPatArgs] at lowered
      cases lh : lowerPat head with
      | none => simp [lh] at lowered
      | some p =>
          cases lt : lowerPatArgs tail with
          | none => simp [lh, lt] at lowered
          | some rest =>
              simp only [lh, lt, Option.some.injEq] at lowered
              subst lowered
              have first := lowerPat_names head p lh n
              have second := lowerPatArgs_names tail rest lt n
              simp only [fieldOccurrences, supportArgs, List.mem_append]
              constructor
              · rintro ⟨o, here | later, rfl⟩
                · exact .inl (first.mp ⟨o, here, rfl⟩)
                · exact .inr (second.mp ⟨o, later, rfl⟩)
              · rintro (here | later)
                · obtain ⟨o, member, same⟩ := first.mpr here
                  exact ⟨o, .inl member, same⟩
                · obtain ⟨o, member, same⟩ := second.mpr later
                  exact ⟨o, .inr member, same⟩
end

/-! ## Strengthening succeeds where the inverse renaming of trees stays in scope -/

/-- A map of indices lifted under `d` binders. -/
def liftRaw (d : ℕ) (π : ℕ → ℕ) (i : ℕ) : ℕ := if i < d then i else π (i - d) + d

theorem underBinders_rename (d : ℕ) (π : ℕ → ℕ) :
    underBinders d (fun i => (.idx (π i) : Raw S)) = fun i => .idx (liftRaw d π i) := by
  funext i
  rw [underBinders_eq]
  by_cases below : i < d
  · simp [below, liftRaw]
  · simp [below, liftRaw, SignatureIndexedABT.Term.lift]

theorem index_injPrefix : ∀ (bs : Ctx S) {Γ : Ctx S} {r : S.Srt} (j : Var bs r),
    CommonABT.index (injPrefix (Γ := Γ) bs j) = CommonABT.index j
  | [], _, _, j => nomatch j
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, _, _, .succ j => congrArg Nat.succ (index_injPrefix bs j)

theorem index_weakenVar : ∀ (bs : Ctx S) {Γ : Ctx S} {r : S.Srt} (y : Var Γ r),
    CommonABT.index (weakenVar bs y) = bs.length + CommonABT.index y
  | [], _, _, _ => by simp [weakenVar]
  | _ :: bs, _, _, y => by
      simp only [weakenVar, CommonABT.index, List.length_cons, index_weakenVar bs y]
      omega

theorem prefix_or_tail : ∀ (bs : Ctx S) {Γ : Ctx S} {r : S.Srt} (y : Var (bs ++ Γ) r),
    (∃ j : Var bs r, y = injPrefix bs j) ∨ ∃ y₀ : Var Γ r, y = weakenVar bs y₀
  | [], _, _, y => .inr ⟨y, rfl⟩
  | _ :: _, _, _, .zero => .inl ⟨.zero, rfl⟩
  | _ :: bs, _, _, .succ y => by
      rcases prefix_or_tail bs y with ⟨j, same⟩ | ⟨y₀, same⟩
      · exact .inl ⟨.succ j, congrArg Var.succ same⟩
      · exact .inr ⟨y₀, congrArg Var.succ same⟩

theorem liftS_un_injPrefix {Γ Δ : Ctx S} {ρ : Ren S Δ Γ} (St : Strengthener ρ) :
    ∀ (bs : List S.Srt) {r : S.Srt} (j : Var bs r),
      (St.liftS bs).un r (injPrefix (Γ := Γ) bs j) = some (injPrefix (Γ := Δ) bs j)
  | [], _, j => nomatch j
  | _ :: _, _, .zero => rfl
  | _ :: bs, r, .succ j => by
      simp only [injPrefix, Strengthener.liftS, Strengthener.liftUnStep, liftS_un_injPrefix St bs j]

theorem liftS_un_weakenVar {Γ Δ : Ctx S} {ρ : Ren S Δ Γ} (St : Strengthener ρ) :
    ∀ (bs : List S.Srt) {r : S.Srt} (y : Var Γ r),
      (St.liftS bs).un r (weakenVar bs y) = (St.un r y).map (weakenVar bs)
  | [], r, y => by
      simp [Strengthener.liftS, weakenVar]
  | _ :: bs, r, y => by
      simp only [weakenVar, Strengthener.liftS, Strengthener.liftUnStep, liftS_un_weakenVar St bs y]
      cases St.un r y <;> rfl

/-- What the inverse map of indices must do: send each recognised variable to its preimage, and
each unrecognised one out of scope. -/
structure Inverts {Γ Δ : Ctx S} {ρ : Ren S Δ Γ} (St : Strengthener ρ) (π : ℕ → ℕ) : Prop where
  hit : ∀ (r : S.Srt) (y : Var Γ r) (x : Var Δ r), St.un r y = some x →
    π (CommonABT.index y) = CommonABT.index x
  miss : ∀ (r : S.Srt) (y : Var Γ r), St.un r y = none → Δ.length ≤ π (CommonABT.index y)

theorem Inverts.lift {Γ Δ : Ctx S} {ρ : Ren S Δ Γ} {St : Strengthener ρ} {π : ℕ → ℕ}
    (inverts : Inverts St π) (bs : List S.Srt) : Inverts (St.liftS bs) (liftRaw bs.length π) where
  hit r y x found := by
    rcases prefix_or_tail bs y with ⟨j, rfl⟩ | ⟨y₀, rfl⟩
    · rw [liftS_un_injPrefix] at found
      cases Option.some.inj found
      rw [index_injPrefix, index_injPrefix]
      simp [liftRaw, CommonABT.index_lt j]
    · rw [liftS_un_weakenVar] at found
      obtain ⟨x₀, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [index_weakenVar, index_weakenVar, liftRaw, ite_eq_right (by omega), Nat.add_sub_cancel_left,
        inverts.hit r y₀ x₀ inner]
      omega
  miss r y found := by
    rcases prefix_or_tail bs y with ⟨j, rfl⟩ | ⟨y₀, rfl⟩
    · rw [liftS_un_injPrefix] at found
      cases found
    · rw [liftS_un_weakenVar] at found
      have inner : St.un r y₀ = none := by
        cases known : St.un r y₀ with
        | none => rfl
        | some _ => rw [known] at found; cases found
      have bound := inverts.miss r y₀ inner
      rw [index_weakenVar, liftRaw, ite_eq_right (by omega), Nat.add_sub_cancel_left, List.length_append]
      omega

mutual
/-- **Strengthening succeeds** where the inverse map of indices keeps the tree in scope. -/
theorem strengthen_isSome {Γ Δ : Ctx S} {ρ : Ren S Δ Γ} (St : Strengthener ρ) (π : ℕ → ℕ)
    (inverts : Inverts St π) :
    ∀ {s : S.Srt} (t : Term S Γ s),
      SignatureIndexedABT.Term.supportedAt Δ.length
        (SignatureIndexedABT.Term.substituteMany (fun i => (.idx (π i) : Raw S)) (lowerTerm t)) = true →
      (strengthenT St t).isSome
  | _, .var y, inScope => by
      cases found : St.un _ y with
      | none =>
          have far := inverts.miss _ y found
          simp only [lowerTerm_var, SignatureIndexedABT.Term.substituteMany_idx,
            SignatureIndexedABT.Term.supportedAt, decide_eq_true_eq] at inScope
          omega
      | some x => simp [strengthenT, found]
  | _, .op o args, inScope => by
      have inner := strengthenA_isSome St π inverts args (by
        simpa only [lowerTerm_op, substitute_node, SignatureIndexedABT.Term.supportedAt] using inScope)
      simp only [strengthenT, Option.isSome_map]
      exact inner

theorem strengthenA_isSome {Γ Δ : Ctx S} {ρ : Ren S Δ Γ} (St : Strengthener ρ) (π : ℕ → ℕ)
    (inverts : Inverts St π) :
    ∀ {as : List (List S.Srt × S.Srt)} (args : Args S as Γ),
      SignatureIndexedABT.Term.Fields.supportedAt Δ.length
        (substituteFields (fun i => (.idx (π i) : Raw S)) (lowerFields args)) = true →
      (strengthenA St args).isSome
  | _, .nil, _ => rfl
  | _, .cons (bs := bs) head tail, inScope => by
      rw [lowerFields_cons, substitute_fields_cons, underBinders_rename] at inScope
      simp only [SignatureIndexedABT.Term.Fields.supportedAt, Bool.and_eq_true] at inScope
      have headSome := strengthen_isSome (St.liftS bs) (liftRaw bs.length π) (inverts.lift bs) head
        (by rw [List.length_append, Nat.add_comm]; exact inScope.1)
      have tailSome := strengthenA_isSome St π inverts tail inScope.2
      obtain ⟨h', eh⟩ := Option.isSome_iff_exists.mp headSome
      obtain ⟨t', et⟩ := Option.isSome_iff_exists.mp tailSome
      simp only [strengthenA, eh, et]
      rfl
end

theorem graft_scoped {Head : Type} {arity : ℕ} {args : List (SignatureIndexedABT.Term Head)}
    {body target : SignatureIndexedABT.Term Head}
    (applied : SignatureIndexedABT.ScopedApplication.graft arity args body = some target) :
    SignatureIndexedABT.Term.supportedAt arity body = true := by
  unfold SignatureIndexedABT.ScopedApplication.graft at applied
  split at applied
  · rename_i qualified
    exact qualified.2
  · cases applied

theorem distinct_of_checked {ps Γ : Ctx S} (ρ : Ren S ps Γ) {n : Name}
    (checked : (occurrences (TreePat.mvar (Head := RawHead S) ⟨n, ps.length, (spineIndices ρ).map .idx⟩)).all
      Occurrence.inputCheck = true) : (spineIndices ρ).Nodup := by
  simp only [occurrences, List.all_cons, List.all_nil, Bool.and_true, Occurrence.inputCheck,
    Recovery.indices?_map, decide_eq_true_eq] at checked
  exact checked.2

/-! ## Instances of lowered patterns stay in scope -/

mutual
/-- **Every occurrence of a metavariable in a lowered pattern carries its declared arity.** -/
theorem lowerPat_arity :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S arity) Γ s)
      (tree : TreePat (RawHead S) (Occurrence (RawHead S) Name)),
      lowerPat t = some tree → ∀ o ∈ occurrences tree, o.arity = (arity o.name).1.length
  | _, _, .var _, tree, lowered, o, member => by
      simp only [lowerPat, Option.some.injEq] at lowered
      subst lowered
      simp [occurrences] at member
  | _, _, .op (.inl _) args, tree, lowered, o, member => by
      simp only [lowerPat] at lowered
      obtain ⟨fields, inner, rfl⟩ := Option.map_eq_some_iff.mp lowered
      exact lowerPatArgs_arity args fields inner o member
  | _, _, .op (.inr (.mk n)) args, tree, lowered, o, member => by
      simp only [lowerPat] at lowered
      obtain ⟨ρ, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
      simp only [occurrences, List.mem_singleton] at member
      subst member
      rfl

theorem lowerPatArgs_arity :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S arity) as Γ)
      (fields : TreePatFields (RawHead S) (Occurrence (RawHead S) Name)),
      lowerPatArgs args = some fields → ∀ o ∈ fieldOccurrences fields, o.arity = (arity o.name).1.length
  | _, _, .nil, fields, lowered, o, member => by
      simp only [lowerPatArgs, Option.some.injEq] at lowered
      subst lowered
      simp [fieldOccurrences] at member
  | _, _, .cons head tail, fields, lowered, o, member => by
      simp only [lowerPatArgs] at lowered
      cases lh : lowerPat head with
      | none => simp [lh] at lowered
      | some p =>
          cases lt : lowerPatArgs tail with
          | none => simp [lh, lt] at lowered
          | some rest =>
              simp only [lh, lt, Option.some.injEq] at lowered
              subst lowered
              simp only [fieldOccurrences, List.mem_append] at member
              rcases member with here | later
              · exact lowerPat_arity head p lh o here
              · exact lowerPatArgs_arity tail rest lt o later
end

theorem spineIndices_scoped : ∀ {ps Γ : Ctx S} (ρ : Ren S ps Γ),
    ∀ arg ∈ ((spineIndices ρ).map .idx : List (Raw S)), SignatureIndexedABT.Term.supportedAt Γ.length arg = true
  | [], _, _, arg, member => by simp [spineIndices] at member
  | _ :: _, _, ρ, arg, member => by
      simp only [spineIndices, List.map_cons, List.mem_cons] at member
      rcases member with rfl | later
      · simp [SignatureIndexedABT.Term.supportedAt, CommonABT.index_lt]
      · exact spineIndices_scoped (fun s j => ρ s (.succ j)) arg later

mutual
/-- **The instances of a lowered pattern stay in scope**: when every occurrence's metavariable has a
body in scope of its parameters, the pattern instantiates to a tree in scope of its context. -/
theorem lowerPat_inst_scoped (σ : Subst Name (Raw S)) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S arity) Γ s)
      (tree : TreePat (RawHead S) (Occurrence (RawHead S) Name)), lowerPat t = some tree →
      (∀ o ∈ occurrences tree, ∃ body, σ o.name = some body ∧
        SignatureIndexedABT.Term.supportedAt o.arity body = true) →
      ∃ r, tree.inst (Pattern.atOccurrence σ) = some r ∧ SignatureIndexedABT.Term.supportedAt Γ.length r = true
  | _, _, .var x, tree, lowered, _ => by
      simp only [lowerPat, Option.some.injEq] at lowered
      subst lowered
      exact ⟨_, rfl, by simp [SignatureIndexedABT.Term.supportedAt, CommonABT.index_lt]⟩
  | _, _, .op (.inl o) args, tree, lowered, bodies => by
      simp only [lowerPat] at lowered
      obtain ⟨fields, inner, rfl⟩ := Option.map_eq_some_iff.mp lowered
      obtain ⟨rs, instFields, inScope⟩ := lowerPatArgs_inst_scoped σ args fields inner bodies
      refine ⟨.node (.inl ⟨_, o⟩) rs, ?_, inScope⟩
      simp only [TreePat.inst, instFields, Option.map_some]
  | _, _, .op (.inr (.mk n)) args, tree, lowered, bodies => by
      simp only [lowerPat] at lowered
      obtain ⟨ρ, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
      obtain ⟨body, assigned, bodyScoped⟩ := bodies ⟨n, (arity n).1.length, (spineIndices ρ).map .idx⟩
        (by simp [occurrences])
      have assigned' : σ n = some body := assigned
      have bodyScoped' : SignatureIndexedABT.Term.supportedAt (arity n).1.length body = true := bodyScoped
      have applied : SignatureIndexedABT.ScopedApplication.graft (arity n).1.length ((spineIndices ρ).map .idx) body =
          some (SignatureIndexedABT.Term.substituteMany
            (SignatureIndexedABT.ScopedApplication.argumentAt ((spineIndices ρ).map .idx)) body) := by
        unfold SignatureIndexedABT.ScopedApplication.graft
        have count : ((spineIndices ρ).map (SignatureIndexedABT.Term.idx (Head := RawHead S))).length =
            (arity n).1.length := by
          rw [List.length_map, spineIndices_length]
        simp only [count, bodyScoped', and_self, ↓reduceIte]
      refine ⟨_, ?_, SignatureIndexedABT.ScopedApplication.graft_supported (spineIndices_scoped ρ) applied⟩
      change (σ n).bind _ = _
      rw [assigned', Option.bind_some]
      exact applied

theorem lowerPatArgs_inst_scoped (σ : Subst Name (Raw S)) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S arity) as Γ)
      (fields : TreePatFields (RawHead S) (Occurrence (RawHead S) Name)), lowerPatArgs args = some fields →
      (∀ o ∈ fieldOccurrences fields, ∃ body, σ o.name = some body ∧
        SignatureIndexedABT.Term.supportedAt o.arity body = true) →
      ∃ rs, fields.inst (Pattern.atOccurrence σ) = some rs ∧
        SignatureIndexedABT.Term.Fields.supportedAt Γ.length rs = true
  | _, _, .nil, fields, lowered, _ => by
      simp only [lowerPatArgs, Option.some.injEq] at lowered
      subst lowered
      exact ⟨_, rfl, rfl⟩
  | _, Γ, .cons (bs := bs) head tail, fields, lowered, bodies => by
      simp only [lowerPatArgs] at lowered
      cases lh : lowerPat head with
      | none => simp [lh] at lowered
      | some p =>
          cases lt : lowerPatArgs tail with
          | none => simp [lh, lt] at lowered
          | some rest =>
              simp only [lh, lt, Option.some.injEq] at lowered
              subst lowered
              obtain ⟨r, instHead, headScoped⟩ := lowerPat_inst_scoped σ head p lh
                (fun o member => bodies o (by simp [fieldOccurrences, member]))
              obtain ⟨rs, instTail, tailScoped⟩ := lowerPatArgs_inst_scoped σ tail rest lt
                (fun o member => bodies o (by simp [fieldOccurrences, member]))
              refine ⟨.cons bs.length r rs, by simp [TreePatFields.inst, instHead, instTail], ?_⟩
              simp only [SignatureIndexedABT.Term.Fields.supportedAt, tailScoped, Bool.and_true]
              rw [List.length_append, Nat.add_comm] at headScoped
              exact headScoped
end

/-! ## Strip: a term at a frame without metavariables is a term of the signature -/

section Strip

variable {W : Type} {target : W → MetaArity S}

mutual
/-- **The term of the signature a term at a frame is**, when it uses no metavariable. -/
def strip : {Γ : Ctx S} → {s : S.Srt} → Term (signature S target) Γ s → Option (Term S Γ s)
  | _, _, .var x => some (.var x)
  | _, _, .op (.inl o) args => (stripArgs args).map (.op o)
  | _, _, .op (.inr _) _ => none

def stripArgs : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args (signature S target) as Γ →
    Option (Args S as Γ)
  | _, _, .nil => some .nil
  | _, _, .cons head tail =>
      match strip head, stripArgs tail with
      | some h, some t => some (.cons h t)
      | _, _ => none
end

mutual
theorem strip_include : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s),
    strip (Rigid.includeTerm target t) = some t
  | _, _, .var _ => rfl
  | _, _, .op o args => by simp only [Rigid.includeTerm, strip, stripArgs_include args, Option.map_some]

theorem stripArgs_include : ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args S as Γ),
    stripArgs (Rigid.includeArgs target args) = some args
  | _, _, .nil => rfl
  | _, _, .cons head tail => by simp only [Rigid.includeArgs, stripArgs, strip_include head, stripArgs_include tail]
end

mutual
theorem strip_rename : ∀ {Γ Δ : Ctx S} {s : S.Srt} (ρ : Ren S Γ Δ) (t : Term (signature S target) Γ s),
    strip (rename (S := signature S target) ρ t) = (strip t).map (rename ρ)
  | _, _, _, _, .var _ => rfl
  | _, _, _, ρ, .op (.inl o) args => by
      simp only [OSLF.Binding.rename, strip, stripArgs_renameArgs ρ args, Option.map_map]
      rfl
  | _, _, _, _, .op (.inr (.mk _)) _ => rfl

theorem stripArgs_renameArgs : ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (ρ : Ren S Γ Δ)
    (args : Args (signature S target) as Γ),
    stripArgs (renameArgs (S := signature S target) ρ args) = (stripArgs args).map (renameArgs ρ)
  | _, _, _, _, .nil => rfl
  | _, _, _, ρ, .cons (bs := bs) head tail => by
      simp only [renameArgs, stripArgs, strip_rename (liftRen ρ bs) head, stripArgs_renameArgs ρ tail]
      cases strip head <;> cases stripArgs tail <;> rfl
end

end Strip

/-! ## Uniqueness, and readback from solutions at declaration frames -/

section Intrinsic

variable {W : Type} {target : W → MetaArity S}

mutual
/-- **Readback from a solution at a declaration frame**: an assignment that instantiates a pattern to
a ground term assigns each of its metavariables a ground body, and those bodies instantiate the
pattern to that term. -/
theorem readback_intrinsic (h : Assignment arity target) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S arity) Γ s)
      (tree : TreePat (RawHead S) (Occurrence (RawHead S) Name)) (v : Term S Γ s),
      lowerPat t = some tree → instantiate h t = Rigid.includeTerm target v →
      ginst (fun n => strip (h n)) t = some v
  | _, _, .var x, _, .var y, _, solved => by
      simp only [instantiate, Rigid.includeTerm, Term.var.injEq] at solved
      subst solved
      rfl
  | _, _, .var _, _, .op _ _, _, solved => by simp [instantiate, Rigid.includeTerm] at solved
  | _, _, .op (.inl _) _, _, .var _, _, solved => by simp [instantiate, Rigid.includeTerm] at solved
  | _, _, .op (.inl o) args, _, .op o' args', lowered, solved => by
      simp only [lowerPat] at lowered
      obtain ⟨fields, inner, _⟩ := Option.map_eq_some_iff.mp lowered
      simp only [instantiate, Rigid.includeTerm] at solved
      obtain ⟨ops, sameArgs⟩ := Term.op.inj solved
      cases Sum.inl.inj ops
      simp only [ginst, readbackArgs_intrinsic h args fields args' inner (eq_of_heq sameArgs),
        Option.map_some]
  | _, _, .op (.inr (.mk n)) args, _, v, lowered, solved => by
      simp only [lowerPat] at lowered
      obtain ⟨ρ, spine, _⟩ := Option.map_eq_some_iff.mp lowered
      simp only [instantiate] at solved
      rw [instantiateArgs_varSpine h args ρ spine, bind_var_eq_rename] at solved
      have stripped := congrArg strip solved
      rw [strip_rename, strip_include] at stripped
      obtain ⟨b, found, renamed⟩ := Option.map_eq_some_iff.mp stripped
      simp only [ginst, ginstArgs_varSpine _ args ρ spine, found, bind_varArgs, renamed]

theorem readbackArgs_intrinsic (h : Assignment arity target) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S arity) as Γ)
      (fields : TreePatFields (RawHead S) (Occurrence (RawHead S) Name)) (values : Args S as Γ),
      lowerPatArgs args = some fields → instantiateArgs h args = Rigid.includeArgs target values →
      ginstArgs (fun n => strip (h n)) args = some values
  | _, _, .nil, _, .nil, _, _ => rfl
  | _, _, .cons head tail, _, .cons value values, lowered, solved => by
      simp only [lowerPatArgs] at lowered
      cases lh : lowerPat head with
      | none => simp [lh] at lowered
      | some p =>
          cases lt : lowerPatArgs tail with
          | none => simp [lh, lt] at lowered
          | some rest =>
              simp only [instantiateArgs, Rigid.includeArgs] at solved
              obtain ⟨first, second⟩ := Args.cons.inj solved
              simp only [ginstArgs, readback_intrinsic h head p value lh first,
                readbackArgs_intrinsic h tail rest values lt second]
end

mutual
/-- **Solutions of a checked pattern are unique on its metavariables.** -/
theorem instantiate_unique (h₁ h₂ : Assignment arity target) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S arity) Γ s)
      (tree : TreePat (RawHead S) (Occurrence (RawHead S) Name)),
      lowerPat t = some tree → (occurrences tree).all Occurrence.inputCheck = true →
      instantiate h₁ t = instantiate h₂ t → ∀ n ∈ support t, h₁ n = h₂ n
  | _, _, .var _, _, _, _, _, n, member => by simp [support] at member
  | _, _, .op (.inl o) args, _, lowered, checked, same, n, member => by
      simp only [lowerPat] at lowered
      obtain ⟨fields, inner, rfl⟩ := Option.map_eq_some_iff.mp lowered
      simp only [instantiate] at same
      obtain ⟨_, sameArgs⟩ := Term.op.inj same
      exact instantiateArgs_unique h₁ h₂ args fields inner (by simpa [occurrences] using checked)
        (eq_of_heq sameArgs) n member
  | _, _, .op (.inr (.mk m)) args, _, lowered, checked, same, n, member => by
      simp only [lowerPat] at lowered
      obtain ⟨ρ, spine, rfl⟩ := Option.map_eq_some_iff.mp lowered
      simp only [support, varSpine_support args ρ spine, List.mem_singleton] at member
      subst member
      simp only [instantiate] at same
      rw [instantiateArgs_varSpine h₁ args ρ spine, instantiateArgs_varSpine h₂ args ρ spine,
        bind_var_eq_rename, bind_var_eq_rename] at same
      exact rename_injective (@RenamingInverse.strengthener (signature S target) (Classical.decEq _) _ _ ρ
        (spine_injective ρ (distinct_of_checked ρ checked))) same

theorem instantiateArgs_unique (h₁ h₂ : Assignment arity target) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S arity) as Γ)
      (fields : TreePatFields (RawHead S) (Occurrence (RawHead S) Name)),
      lowerPatArgs args = some fields → (fieldOccurrences fields).all Occurrence.inputCheck = true →
      instantiateArgs h₁ args = instantiateArgs h₂ args → ∀ n ∈ supportArgs args, h₁ n = h₂ n
  | _, _, .nil, _, _, _, _, n, member => by simp [supportArgs] at member
  | _, _, .cons head tail, _, lowered, checked, same, n, member => by
      simp only [lowerPatArgs] at lowered
      cases lh : lowerPat head with
      | none => simp [lh] at lowered
      | some p =>
          cases lt : lowerPatArgs tail with
          | none => simp [lh, lt] at lowered
          | some rest =>
              simp only [lh, lt, Option.some.injEq] at lowered
              subst lowered
              simp only [fieldOccurrences, List.all_append, Bool.and_eq_true] at checked
              simp only [instantiateArgs] at same
              obtain ⟨first, second⟩ := Args.cons.inj same
              simp only [supportArgs, List.mem_append] at member
              rcases member with here | later
              · exact instantiate_unique h₁ h₂ head p lh checked.1 first n here
              · exact instantiateArgs_unique h₁ h₂ tail rest lt checked.2 second n later
end

end Intrinsic

section Readback

variable [DecidableEq S.Srt]

/-- **The inverse of a distinct spine inverts its renaming.** -/
theorem spine_inverts {ps Γ : Ctx S} (ρ : Ren S ps Γ) (distinct : (spineIndices ρ).Nodup) :
    Inverts (RenamingInverse.strengthener ρ (spine_injective ρ distinct)) (fun i => (spineIndices ρ).idxOf i) where
  hit r y x found := by
    have same := RenamingInverse.inverse_sound ρ r y x found
    subst same
    have position := spineIndices_getElem ρ x
    obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp position
    rw [← value]
    exact List.Nodup.idxOf_getElem distinct _ bound
  miss r y found := by
    rw [← spineIndices_length ρ]
    apply le_of_eq
    symm
    apply List.idxOf_eq_length
    intro member
    obtain ⟨r', j, same⟩ := mem_spineIndices ρ member
    obtain ⟨rfl, image⟩ := index_eq (ρ r' j) y same
    cases eq_of_heq image
    have recognised := RenamingInverse.inverse_complete ρ (spine_injective ρ distinct) r' j
    change RenamingInverse.inverse ρ r' (ρ r' j) = none at found
    rw [recognised] at found
    cases found

/-- Read a tree back as a term of the signature at a context and a sort. -/
def readTerm (x : Raw S) (Γ : Ctx S) (s : S.Srt) : Option (Term S Γ s) :=
  (SignatureIndexedABT.traverseHeads? Sum.getLeft? x).bind fun y => CommonABT.read y Γ s

theorem readTerm_lowerTerm {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : readTerm (lowerTerm t) Γ s = some t := by
  rw [readTerm, lowerTerm, SignatureIndexedABT.traverse_mapHeads Sum.inl Sum.getLeft? (fun _ => rfl),
    Option.bind_some, CommonABT.read_lower]

/-- The ground assignment a substitution of trees reads back as. -/
def readAssign (σ : Subst Name (Raw S)) : GroundAssignment arity := fun n =>
  (σ n).bind fun x => readTerm x (arity n).1 (arity n).2

mutual
/-- **Readback from a solution of the machine**: a substitution of trees that instantiates the pattern
of a checked term to the tree of a ground term reads back as ground bodies, which instantiate the term
to that ground term. The bodies are found by strengthening the matched subterms along the distinct
variables each metavariable is applied to. -/
theorem readback (σ : Subst Name (Raw S)) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S arity) Γ s)
      (tree : TreePat (RawHead S) (Occurrence (RawHead S) Name)) (v : Term S Γ s),
      lowerPat t = some tree → (occurrences tree).all Occurrence.inputCheck = true →
      tree.inst (Pattern.atOccurrence σ) = some (lowerTerm v) → ginst (readAssign σ) t = some v
  | _, _, .var x, _, .var y, lowered, _, solved => by
      simp only [lowerPat, Option.some.injEq] at lowered
      subst lowered
      simp only [TreePat.inst, Option.some.injEq, lowerTerm_var] at solved
      cases CommonABT.index_injective (SignatureIndexedABT.Term.idx.inj solved)
      rfl
  | _, _, .var _, _, .op _ _, lowered, _, solved => by
      simp only [lowerPat, Option.some.injEq] at lowered
      subst lowered
      simp [TreePat.inst, lowerTerm_op] at solved
  | _, _, .op (.inl _) _, _, .var _, lowered, _, solved => by
      simp only [lowerPat] at lowered
      obtain ⟨fields, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
      simp only [TreePat.inst] at solved
      obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp solved
      simp [lowerTerm_var] at same
  | _, _, .op (.inl o) args, _, .op o' args', lowered, checked, solved => by
      simp only [lowerPat] at lowered
      obtain ⟨fields, inner, rfl⟩ := Option.map_eq_some_iff.mp lowered
      simp only [TreePat.inst] at solved
      obtain ⟨fields', instFields, same⟩ := Option.map_eq_some_iff.mp solved
      rw [lowerTerm_op] at same
      obtain ⟨heads, rest⟩ := SignatureIndexedABT.Term.node.inj same
      cases eq_of_heq (Sigma.mk.inj (Sum.inl.inj heads)).2
      subst rest
      simp only [ginst, readbackArgs σ args fields args' inner (by simpa [occurrences] using checked)
        instFields, Option.map_some]
  | _, _, .op (.inr (.mk n)) args, _, v, lowered, checked, solved => by
      simp only [lowerPat] at lowered
      obtain ⟨ρ, spine, rfl⟩ := Option.map_eq_some_iff.mp lowered
      have distinct := distinct_of_checked ρ checked
      simp only [TreePat.inst, Pattern.atOccurrence] at solved
      cases sn : σ n with
      | none => simp [sn] at solved
      | some body =>
          rw [sn, Option.bind_some, ← spineIndices_length ρ] at solved
          have inverse := Recovery.inverse_graft distinct solved
          have bodyScoped := graft_scoped solved
          rw [spineIndices_length ρ] at bodyScoped
          have strengthened := strengthen_isSome
            (RenamingInverse.strengthener ρ (spine_injective ρ distinct)) _ (spine_inverts ρ distinct) v (by
              rw [SignatureIndexedABT.Term.substituteMany_renaming]
              change SignatureIndexedABT.Term.supportedAt _ (Recovery.inverse (spineIndices ρ) (lowerTerm v)) = true
              rw [inverse]
              exact bodyScoped)
          obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp strengthened
          have renamed : rename ρ b = v := rename_strengthenT _ v b found
          have lowered := graft_lowerTerm ρ b
          rw [renamed, ← spineIndices_length ρ] at lowered
          have bodyEq : body = lowerTerm b := Recovery.graft_unique distinct solved lowered
          simp only [ginst, ginstArgs_varSpine _ args ρ spine, readAssign, sn, bodyEq, Option.bind_some,
            readTerm_lowerTerm, bind_varArgs, renamed]

theorem readbackArgs (σ : Subst Name (Raw S)) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S arity) as Γ)
      (fields : TreePatFields (RawHead S) (Occurrence (RawHead S) Name)) (values : Args S as Γ),
      lowerPatArgs args = some fields → (fieldOccurrences fields).all Occurrence.inputCheck = true →
      fields.inst (Pattern.atOccurrence σ) = some (lowerFields values) →
      ginstArgs (readAssign σ) args = some values
  | _, _, .nil, _, .nil, _, _, _ => rfl
  | _, _, .cons head tail, fields, .cons value values, lowered, checked, solved => by
      simp only [lowerPatArgs] at lowered
      cases lh : lowerPat head with
      | none => simp [lh] at lowered
      | some p =>
          cases lt : lowerPatArgs tail with
          | none => simp [lh, lt] at lowered
          | some rest =>
              simp only [lh, lt, Option.some.injEq] at lowered
              subst lowered
              simp only [fieldOccurrences, List.all_append, Bool.and_eq_true] at checked
              rw [lowerFields_cons] at solved
              simp only [TreePatFields.inst] at solved
              cases ip : p.inst (Pattern.atOccurrence σ) with
              | none => simp [ip] at solved
              | some x =>
                  cases ir : rest.inst (Pattern.atOccurrence σ) with
                  | none => simp [ip, ir] at solved
                  | some xs =>
                      simp only [ip, ir, Option.some.injEq] at solved
                      obtain ⟨_, headEq, tailEq⟩ := SignatureIndexedABT.Fields.cons.inj solved
                      subst headEq tailEq
                      simp only [ginstArgs, readback σ head p value lh checked.1 ip,
                        readbackArgs σ tail rest values lt checked.2 ir]
end

theorem traverse_sound {A B : Type} (write : A → B) (read : B → Option A)
    (sound : ∀ b a, read b = some a → write a = b) :
    ∀ (x : SignatureIndexedABT.Term B) (y : SignatureIndexedABT.Term A),
      SignatureIndexedABT.traverseHeads? read x = some y → SignatureIndexedABT.mapHeads write y = x
  | .idx _, y, found => by
      simp only [SignatureIndexedABT.traverseHeads?, Option.some.injEq] at found
      subst found
      rfl
  | .node head fields, y, found => by
      simp only [SignatureIndexedABT.traverseHeads?] at found
      cases rh : read head with
      | none => simp [rh] at found
      | some a =>
          cases rf : SignatureIndexedABT.traverseFieldHeads? read fields with
          | none => simp [rh, rf] at found
          | some fs =>
              simp only [rh, rf, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq] at found
              subst found
              simp only [SignatureIndexedABT.mapHeads, sound head a rh, traverseFields_sound write read sound fields fs rf]
where
  traverseFields_sound (write : A → B) (read : B → Option A) (sound : ∀ b a, read b = some a → write a = b) :
      ∀ (x : SignatureIndexedABT.Fields B) (y : SignatureIndexedABT.Fields A),
        SignatureIndexedABT.traverseFieldHeads? read x = some y → SignatureIndexedABT.mapFieldHeads write y = x
    | .nil, y, found => by
        simp only [SignatureIndexedABT.traverseFieldHeads?, Option.some.injEq] at found
        subst found
        rfl
    | .cons depth term rest, y, found => by
        simp only [SignatureIndexedABT.traverseFieldHeads?] at found
        cases rt : SignatureIndexedABT.traverseHeads? read term with
        | none => simp [rt] at found
        | some t =>
            cases rr : SignatureIndexedABT.traverseFieldHeads? read rest with
            | none => simp [rt, rr] at found
            | some r =>
                simp only [rt, rr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                  Option.some.injEq] at found
                subst found
                simp only [SignatureIndexedABT.mapFieldHeads, traverse_sound write read sound term t rt,
                  traverseFields_sound write read sound rest r rr]

theorem readTerm_sound {x : Raw S} {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s} (found : readTerm x Γ s = some t) :
    lowerTerm t = x := by
  simp only [readTerm] at found
  obtain ⟨y, traversed, read⟩ := Option.bind_eq_some_iff.mp found
  rw [lowerTerm, (CommonABT.read_eq_some_iff y Γ s t).mp read]
  exact traverse_sound Sum.inl Sum.getLeft?
    (fun b a got => by cases b <;> simp_all [Sum.getLeft?]) x y traversed

end Readback

/-! ## Ground instantiation reads only its metavariables -/

mutual
theorem ginst_isSome (g : GroundAssignment arity) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S arity) Γ s),
      (∀ n ∈ support t, (g n).isSome) → (ginst g t).isSome
  | _, _, .var _, _ => rfl
  | _, _, .op (.inl _) args, defined => by
      simp only [ginst, Option.isSome_map]
      exact ginstArgs_isSome g args (by simpa [support] using defined)
  | _, _, .op (.inr (.mk n)) args, defined => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (defined n (by simp [support]))
      obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp
        (ginstArgs_isSome g args (fun m member => defined m (by simp [support, member])))
      simp [ginst, hb, hvs]

theorem ginstArgs_isSome (g : GroundAssignment arity) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S arity) as Γ),
      (∀ n ∈ supportArgs args, (g n).isSome) → (ginstArgs g args).isSome
  | _, _, .nil, _ => rfl
  | _, _, .cons head tail, defined => by
      obtain ⟨h', eh⟩ := Option.isSome_iff_exists.mp
        (ginst_isSome g head (fun n member => defined n (by simp [supportArgs, member])))
      obtain ⟨t', et⟩ := Option.isSome_iff_exists.mp
        (ginstArgs_isSome g tail (fun n member => defined n (by simp [supportArgs, member])))
      simp [ginstArgs, eh, et]
end

mutual
theorem ginst_support (g : GroundAssignment arity) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S arity) Γ s) (v : Term S Γ s),
      ginst g t = some v → ∀ n ∈ support t, (g n).isSome
  | _, _, .var _, _, _, n, member => by simp [support] at member
  | _, _, .op (.inl _) args, v, found, n, member => by
      simp only [ginst] at found
      obtain ⟨values, inner, _⟩ := Option.map_eq_some_iff.mp found
      exact ginstArgs_support g args values inner n (by simpa [support] using member)
  | _, _, .op (.inr (.mk m)) args, v, found, n, member => by
      simp only [ginst] at found
      cases gm : g m with
      | none => simp [gm] at found
      | some b =>
          cases ga : ginstArgs g args with
          | none => simp [gm, ga] at found
          | some values =>
              simp only [support, List.mem_cons] at member
              rcases member with rfl | later
              · simp [gm]
              · exact ginstArgs_support g args values ga n later

theorem ginstArgs_support (g : GroundAssignment arity) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args (signature S arity) as Γ) (values : Args S as Γ),
      ginstArgs g args = some values → ∀ n ∈ supportArgs args, (g n).isSome
  | _, _, .nil, _, _, n, member => by simp [supportArgs] at member
  | _, _, .cons head tail, values, found, n, member => by
      simp only [ginstArgs] at found
      cases gh : ginst g head with
      | none => simp [gh] at found
      | some h' =>
          cases gt : ginstArgs g tail with
          | none => simp [gh, gt] at found
          | some t' =>
              simp only [supportArgs, List.mem_append] at member
              rcases member with here | later
              · exact ginst_support g head h' gh n here
              · exact ginstArgs_support g tail t' gt n later
end

section Strip

variable {W : Type} {target : W → MetaArity S}

mutual
theorem strip_sound : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (signature S target) Γ s) (b : Term S Γ s),
    strip t = some b → Rigid.includeTerm target b = t
  | _, _, .var _, b, found => by
      simp only [strip, Option.some.injEq] at found
      subst found
      rfl
  | _, _, .op (.inl _) args, b, found => by
      simp only [strip] at found
      obtain ⟨bs, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      simp only [Rigid.includeTerm, stripArgs_sound args bs inner]
  | _, _, .op (.inr (.mk _)) _, _, found => by simp [strip] at found

theorem stripArgs_sound : ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    (args : Args (signature S target) as Γ) (bs : Args S as Γ),
    stripArgs args = some bs → Rigid.includeArgs target bs = args
  | _, _, .nil, bs, found => by
      simp only [stripArgs, Option.some.injEq] at found
      subst found
      rfl
  | _, _, .cons head tail, bs, found => by
      simp only [stripArgs] at found
      cases sh : strip head with
      | none => simp [sh] at found
      | some h' =>
          cases st : stripArgs tail with
          | none => simp [sh, st] at found
          | some t' =>
              simp only [sh, st, Option.some.injEq] at found
              subst found
              simp only [Rigid.includeArgs, strip_sound head h' sh, stripArgs_sound tail t' st]
end

end Strip

/-! ## Observations -/

/-- **A ground observation at a declaration frame**: its term, with no metavariable. -/
def includeObs {W : Type} (target : W → MetaArity S) (v : Ground S) : Observation S target :=
  ⟨v.1, v.2.1, Rigid.includeTerm target v.2.2⟩

/-- **Every assignment fixes a ground observation.** -/
theorem instantiate_includeObs {V W : Type} {source : V → MetaArity S} {target : W → MetaArity S}
    (assignment : Assignment source target) (v : Ground S) :
    instantiateObservation assignment (includeObs source v) = includeObs target v := by
  obtain ⟨Γ, s, t⟩ := v
  simp only [includeObs, instantiateObservation, Rigid.instantiate_include]

theorem includeObs_injective {W : Type} (target : W → MetaArity S) :
    Function.Injective (includeObs (S := S) target) := by
  rintro ⟨Γ, s, t⟩ ⟨Γ', s', t'⟩ same
  simp only [includeObs] at same
  obtain ⟨rfl, inner⟩ := Sigma.mk.inj same
  obtain ⟨rfl, inner'⟩ := Sigma.mk.inj (eq_of_heq inner)
  have terms := congrArg strip (eq_of_heq inner')
  rw [strip_include, strip_include] at terms
  cases Option.some.inj terms
  rfl

theorem lowerObs_some {t : Observation S arity} {p : Pattern (RawHead S) Name} (lowered : lowerObs t = some p) :
    ∃ tree, lowerPat t.2.2 = some tree ∧ p = ⟨0, .node (.inr (t.1, t.2.1)) (.cons t.1.length tree .nil)⟩ := by
  obtain ⟨tree, inner, same⟩ := Option.map_eq_some_iff.mp lowered
  exact ⟨tree, inner, same.symm⟩

theorem inputCheck_lowerObs {t : Observation S arity} {p : Pattern (RawHead S) Name} {tree}
    (shape : p = ⟨0, .node (.inr (t.1, t.2.1)) (.cons t.1.length tree .nil)⟩) :
    p.inputCheck = (occurrences tree).all Occurrence.inputCheck := by
  subst shape
  simp [Pattern.inputCheck, occurrences, fieldOccurrences]

/-- **Ground instantiation at an observation**: a patched assignment instantiates it to its ground
instance. -/
theorem patch_obs {W : Type} {target : W → MetaArity S} (h : Assignment arity target) (g : GroundAssignment arity)
    {t : Observation S arity} {w : Term S t.1 t.2.1} (found : ginst g t.2.2 = some w) :
    instantiateObservation (patch h g) t = includeObs target ⟨t.1, t.2.1, w⟩ := by
  obtain ⟨Γ, s, term⟩ := t
  simp only [instantiateObservation, includeObs, ginst_patch h g term w found]

/-- **Readback at an observation**, from a solution at a declaration frame. -/
theorem readback_obs_intrinsic {W : Type} {target : W → MetaArity S} (h : Assignment arity target)
    {t : Observation S arity} {p : Pattern (RawHead S) Name} (lowered : lowerObs t = some p) {v : Ground S}
    (solved : instantiateObservation h t = includeObs target v) :
    ∃ w, ginst (fun n => strip (h n)) t.2.2 = some w ∧ v = ⟨t.1, t.2.1, w⟩ := by
  obtain ⟨tree, inner, _⟩ := lowerObs_some lowered
  obtain ⟨Γ, s, term⟩ := t
  obtain ⟨Γ', s', w'⟩ := v
  simp only [instantiateObservation, includeObs] at solved
  obtain ⟨rfl, rest⟩ := Sigma.mk.inj solved
  obtain ⟨rfl, terms⟩ := Sigma.mk.inj (eq_of_heq rest)
  exact ⟨w', readback_intrinsic h term tree w' inner (eq_of_heq terms), rfl⟩

/-- **Uniqueness at an observation in the checked fragment.** -/
theorem unique_obs {W : Type} {target : W → MetaArity S} (h₁ h₂ : Assignment arity target)
    {t : Observation S arity} {p : Pattern (RawHead S) Name} (lowered : lowerObs t = some p)
    (checked : p.inputCheck = true)
    (same : instantiateObservation h₁ t = instantiateObservation h₂ t) : ∀ n ∈ support t.2.2, h₁ n = h₂ n := by
  obtain ⟨tree, inner, shape⟩ := lowerObs_some lowered
  rw [inputCheck_lowerObs shape] at checked
  obtain ⟨Γ, s, term⟩ := t
  simp only [instantiateObservation] at same
  obtain ⟨_, rest⟩ := Sigma.mk.inj same
  obtain ⟨_, terms⟩ := Sigma.mk.inj (eq_of_heq rest)
  exact instantiate_unique h₁ h₂ term tree inner checked (eq_of_heq terms)

section Patterns

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name]

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] in
/-- **Lowering commutes with ground instantiation, at an observation.** -/
theorem lowerObs_inst (g : GroundAssignment arity) {t : Observation S arity} {p : Pattern (RawHead S) Name}
    (lowered : lowerObs t = some p) {w : Term S t.1 t.2.1} (found : ginst g t.2.2 = some w) :
    p.inst (lowerAssign g) = some (groundTree ⟨t.1, t.2.1, w⟩) := by
  obtain ⟨tree, inner, rfl⟩ := lowerObs_some lowered
  apply (Pattern.inst_iff _ _ _).mpr
  refine ⟨?_, groundTree_closed _⟩
  simp only [TreePat.inst, TreePatFields.inst, lowerPat_inst g t.2.2 tree w inner found, Option.map_some]
  rfl

omit [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] in
/-- **Readback at an observation**, from a solution of the machine. -/
theorem lowerObs_readback (σ : Subst Name (Raw S)) {t : Observation S arity} {p : Pattern (RawHead S) Name}
    (lowered : lowerObs t = some p) (checked : p.inputCheck = true) {v : Ground S}
    (solved : p.inst σ = some (groundTree v)) :
    ∃ w, ginst (readAssign σ) t.2.2 = some w ∧ v = ⟨t.1, t.2.1, w⟩ := by
  obtain ⟨tree, inner, shape⟩ := lowerObs_some lowered
  rw [inputCheck_lowerObs shape] at checked
  subst shape
  obtain ⟨raw, _⟩ := (Pattern.inst_iff _ _ _).mp solved
  obtain ⟨Γ, s, term⟩ := t
  obtain ⟨Γ', s', w'⟩ := v
  simp only [TreePat.inst, TreePatFields.inst] at raw
  cases it : tree.inst (Pattern.atOccurrence σ) with
  | none => simp [it] at raw
  | some x =>
      simp only [it, Option.map_some, Option.some.injEq, groundTree] at raw
      obtain ⟨heads, fields⟩ := SignatureIndexedABT.Term.node.inj raw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heads)
      obtain ⟨_, terms, _⟩ := SignatureIndexedABT.Fields.cons.inj fields
      subst terms
      exact ⟨w', readback σ term tree w' inner checked it, rfl⟩

/-- **The names of an observation's pattern are its metavariables.** -/
theorem lowerObs_vars {t : Observation S arity} {p : Pattern (RawHead S) Name} (lowered : lowerObs t = some p)
    (n : Name) : n ∈ p.vars ↔ n ∈ support t.2.2 := by
  obtain ⟨tree, inner, rfl⟩ := lowerObs_some lowered
  rw [← lowerPat_names t.2.2 tree inner n]
  simp only [Pattern.vars, TreePat.vars, TreePatFields.vars, Finset.union_empty, Finset.mem_image]
  constructor
  · rintro ⟨o, member, same⟩
    exact ⟨o, (mem_occurrences tree o).mpr member, same⟩
  · rintro ⟨o, member, same⟩
    exact ⟨o, (mem_occurrences tree o).mp member, same⟩

end Patterns

end Mettapedia.Machines.TIsa.Derivation.ContextualLowering
