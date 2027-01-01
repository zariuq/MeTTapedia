module

public import Mettapedia.Languages.Lean.Spec.Check
public import Mettapedia.Languages.Lean.Spec.BodySearch
public import Mettapedia.Languages.Lean.Spec.Invariants

/-!
# Checking a declaration

The kernel receives declarations one at a time: an axiom, a definition, a theorem, an opaque
constant, the quotient, a block of inductive types, or a block of mutual `partial` or `unsafe`
definitions (`Check.Decl`). `checkDecl` decides, incompletely, the judgments and side conditions
under which the specification admits one in `(E, eqs)`, except one about an inductive block: that
the parameters are written in the type of its first type former, `Decl.parametersB`, which reads
the declaration alone. Together they give the step
`TypedDeclStep ext pg policy (E, eqs) (d.env E, d.eqs eqs)` (`checkDecl_sound`). `checkDecls` tests
both for a list of declarations, each in the environment its predecessors built, and
`checkDecls_sound` gives the sequence (`TypedEnvExt`). That environment is kept as its records, the
newest first (`envOf`), read through `nameEqB`, so lookups compute in the kernel as in compiled
code.

Lean's environment does not record which of the kernel's two routes admitted a `partial` or
`unsafe` definition: received alone, a definition that is not `unsafe` has its value checked at
`safe` before it is declared (`add_definition`); received in a block of mutual definitions, its
value is checked at the block's safety with the whole block declared (`add_mutual`). Both leave
records whose `all` names the block, a definition received alone being a block of one. Such a
definition is therefore read as the block its `all` names (`Decl.mutualDecl`) and checked as a
block. This refuses no definition the other route admits, since a value typed at `safe` before
the block is declared is typed at every safety after (`TypedDefEq.inBlock`); and every admission
of a block is the specification's `addMutual` step.

Every side condition of `TypedDeclStep` is decided, names through `nameEqB` and records through
`ConstInfo.eqB`, so the decision computes in the kernel: a name is fresh and not the quotient's,
the axiom policy allows the declaration, an axiom of the standard three has its canonical
statement over the installed `Eq`, `Iff`, `Nonempty` and quotient (`stdCanonicalB`), and universe
parameters are in scope. The judgments are the checker's: a type's sort is synthesized and
brought to a sort (`sortChecked`), and a value is checked at its type (`check`). A block is
checked by `checkB`.
-/

open Lean (DefinitionSafety QuotKind)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace Check

open NatLitArith (NatOp)

/-! ## 1. Declarations -/

/-- A declaration as the kernel receives it. -/
inductive Decl where
  | axiomDecl (name : Name) (uvars : Nat) (type : Expr) (isUnsafe : Bool)
  | defnDecl (name : Name) (uvars : Nat) (type value : Expr) (safety : DefinitionSafety)
  | thmDecl (name : Name) (uvars : Nat) (type value : Expr)
  | opaqueDecl (name : Name) (uvars : Nat) (type value : Expr) (isUnsafe : Bool)
  | quotDecl
  | inductDecl (isUnsafe : Bool) (decl : InductDecl)
  /-- A block of mutual `partial` or `unsafe` definitions: the names, types and values. -/
  | mutualDecl (uvars : Nat) (safety : DefinitionSafety) (defs : List (Name × Expr × Expr))

/-- The records of a block of mutual definitions. -/
def mutualRecords (U : Nat) (s : DefinitionSafety) (defs : List (Name × Expr × Expr)) :
    List ConstInfo :=
  defs.map fun d => .defnInfo d.1 U d.2.1 d.2.2 s

namespace Decl

/-- The environment after the declaration. -/
def env : Decl → Env → Env
  | .axiomDecl nm U ty u, E => E.extend (.axiomInfo nm U ty u)
  | .defnDecl nm U ty v s, E => E.extend (.defnInfo nm U ty v s)
  | .thmDecl nm U ty v, E => E.extend (.thmInfo nm U ty v)
  | .opaqueDecl nm U ty v u, E => E.extend (.opaqueInfo nm U ty v u)
  | .quotDecl, E => E.addQuot
  | .inductDecl u d, E => (Block.blockInfos d u).foldl Env.extend E
  | .mutualDecl U s defs, E => (mutualRecords U s defs).foldl Env.extend E

/-- The equations after the declaration. -/
def eqs : Decl → (Equation → Prop) → Equation → Prop
  | .axiomDecl .., eqs | .defnDecl .., eqs | .thmDecl .., eqs | .opaqueDecl .., eqs
  | .mutualDecl .., eqs => eqs
  | .quotDecl, eqs => fun df => eqs df ∨ df = quotEqn
  | .inductDecl u d, eqs => fun df => eqs df ∨ df ∈ Block.blockEqns d u

/-- The equations the declaration installs. -/
def eqns : Decl → List Equation
  | .axiomDecl .. | .defnDecl .. | .thmDecl .. | .opaqueDecl .. | .mutualDecl .. => []
  | .quotDecl => [quotEqn]
  | .inductDecl u d => Block.blockEqns d u

/-- The records the declaration adds. -/
def infos : Decl → List ConstInfo
  | .axiomDecl nm U ty u => [.axiomInfo nm U ty u]
  | .defnDecl nm U ty v s => [.defnInfo nm U ty v s]
  | .thmDecl nm U ty v => [.thmInfo nm U ty v]
  | .opaqueDecl nm U ty v u => [.opaqueInfo nm U ty v u]
  | .quotDecl => quotInfos
  | .inductDecl u d => Block.blockInfos d u
  | .mutualDecl U s defs => mutualRecords U s defs

/-- Whether the declaration is the quotient's. -/
def isQuot : Decl → Bool
  | .quotDecl => true
  | _ => false

theorem eqns_sound {eqs : Equation → Prop} {eqL : List Equation} (hL : ∀ df ∈ eqL, eqs df) :
    ∀ (d : Decl), ∀ df ∈ eqL ++ d.eqns, d.eqs eqs df
  | .axiomDecl .., df, h | .defnDecl .., df, h | .thmDecl .., df, h | .opaqueDecl .., df, h
  | .mutualDecl .., df, h => by
    simp only [eqns, List.append_nil] at h; exact hL df h
  | .quotDecl, df, h => by
    rcases List.mem_append.mp h with h | h
    · exact .inl (hL df h)
    · exact .inr (List.mem_singleton.mp h)
  | .inductDecl _ d, df, h => by
    rcases List.mem_append.mp h with h | h
    · exact .inl (hL df h)
    · exact .inr h

end Decl

/-- The environment of the records `rcis`, the newest first, read through `nameEqB`: the form in
which both the kernel and compiled code compute lookups. -/
def envOf (rcis : List ConstInfo) (q : Bool) : Env :=
  ⟨fun n => rcis.find? fun ci => nameEqB ci.name n, q⟩

/-- `Env.extend`, the name compared through `nameEqB`, so that the kernel computes it. -/
def extendN (E : Env) (ci : ConstInfo) : Env :=
  { E with lookup := fun n => if nameEqB n ci.name then some ci else E.lookup n }

theorem extendN_eq : extendN = Env.extend := by
  funext E ci
  show ({ E with lookup := _ } : Env) = { E with lookup := _ }
  congr 1; funext n
  by_cases h : n = ci.name
  · rw [ite_eq_left (nameEqB_iff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (nameEqB_iff.mp h')), ite_eq_right h]

theorem ofInfos_eq_envOf (cis : List ConstInfo) : Env.ofInfos cis = envOf cis.reverse false := rfl

theorem foldl_extend_envOf (cis rcis : List ConstInfo) (q : Bool) :
    cis.foldl Env.extend (envOf rcis q) = envOf (cis.reverse ++ rcis) q := by
  have h1 : (cis.foldl Env.extend (envOf rcis q)).lookup = (envOf (cis.reverse ++ rcis) q).lookup :=
    funext fun n => by
      rw [Env.lookup_foldl_extend_find]
      show _ = (cis.reverse ++ rcis).find? fun ci => nameEqB ci.name n
      rw [List.find?_append]; rfl
  have h2 : (cis.foldl Env.extend (envOf rcis q)).quotInit = q := by
    rw [Env.quotInit_foldl_extend]; rfl
  calc cis.foldl Env.extend (envOf rcis q)
      = ⟨(cis.foldl Env.extend (envOf rcis q)).lookup,
          (cis.foldl Env.extend (envOf rcis q)).quotInit⟩ := rfl
    _ = envOf (cis.reverse ++ rcis) q := by rw [h1, h2]; rfl

/-- A declaration adds its records, the newest first. -/
theorem Decl.env_envOf (rcis : List ConstInfo) (q : Bool) :
    ∀ d : Decl, d.env (envOf rcis q) = envOf (d.infos.reverse ++ rcis) (q || d.isQuot)
  | .axiomDecl .. | .defnDecl .. | .thmDecl .. | .opaqueDecl .. => by
    show _ = envOf _ (q || false)
    rw [Bool.or_false]; exact foldl_extend_envOf [_] rcis q
  | .quotDecl => by
    show { quotInfos.foldl Env.extend (envOf rcis q) with quotInit := true } = envOf _ (q || true)
    rw [Bool.or_true, foldl_extend_envOf]; rfl
  | .inductDecl u d => by
    show _ = envOf _ (q || false)
    rw [Bool.or_false]; exact foldl_extend_envOf _ rcis q
  | .mutualDecl .. => by
    show _ = envOf _ (q || false)
    rw [Bool.or_false]; exact foldl_extend_envOf _ rcis q

/-! ## 2. Side conditions, decided -/

theorem beq_eq_nameEqB (a b : Name) : (a == b) = nameEqB a b :=
  Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, nameEqB_iff])

/-- The quotient's names, through `nameEqB`. -/
def quotNameB (n : Name) : Bool :=
  nameEqB n quotName || nameEqB n quotMkName || nameEqB n quotLiftName || nameEqB n quotIndName

theorem isQuotFamily_eq (n : Name) : isQuotFamily n = quotNameB n := by
  simp only [isQuotFamily, quotNameB, beq_eq_nameEqB]

/-- Equality of lists of names. -/
def namesEqB : List Name → List Name → Bool
  | [], [] => true
  | a :: as, b :: bs => nameEqB a b && namesEqB as bs
  | _, _ => false

theorem namesEqB_iff : ∀ {as bs : List Name}, namesEqB as bs = true ↔ as = bs
  | [], [] => by simp [namesEqB]
  | a :: as, b :: bs => by simp [namesEqB, nameEqB_iff, namesEqB_iff (as := as) (bs := bs)]
  | [], _ :: _ | _ :: _, [] => by simp [namesEqB]

/-- Equality of definition safeties. -/
def safetyEqB : DefinitionSafety → DefinitionSafety → Bool
  | .unsafe, .unsafe | .safe, .safe | .partial, .partial => true
  | _, _ => false

theorem safetyEqB_iff : ∀ {a b : DefinitionSafety}, safetyEqB a b = true ↔ a = b := by
  intro a b; cases a <;> cases b <;> simp [safetyEqB]

/-- Equality of quotient kinds. -/
def quotKindEqB : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
  | _, _ => false

theorem quotKindEqB_iff : ∀ {a b : QuotKind}, quotKindEqB a b = true ↔ a = b := by
  intro a b; cases a <;> cases b <;> simp [quotKindEqB]

/-- Equality of computation rules. -/
def rulesEqB : List RecRule → List RecRule → Bool
  | [], [] => true
  | r :: rs, r' :: rs' =>
    nameEqB r.ctor r'.ctor && r.nfields == r'.nfields && r.rhs.eqB r'.rhs && rulesEqB rs rs'
  | _, _ => false

theorem rulesEqB_iff : ∀ {rs rs' : List RecRule}, rulesEqB rs rs' = true ↔ rs = rs'
  | [], [] => by simp [rulesEqB]
  | ⟨c, n, e⟩ :: rs, ⟨c', n', e'⟩ :: rs' => by
    simp [rulesEqB, nameEqB_iff, Expr.eqB_iff, rulesEqB_iff (rs := rs) (rs' := rs'), and_assoc]
  | [], _ :: _ | _ :: _, [] => by simp [rulesEqB]

/-- Equality of records. -/
def ConstInfo.eqB : ConstInfo → ConstInfo → Bool
  | .axiomInfo n u t b, .axiomInfo n' u' t' b' =>
    nameEqB n n' && u == u' && t.eqB t' && b == b'
  | .defnInfo n u t v s, .defnInfo n' u' t' v' s' =>
    nameEqB n n' && u == u' && t.eqB t' && v.eqB v' && safetyEqB s s'
  | .thmInfo n u t v, .thmInfo n' u' t' v' => nameEqB n n' && u == u' && t.eqB t' && v.eqB v'
  | .opaqueInfo n u t v b, .opaqueInfo n' u' t' v' b' =>
    nameEqB n n' && u == u' && t.eqB t' && v.eqB v' && b == b'
  | .quotInfo n u t k, .quotInfo n' u' t' k' =>
    nameEqB n n' && u == u' && t.eqB t' && quotKindEqB k k'
  | .inductInfo n u t p i m all cs r f b, .inductInfo n' u' t' p' i' m' all' cs' r' f' b' =>
    nameEqB n n' && u == u' && t.eqB t' && p == p' && i == i' && m == m' && namesEqB all all' &&
      namesEqB cs cs' && r == r' && f == f' && b == b'
  | .ctorInfo n u t ind c p f b, .ctorInfo n' u' t' ind' c' p' f' b' =>
    nameEqB n n' && u == u' && t.eqB t' && nameEqB ind ind' && c == c' && p == p' && f == f' &&
      b == b'
  | .recInfo n u t all p i m mi rs k b, .recInfo n' u' t' all' p' i' m' mi' rs' k' b' =>
    nameEqB n n' && u == u' && t.eqB t' && namesEqB all all' && p == p' && i == i' && m == m' &&
      mi == mi' && rulesEqB rs rs' && k == k' && b == b'
  | _, _ => false

theorem ConstInfo.eqB_iff {a b : ConstInfo} : ConstInfo.eqB a b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [ConstInfo.eqB, nameEqB_iff, Expr.eqB_iff, namesEqB_iff, safetyEqB_iff, quotKindEqB_iff,
      rulesEqB_iff, and_assoc]

/-- A lookup that found exactly the record `ci`. -/
def foundB (o : Option ConstInfo) (ci : ConstInfo) : Bool :=
  match o with
  | some c => ConstInfo.eqB c ci
  | none => false

theorem found_of_foundB {o : Option ConstInfo} {ci : ConstInfo} (h : foundB o ci = true) :
    o = some ci := by
  cases o with
  | some c => exact congrArg some (ConstInfo.eqB_iff.mp h)
  | none => cases h

/-- `Eq` as the kernel checks it before installing the quotient (`EqInstalled`), decided. -/
def eqInstalledB (E : Env) : Bool :=
  match E.lookup eqName with
  | some (.inductInfo n u t _ _ _ _ [c] _ _ _) =>
    nameEqB n eqName && u == 1 && t.eqB canonicalEqType &&
      match E.lookup c with
      | some ci => decide (0 < ci.uvars) && ci.type.eqB canonicalEqReflType
      | none => false
  | _ => false

theorem eqInstalled_of_B {E : Env} (h : eqInstalledB E = true) : EqInstalled E := by
  unfold eqInstalledB at h
  split at h
  · next n u t nP nI nN all c isRec isRefl isUnsafe hE =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hn, rfl⟩, ht⟩, h⟩ := h
    rw [nameEqB_iff.mp hn, Expr.eqB_iff.mp ht] at hE
    split at h
    · next ci hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨nP, nI, nN, all, c, isRec, isRefl, isUnsafe, hE, ci, hc, h.1, Expr.eqB_iff.mp h.2⟩
    · cases h
  · cases h

/-- `Iff` and `Iff.intro` as Lean's Prelude declares them (`IffInstalled`), decided. -/
def iffInstalledB (E : Env) : Bool :=
  foundB (E.lookup iffName) (.inductInfo iffName 0 canonicalIffType 2 0 0 [iffName]
    [iffIntroName] false false false) &&
  foundB (E.lookup iffIntroName) (.ctorInfo iffIntroName 0 canonicalIffIntroType iffName 0 2 2
    false)

theorem iffInstalled_of_B {E : Env} (h : iffInstalledB E = true) : IffInstalled E := by
  simp only [iffInstalledB, Bool.and_eq_true] at h
  exact ⟨found_of_foundB h.1, found_of_foundB h.2⟩

/-- `Nonempty` and `Nonempty.intro` as Lean's Prelude declares them (`NonemptyInstalled`),
decided. -/
def nonemptyInstalledB (E : Env) : Bool :=
  foundB (E.lookup nonemptyName) (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
    [nonemptyName] [nonemptyIntroName] false false false) &&
  foundB (E.lookup nonemptyIntroName) (.ctorInfo nonemptyIntroName 1 canonicalNonemptyIntroType
    nonemptyName 0 1 1 false)

theorem nonemptyInstalled_of_B {E : Env} (h : nonemptyInstalledB E = true) :
    NonemptyInstalled E := by
  simp only [nonemptyInstalledB, Bool.and_eq_true] at h
  exact ⟨found_of_foundB h.1, found_of_foundB h.2⟩

/-- The quotient installed (`QuotInstalled`), decided. -/
def quotInstalledB (E : Env) : Bool :=
  E.quotInit && eqInstalledB E && quotInfos.all fun ci => foundB (E.lookup ci.name) ci

theorem quotInstalled_of_B {E : Env} (h : quotInstalledB E = true) : QuotInstalled E := by
  simp only [quotInstalledB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1, eqInstalled_of_B h.1.2, fun ci hci => found_of_foundB (h.2 ci hci)⟩

/-- The standard axioms with their canonical statements (`StdAxiomCanonical`), decided. -/
def stdCanonicalB (E : Env) (nm : Name) (U : Nat) (ty : Expr) : Bool :=
  (!nameEqB nm propextName ||
    (U == 0 && ty.eqB canonicalPropextType && eqInstalledB E && iffInstalledB E)) &&
  (!nameEqB nm choiceName || (U == 1 && ty.eqB canonicalChoiceType && nonemptyInstalledB E)) &&
  (!nameEqB nm quotSoundName || (U == 1 && ty.eqB canonicalQuotSoundType && quotInstalledB E))

theorem stdCanonical_of_B {E : Env} {nm : Name} {U : Nat} {ty : Expr}
    (h : stdCanonicalB E nm U ty = true) : StdAxiomCanonical E nm U ty := by
  simp only [stdCanonicalB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · rcases h₁ with h₁ | ⟨⟨⟨hU, ht⟩, he⟩, hi⟩
    · rw [hn, nameEqB_iff.mpr rfl] at h₁; cases h₁
    · exact ⟨hU, Expr.eqB_iff.mp ht, eqInstalled_of_B he, iffInstalled_of_B hi⟩
  · rcases h₂ with h₂ | ⟨⟨hU, ht⟩, hne⟩
    · rw [hn, nameEqB_iff.mpr rfl] at h₂; cases h₂
    · exact ⟨hU, Expr.eqB_iff.mp ht, nonemptyInstalled_of_B hne⟩
  · rcases h₃ with h₃ | ⟨⟨hU, ht⟩, hq⟩
    · rw [hn, nameEqB_iff.mpr rfl] at h₃; cases h₃
    · exact ⟨hU, Expr.eqB_iff.mp ht, quotInstalled_of_B hq⟩

/-- The axiom policy allows the axiom (`axiomAllowed`), decided. -/
def axiomAllowedB (policy : AxiomPolicy) (nm : Name) (isUnsafe : Bool) : Bool :=
  !quotNameB nm && (!isUnsafe || policy.allowUnsafe) &&
    match policy.allowedAxioms with
    | none => true
    | some wl => wl.any (nameEqB nm)

theorem axiomAllowed_of_B {policy : AxiomPolicy} {nm : Name} {isUnsafe : Bool}
    (h : axiomAllowedB policy nm isUnsafe = true) : axiomAllowed policy nm isUnsafe := by
  unfold axiomAllowedB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨hq, hu⟩, hw⟩ := h
  refine ⟨(isQuotFamily_eq nm).trans hq, fun h => ?_, ?_⟩
  · rcases hu with hu | hu
    · rw [h] at hu; cases hu
    · exact hu
  · split at hw
    · next hn => simp only [hn]
    · next wl hwl =>
      rw [hwl]
      obtain ⟨n, hn, he⟩ := List.any_eq_true.mp hw
      exact nameEqB_iff.mp he ▸ hn

/-- The policy allows a definition of this safety. -/
def safetyAllowedB (policy : AxiomPolicy) : DefinitionSafety → Bool
  | .unsafe => policy.allowUnsafe
  | .partial => policy.allowPartial
  | .safe => true

theorem safetyAllowed_of_B {policy : AxiomPolicy} {s : DefinitionSafety}
    (h : safetyAllowedB policy s = true) :
    (s = .unsafe → policy.allowUnsafe = true) ∧ (s = .partial → policy.allowPartial = true) := by
  cases s
  · exact ⟨fun _ => h, fun h' => (nomatch h')⟩
  · exact ⟨fun h' => (nomatch h'), fun h' => (nomatch h')⟩
  · exact ⟨fun h' => (nomatch h'), fun _ => h⟩

/-! ## 3. The check -/

/-- The search for the sort of a closed type: the type is synthesized at a type that is brought
to a sort. -/
def sortRes (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (fuel : Nat) (ty : Expr) :
    Res VLevel :=
  (run ext pg E eqL arithL U safety fuel (.synth [] ty ty)).bind fun S =>
    toSort (run ext pg E eqL arithL U safety fuel) [] S

/-- The sort of a closed type, by the checker: the result of its search (`sortRes`). -/
def sortChecked (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (fuel : Nat) (ty : Expr) :
    Option VLevel :=
  (sortRes ext pg E eqL arithL U safety fuel ty).toOption

/-- `U`'s universe parameters bound the term's (`LevelWF`), decided. -/
def levelWFB (U : Nat) (e : Expr) : Bool := decide (e.LevelWF U)

/-- **A declaration checked**: its names are fresh, not the quotient's and distinct, the policy
allows it, its universe parameters are in scope, its type has a sort and its value has its type,
by the checker. An `unsafe` definition is checked at `unsafe`, its closed value in the environment
extended by the definition itself; every other definition, and an opaque constant, at `safe`. A
block of mutual definitions, `partial` or `unsafe`, is checked at its safety: the types in the
environment, the closed values in the environment extended by the whole block. -/
def checkDecl (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (E : Env)
    (eqL : List Equation) (arithL : List NatOp) (fuel : Nat) : Decl → Bool
  | .axiomDecl nm U ty u =>
    (E.lookup nm).isNone && axiomAllowedB policy nm u &&
      (policy.allowedAxioms.isNone || stdCanonicalB E nm U ty) && levelWFB U ty &&
      (sortChecked ext pg E eqL arithL U (if u then .unsafe else .safe) fuel ty).isSome
  | .defnDecl nm U ty v s =>
    (E.lookup nm).isNone && !quotNameB nm && safetyAllowedB policy s && levelWFB U ty &&
      levelWFB U v &&
      (if s = .unsafe then
        decide (v.ClosedN 0) && (sortChecked ext pg E eqL arithL U .unsafe fuel ty).isSome &&
          check ext pg (extendN E (.defnInfo nm U ty v .unsafe)) eqL arithL U .unsafe fuel [] v v
            ty
      else
        (sortChecked ext pg E eqL arithL U .safe fuel ty).isSome &&
          check ext pg E eqL arithL U .safe fuel [] v v ty)
  | .thmDecl nm U ty v =>
    (E.lookup nm).isNone && !quotNameB nm && levelWFB U ty && levelWFB U v &&
      (match sortChecked ext pg E eqL arithL U .safe fuel ty with
        | some u => decide (u ≈ .zero)
        | none => false) &&
      check ext pg E eqL arithL U .safe fuel [] v v ty
  | .opaqueDecl nm U ty v u =>
    (E.lookup nm).isNone && !quotNameB nm && (!u || policy.allowUnsafe) && levelWFB U ty &&
      (sortChecked ext pg E eqL arithL U .safe fuel ty).isSome &&
      check ext pg E eqL arithL U .safe fuel [] v v ty
  | .quotDecl =>
    !E.quotInit && eqInstalledB E && quotInfos.all fun ci => (E.lookup ci.name).isNone
  | .inductDecl u d =>
    (!u || policy.allowUnsafe) &&
      (Block.blockInfos d u).all (fun ci => !quotNameB ci.name && (E.lookup ci.name).isNone) &&
      namesNodupB ((Block.blockInfos d u).map ConstInfo.name) &&
      checkB ext pg E ((Block.typeInfos d u).foldl extendN E) eqL
        (if u then .unsafe else .safe) fuel d
  | .mutualDecl U s defs =>
    !defs.isEmpty && decide (s ≠ .safe) && safetyAllowedB policy s &&
      defs.all (fun d => !quotNameB d.1 && (E.lookup d.1).isNone && levelWFB U d.2.1 &&
        levelWFB U d.2.2 && decide (d.2.2.ClosedN 0) &&
        (sortChecked ext pg E eqL arithL U s fuel d.2.1).isSome) &&
      namesNodupB (defs.map (·.1)) &&
      defs.all fun d =>
        check ext pg ((mutualRecords U s defs).foldl extendN E) eqL arithL U s fuel [] d.2.2 d.2.2
          d.2.1

/-- The parameters of an inductive block are written in the type of its first type former
(`Block.parametersB`). Nothing is asked of the other declarations. -/
def Decl.parametersB : Decl → Bool
  | .inductDecl _ d => Block.parametersB d
  | _ => true

/-- Check a list of declarations in order, each in the environment its predecessors built (the
records `rcis`, the newest first, and the quotient flag `q`), without arithmetic: a declaration
checked, and the parameters of an inductive block written in its first type. -/
def checkDecls (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (fuel : Nat) :
    List ConstInfo → Bool → List Equation → List Decl → Bool
  | _, _, _, [] => true
  | rcis, q, eqL, d :: ds =>
    (checkDecl ext pg policy (envOf rcis q) eqL [] fuel d && d.parametersB) &&
      checkDecls ext pg policy fuel (d.infos.reverse ++ rcis) (q || d.isQuot) (eqL ++ d.eqns) ds

/-- The environment and equations a list of declarations builds. -/
def Decl.envs : List Decl → Env × (Equation → Prop) → Env × (Equation → Prop)
  | [], st => st
  | d :: ds, st => Decl.envs ds (d.env st.1, d.eqs st.2)

/-! ## 4. Soundness -/

section Soundness

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
  {eqL : List Equation} {arithL : List NatOp}

theorem sortChecked_sound {U : Nat} {safety : DefinitionSafety} {fuel : Nat} {ty : Expr}
    {u : VLevel} (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety)
    (h : sortChecked ext pg E eqL arithL U safety fuel ty = some u) :
    TypedHasType ext pg E eqs U safety [] ty (.sort u) := by
  unfold sortChecked sortRes at h
  obtain ⟨S, hS, h⟩ := Res.bind_eq_ok (Res.toOption_eq_some h)
  exact toSort_sound (run_sound hL hA fuel) h _ _ (run_sound hL hA fuel _ _ hS)

/-- **The search for a sort answered with fuel to spare is answered alike at every larger fuel.** -/
theorem sortRes_mono {U : Nat} {safety : DefinitionSafety} {fuel fuel' : Nat} {ty : Expr}
    (hle : fuel ≤ fuel') (h : sortRes ext pg E eqL arithL U safety fuel ty ≠ .out) :
    sortRes ext pg E eqL arithL U safety fuel' ty =
      sortRes ext pg E eqL arithL U safety fuel ty := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (Res.bind_le (run_le fuel k _) fun _ => toSort_le (run_le fuel k)).eq h

theorem levelWF_of_B {U : Nat} {e : Expr} (h : levelWFB U e = true) : e.LevelWF U :=
  of_decide_eq_true h

/-- **A checked declaration is admitted**, an inductive block when its parameters are written in the
type of its first type former. -/
theorem checkDecl_sound {policy : AxiomPolicy} {fuel : Nat} (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ U s, ∀ op ∈ arithL, op.Family ext pg E eqs U s) {d : Decl}
    (h : checkDecl ext pg policy E eqL arithL fuel d = true) (written : d.parametersB = true) :
    TypedDeclStep ext pg policy (E, eqs) (d.env E, d.eqs eqs) := by
  cases d with
  | axiomDecl nm U ty u =>
    simp only [checkDecl, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true,
      Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨hf, hpol⟩, hstd⟩, hwf⟩, v, hv⟩ := h
    refine .addAxiom nm U ty u v hf (axiomAllowed_of_B hpol) (fun hs => ?_) (levelWF_of_B hwf)
      (sortChecked_sound hL (hA _ _) hv)
    rcases hstd with hn | hc
    · rw [hn] at hs; cases hs
    · exact stdCanonical_of_B hc
  | defnDecl nm U ty v s =>
    simp only [checkDecl, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hf, hq⟩, hpol⟩, hwT⟩, hwV⟩, hb⟩ := h
    have hpol' := safetyAllowed_of_B hpol
    split at hb
    · next hs =>
      subst hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hb
      obtain ⟨⟨hc, w, hw⟩, hv⟩ := hb
      rw [extendN_eq] at hv
      have hle := Env.LE.extend (ci := .defnInfo nm U ty v .unsafe) hf
      exact .addUnsafeDef nm U ty v w hf ((isQuotFamily_eq nm).trans hq) (hpol'.1 rfl)
        (levelWF_of_B hwT) (levelWF_of_B hwV) hc (sortChecked_sound hL (hA _ _) hw)
        (BodySearch.checked hL (fun op hop Γ m n => (hA _ _ op hop Γ m n).envMono hle.lookup
          (fun _ h => h)) hv)
    · next hs =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hb
      obtain ⟨⟨w, hw⟩, hv⟩ := hb
      exact .addDef nm U ty v s w hf ((isQuotFamily_eq nm).trans hq) hs hpol'.2
        (levelWF_of_B hwT) (levelWF_of_B hwV) (sortChecked_sound hL (hA _ _) hw)
        (check_sound hL (hA _ _) hv)
  | thmDecl nm U ty v =>
    simp only [checkDecl, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hf, hq⟩, hwT⟩, hwV⟩, hs⟩, hv⟩ := h
    split at hs
    · next w hw =>
      exact .addThm nm U ty v w hf ((isQuotFamily_eq nm).trans hq) (levelWF_of_B hwT)
        (levelWF_of_B hwV) (sortChecked_sound hL (hA _ _) hw) (of_decide_eq_true hs)
        (check_sound hL (hA _ _) hv)
    · cases hs
  | opaqueDecl nm U ty v u =>
    simp only [checkDecl, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
      Bool.or_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨⟨hf, hq⟩, hu⟩, hwT⟩, w, hw⟩, hv⟩ := h
    refine .addOpaque nm U ty v u w hf ((isQuotFamily_eq nm).trans hq) (fun h' => ?_)
      (levelWF_of_B hwT) (sortChecked_sound hL (hA _ _) hw) (check_sound hL (hA _ _) hv)
    rcases hu with hu | hu
    · rw [h'] at hu; cases hu
    · exact hu
  | quotDecl =>
    simp only [checkDecl, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨hi, he⟩, hf⟩ := h
    exact .addQuot hi (eqInstalled_of_B he) hf
  | inductDecl u d =>
    simp only [checkDecl, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none, Bool.or_eq_true] at h
    obtain ⟨⟨⟨hu, hn⟩, hnd⟩, hb⟩ := h
    rw [extendN_eq] at hb
    refine admit_of_checkB hL hb written (fun h' => ?_) (fun ci hci => (isQuotFamily_eq _).trans
      (hn ci hci).1) (fun ci hci => (hn ci hci).2) (nodup_of_namesNodupB hnd)
    rcases hu with hu | hu
    · rw [h'] at hu; cases hu
    · exact hu
  | mutualDecl U s defs =>
    simp only [checkDecl, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hne, hs⟩, hpol⟩, hm⟩, hnd⟩, hv⟩ := h
    -- each member's level is the sort the checker found for its type
    let defs' : List MutualDef := defs.map fun d =>
      ⟨d.1, d.2.1, d.2.2, (sortChecked ext pg E eqL arithL U s fuel d.2.1).getD .zero⟩
    have hinfos : mutualInfos U s defs' = mutualRecords U s defs := by
      simp only [mutualInfos, mutualRecords, defs', List.map_map]; rfl
    have hm' : ∀ d ∈ defs, quotNameB d.1 = false ∧ E.lookup d.1 = none ∧ d.2.1.LevelWF U ∧
        d.2.2.LevelWF U ∧ d.2.2.ClosedN 0 ∧
        (sortChecked ext pg E eqL arithL U s fuel d.2.1).isSome = true := by
      intro d hd
      have := hm d hd
      simp only [Bool.not_eq_true', Option.isNone_iff_eq_none, decide_eq_true_eq] at this
      obtain ⟨⟨⟨⟨⟨hq, hf⟩, hwT⟩, hwV⟩, hc⟩, hsort⟩ := this
      exact ⟨hq, hf, levelWF_of_B hwT, levelWF_of_B hwV, hc, hsort⟩
    have hmem : ∀ d' ∈ defs', ∃ d ∈ defs, d' = ⟨d.1, d.2.1, d.2.2,
        (sortChecked ext pg E eqL arithL U s fuel d.2.1).getD .zero⟩ := by
      intro d' hd'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
      exact ⟨d, hd, rfl⟩
    have hci : ∀ ci ∈ mutualInfos U s defs', ∃ d ∈ defs, ci.name = d.1 := by
      intro ci hci
      rw [hinfos] at hci
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hci
      exact ⟨d, hd, rfl⟩
    have hfresh : ∀ ci ∈ mutualInfos U s defs', E.lookup ci.name = none := by
      intro ci h
      obtain ⟨d, hd, he⟩ := hci ci h
      rw [he]; exact (hm' d hd).2.1
    have hnodup : ((mutualInfos U s defs').map ConstInfo.name).Nodup := by
      rw [hinfos]
      have : (mutualRecords U s defs).map ConstInfo.name = defs.map (·.1) := by
        simp only [mutualRecords, List.map_map]; rfl
      rw [this]; exact nodup_of_namesNodupB hnd
    have hle := Env.LE.foldl_extend hfresh hnodup
    show TypedDeclStep ext pg policy (E, eqs) ((mutualRecords U s defs).foldl Env.extend E, eqs)
    rw [← hinfos]
    refine .addMutual U s defs' ?_ (of_decide_eq_true hs) (safetyAllowed_of_B hpol)
      (fun ci h => by
        obtain ⟨d, hd, he⟩ := hci ci h
        rw [he]; exact (isQuotFamily_eq _).trans (hm' d hd).1)
      hfresh hnodup ?_ ?_ ?_ ?_ ?_
    · intro he
      simp only [defs', List.map_eq_nil_iff] at he
      subst he
      cases hne
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := hmem d' hd'
      exact (hm' d hd).2.2.1
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := hmem d' hd'
      exact (hm' d hd).2.2.2.1
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := hmem d' hd'
      exact (hm' d hd).2.2.2.2.1
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := hmem d' hd'
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hm' d hd).2.2.2.2.2
      show TypedHasType ext pg E eqs U s [] d.2.1 (.sort ((sortChecked ext pg E eqL arithL U s
        fuel d.2.1).getD .zero))
      rw [hu]
      exact sortChecked_sound hL (hA _ _) hu
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := hmem d' hd'
      have hv' := hv d hd
      rw [extendN_eq, ← hinfos] at hv'
      exact BodySearch.checked hL (fun op hop Γ m n => (hA _ _ op hop Γ m n).envMono hle.lookup
        (fun _ h => h)) hv'

/-- A declaration step before a sequence. -/
theorem typedEnvExt_cons {policy : AxiomPolicy} {s₁ s₂ s₃ : Env × (Equation → Prop)}
    (h₁ : TypedDeclStep ext pg policy s₁ s₂) (h₂ : TypedEnvExt ext pg policy s₂ s₃) :
    TypedEnvExt ext pg policy s₁ s₃ := by
  induction h₂ with
  | refl => exact .step (.refl _) h₁
  | step _ hs ih => exact .step ih hs

/-- **A checked list of declarations is admitted in order.** -/
theorem checkDecls_sound {policy : AxiomPolicy} {fuel : Nat} :
    ∀ {rcis : List ConstInfo} {q : Bool} {eqs : Equation → Prop} {eqL : List Equation}
      {ds : List Decl}, (∀ df ∈ eqL, eqs df) → checkDecls ext pg policy fuel rcis q eqL ds = true →
      TypedEnvExt ext pg policy (envOf rcis q, eqs) (Decl.envs ds (envOf rcis q, eqs))
  | _, _, _, _, [], _, _ => .refl _
  | rcis, q, eqs, eqL, d :: ds, hL, h => by
    simp only [checkDecls, Bool.and_eq_true] at h
    have hd := checkDecl_sound (arithL := []) hL (fun _ _ _ h => nomatch h) h.1.1 h.1.2
    have hrest := checkDecls_sound (Decl.eqns_sound hL d) h.2
    rw [← Decl.env_envOf] at hrest
    exact typedEnvExt_cons hd hrest

end Soundness

/-! ## 5. The state a list of declarations builds -/

/-- The records (the newest first), the quotient flag and the equations a list of declarations
builds, in the form `checkDecls` threads them. -/
def Decl.state : List Decl → List ConstInfo × Bool × List Equation →
    List ConstInfo × Bool × List Equation
  | [], st => st
  | d :: ds, (rcis, q, eqL) => Decl.state ds (d.infos.reverse ++ rcis, q || d.isQuot, eqL ++ d.eqns)

/-- **The environment a list of declarations builds is the one its records give**, and the
equations it threads hold there. -/
theorem Decl.envs_state : ∀ (ds : List Decl) {rcis : List ConstInfo} {q : Bool}
    {eqs : Equation → Prop} {eqL : List Equation}, (∀ df ∈ eqL, eqs df) →
    (Decl.envs ds (envOf rcis q, eqs)).1 =
        envOf (Decl.state ds (rcis, q, eqL)).1 (Decl.state ds (rcis, q, eqL)).2.1 ∧
      ∀ df ∈ (Decl.state ds (rcis, q, eqL)).2.2, (Decl.envs ds (envOf rcis q, eqs)).2 df
  | [], _, _, _, _, hL => ⟨rfl, hL⟩
  | d :: ds, rcis, q, eqs, eqL, hL => by
    show (Decl.envs ds (d.env (envOf rcis q), d.eqs eqs)).1 = _ ∧
      ∀ df ∈ (Decl.state ds (d.infos.reverse ++ rcis, q || d.isQuot, eqL ++ d.eqns)).2.2,
        (Decl.envs ds (d.env (envOf rcis q), d.eqs eqs)).2 df
    rw [Decl.env_envOf]
    exact Decl.envs_state ds (Decl.eqns_sound hL d)

end Check

end Mettapedia.Languages.Lean.Spec
