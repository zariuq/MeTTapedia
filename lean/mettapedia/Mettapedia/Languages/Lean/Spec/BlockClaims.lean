module

public import Mettapedia.Languages.Lean.Spec.Infer
public import Mettapedia.Languages.Lean.Spec.Res

/-!
# The claims of a block's check

`Block.blockClaims soE soT decl` computes the judgments a block's check rests on, as two lists of
claims: those in the current environment and those in the environment extended by the block's
type formers. Uniform occurrences in the written constructors are checked before any field
is reduced. Every field must respect the level bounds and all indices must be independent
of the block. The ordinary check asks for a family-free representative of a nonrecursive
field. Marked products may contain the family in their inputs. Their representative must
still have a family-free terminal, and a missing exposure leaves the search open.
A sort oracle (`SortOracle`) supplies levels for the generated claims. Both the original
domain and the proposed representative require a typed comparison.

The claims answer as a search does (`Check.Res`): the claims; a refusal, when a condition fails or
the oracle refuses a type; otherwise, when the oracle ends a search without an answer, the end of
the search. Every part is read (`Check.Res.zipWith`), so a refusal is the answer wherever it
arises. An oracle that answers at least as much (`SortOracle.Le`) answers the claims at least as
much (`Block.blockClaims_le`): when more fuel keeps the oracle's answers, claims refused at some
fuel are refused at every larger fuel (`Check.blockClaims_no_mono`).

Whenever the claims are defined and hold for judgments `J` and `JT`, the block passes the check
over `J` and `JT` (`Block.blockClaims_wf`); in particular it passes the check over the listed
claims themselves (`Block.blockClaims_wf_ofList`). Blocks with auxiliary type formers (nested
blocks) have no claims here. `Expr.mentions` compares names through `nameEqB`, so the kernel
computes the claims of a concrete block.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean
open Check (Res)

namespace Block

/-- An oracle for the sort of a type: `so U Γ A = .ok u` proposes `Γ ⊢ A : Sort u`; the oracle
may also refuse the type (`.no`) or end its search without an answer (`.out`). -/
abbrev SortOracle := Nat → List Expr → Expr → Res VLevel

/-- `so'` answers each question as `so` does, unless `so` ends its search without an answer. -/
def SortOracle.Le (so so' : SortOracle) : Prop := ∀ U Γ A, (so U Γ A).Le (so' U Γ A)

/-- Constructor formation may also ask for a different representative
of a field type. Both answers are proposals. The claims retain the
original binder, and ask for a typed conversion to the representative. -/
structure FieldOracle where
  levels : SortOracle
  expose : Nat → List Expr → Expr → Res Expr

def FieldOracle.Le (o o' : FieldOracle) : Prop :=
  o.levels.Le o'.levels ∧ ∀ U Γ A, (o.expose U Γ A).Le (o'.expose U Γ A)

/-- A syntax-directed check may use only the declared form. -/
def FieldOracle.written (levels : SortOracle) : FieldOracle :=
  ⟨levels, fun _ _ A => .ok A⟩

/-- Every claim of the list holds. -/
def Judgment.AllAt (J : Judgment) (cs : List Claim) : Prop := ∀ c ∈ cs, J.At c

theorem Judgment.AllAt.append {J : Judgment} {cs cs' : List Claim} :
    J.AllAt (cs ++ cs') ↔ J.AllAt cs ∧ J.AllAt cs' := by
  simp [Judgment.AllAt, List.mem_append, or_imp, forall_and]

theorem Judgment.AllAt.cons {J : Judgment} {c : Claim} {cs : List Claim} :
    J.AllAt (c :: cs) ↔ J.At c ∧ J.AllAt cs := by
  simp [Judgment.AllAt]

variable (so : SortOracle)

/-- The claims of a well-formed telescope. -/
def telClaims (U : Nat) : List Expr → List Expr → Res (List Claim)
  | _, [] => .ok []
  | Γ, A :: Δ =>
    Res.zipWith (fun u cs => (U, Γ, A, A, .sort u) :: cs) (so U Γ A) (telClaims U (A :: Γ) Δ)

/-- The claims of two telescopes equal binder by binder. -/
def telDefEqClaims (U : Nat) : List Expr → List Expr → List Expr → Res (List Claim)
  | _, [], [] => .ok []
  | Γ, A :: Δ, A' :: Δ' =>
    Res.zipWith (fun u cs => (U, Γ, A, A', .sort u) :: cs) (so U Γ A')
      (telDefEqClaims U (A' :: Γ) Δ Δ')
  | _, _, _ => .no

/-- The claims of arguments typed against a telescope. -/
def argsClaims (U : Nat) (Γ : List Expr) : List Expr → List Expr → Res (List Claim)
  | [], [] => .ok []
  | a :: as, A :: Δ => (argsClaims U Γ as (Expr.instTel a 0 Δ)).map ((U, Γ, a, a, A) :: ·)
  | _, _ => .no

variable {so}

theorem telClaims_sound {J : Judgment} {U : Nat} : ∀ {Γ Δ : List Expr} {cs : List Claim},
    telClaims so U Γ Δ = .ok cs → J.AllAt cs → J.TelWF U Γ Δ
  | _, [], _, _, _ => trivial
  | Γ, A :: Δ, cs, h, hJ => by
    simp only [telClaims] at h
    obtain ⟨u, cs', -, hcs, rfl⟩ := Res.zipWith_eq_ok h
    rw [Judgment.AllAt.cons] at hJ
    exact ⟨⟨u, hJ.1⟩, telClaims_sound hcs hJ.2⟩

theorem telDefEqClaims_sound {J : Judgment} {U : Nat} :
    ∀ {Γ Δ Δ' : List Expr} {cs : List Claim},
    telDefEqClaims so U Γ Δ Δ' = .ok cs → J.AllAt cs → J.TelDefEq U Γ Δ Δ'
  | _, [], [], _, _, _ => trivial
  | Γ, A :: Δ, A' :: Δ', cs, h, hJ => by
    simp only [telDefEqClaims] at h
    obtain ⟨u, cs', -, hcs, rfl⟩ := Res.zipWith_eq_ok h
    rw [Judgment.AllAt.cons] at hJ
    exact ⟨⟨u, hJ.1⟩, telDefEqClaims_sound hcs hJ.2⟩
  | _, [], _ :: _, _, h, _ | _, _ :: _, [], _, h, _ => by cases h

theorem argsClaims_sound {J : Judgment} {U : Nat} {Γ : List Expr} :
    ∀ {as Δ : List Expr} {cs : List Claim},
    argsClaims U Γ as Δ = .ok cs → J.AllAt cs → J.ArgsWF U Γ as Δ
  | [], [], _, _, _ => trivial
  | a :: as, A :: Δ, cs, h, hJ => by
    simp only [argsClaims] at h
    obtain ⟨cs', hcs, rfl⟩ := Res.map_eq_ok h
    rw [Judgment.AllAt.cons] at hJ
    exact ⟨hJ.1, argsClaims_sound hcs hJ.2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by cases h

/-- An exposed ordinary field is checked at the original sort.
A marked product can contain the family in its inputs. Every occurrence
must be uniform and the terminal type must still be family-free. -/
def fieldWitness (d : InductDecl) (Γ : List Expr) (dom type : Expr)
    (level : VLevel) (a : Expr) (marked : Bool := false) : Option (List Claim) :=
  if conflict marked d Γ.length dom type a then none
  else some [(d.uvars, Γ, type, dom, .sort level), (d.uvars, Γ, type, a, .sort level)]

theorem fieldWitness_iff {marked : Bool} {d : InductDecl} {Γ : List Expr} {J : Judgment}
    {dom type : Expr} {level : VLevel} (wf : level.WF d.uvars)
    (bound : d.resultLevel ≈ .zero ∨ level ≤ d.resultLevel) :
    (∃ a cs, fieldWitness d Γ dom type level a marked = some cs ∧ J.AllAt cs) ↔
      FieldWF J d Γ ⟨dom,type,level,.nonrecursive⟩ marked := by
  constructor
  · rintro ⟨a,cs,h,holds⟩
    cases absent : conflict marked d Γ.length dom type a with
    | true => simp [fieldWitness, absent] at h
    | false =>
      simp only [fieldWitness, absent, Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst cs
      exact ⟨wf, holds _ (List.mem_cons_self ..), bound, a,
        holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), absent⟩
  · rintro ⟨_,declared,_,a,ha,absent⟩
    refine ⟨a, [(d.uvars, Γ, type, dom, .sort level), (d.uvars, Γ, type, a, .sort level)],
      ?_, ?_⟩
    · simp [fieldWitness, absent]
    · rw [Judgment.AllAt.cons, Judgment.AllAt.cons]
      exact ⟨declared,ha,by simp [Judgment.AllAt]⟩

variable (so) (fo : FieldOracle)

open Expr in
/-- The claims of a field, in the context `Γ` of the parameters and the earlier fields. -/
def fieldClaims (decl : InductDecl) (Γ : List Expr) (f : Field) (marked : Bool := false) : Res (List Claim) :=
  if f.level.WF decl.uvars ∧ (decl.resultLevel ≈ .zero ∨ f.level ≤ decl.resultLevel) then
    match f.kind with
    | .nonrecursive =>
      -- Absence of an exposure is insufficient to refute a marked field.
      (if f.type.mentions decl.typeNames then
          (fo.expose decl.uvars Γ f.type).orElse fun _ => if marked then .out else .no
        else Res.ok f.type).bind fun a =>
          if marked && (terminal a).mentions decl.typeNames then .out
          else Res.ofOption (fieldWitness decl Γ f.dom f.type f.level a marked)
    | .recursive xs j is =>
      if j < decl.ntypes ∧ Inputs marked decl Γ.length f xs j is ∧
          (∀ e ∈ is, Expr.mentions decl.typeNames e = false) then
        (Res.zipWith (· ++ ·) (telClaims fo.levels decl.uvars Γ xs)
          (argsClaims decl.uvars (xs.reverse ++ Γ) is
            (liftTel (Γ.length - decl.nparams + xs.length) 0 (decl.indicesOf j)))).map fun cs =>
          (decl.uvars, Γ, f.type, f.dom, .sort f.level) ::
            (decl.uvars, Γ, f.type,
              forallTel xs (decl.typeApp j (Γ.length - decl.nparams + xs.length) is),
              .sort f.level) :: cs
      else .no
  else .no

/-- The claims of the fields of a constructor. -/
def fieldsClaims (decl : InductDecl) :
    List Expr → List Field → optParam Bool false → Res (List Claim)
  | _, [], _ => .ok []
  | Γ, f :: fs, marked =>
    Res.zipWith (· ++ ·) (fieldClaims fo decl Γ f marked) (fieldsClaims decl (f.type :: Γ) fs marked)

open Expr in
/-- The claims of a declared type former. -/
def typeClaims (decl : InductDecl) (t : InductiveType) : Res (List Claim) :=
  if t.level.WF decl.uvars ∧ t.level ≈ decl.resultLevel ∧ t.container = none then
    Res.zipWith
      (fun v cs =>
        (decl.uvars, [], t.type, forallTel (decl.params ++ t.indices) (.sort t.level), .sort v) ::
          cs)
      (so decl.uvars [] t.type) (telClaims so decl.uvars decl.params.reverse t.indices)
  else .no

open Expr in
/-- The claims of a constructor of the `d`-th type former, in the environment extended by the
block's type formers. -/
def ctorClaims (decl : InductDecl) (d : Nat) (c : Constructor)
    (marked : Bool := false) : Res (List Claim) :=
  if ResultIndices marked decl d c ∧ decl.containerOf d = none then
    Res.zipWith (· ++ ·) (fieldsClaims fo decl decl.params.reverse c.fields marked) <|
      Res.zipWith (· ++ ·)
        (argsClaims decl.uvars ((c.fields.map (·.type)).reverse ++ decl.params.reverse) c.ret
          (liftTel c.fields.length 0 (decl.indicesOf d))) <|
        Res.zipWith (· ++ ·) (telDefEqClaims fo.levels decl.uvars [] c.params decl.params) <|
          (fo.levels decl.uvars [] (decl.ctorType d c)).map fun u =>
            [(decl.uvars, [], decl.ctorType d c, decl.ctorType d c, .sort u)]
  else .no

/-- The concatenation of the claims of every item, when each is defined. -/
def allClaims {α : Type} (g : α → Res (List Claim)) : List α → Res (List Claim)
  | [] => .ok []
  | x :: xs => Res.zipWith (· ++ ·) (g x) (allClaims g xs)

/-- **The claims of a block's check**: in the current environment (oracle `soE`) and in the
environment extended by the block's type formers (oracle `soT`). -/
def blockClaims (soE : SortOracle) (soT : FieldOracle) (decl : InductDecl)
    (marked : Bool := false) : Res (List Claim × List Claim) :=
  if (0 < decl.norig ∧ RawUniform decl) ∧ decl.norig = decl.types.length then
    Res.zipWith Prod.mk
      (Res.zipWith (· ++ ·) (telClaims soE decl.uvars [] decl.params)
        (allClaims (typeClaims soE decl) decl.types))
      (allClaims (fun dc : Nat × Constructor => ctorClaims soT decl dc.1 dc.2 marked) decl.ctors)
  else .no

/-- A block whose claims are defined has no auxiliary type formers. -/
theorem blockClaims_ordinary {marked : Bool} {soE : SortOracle} {soT : FieldOracle} {decl : InductDecl}
    {claims : List Claim × List Claim} (h : blockClaims soE soT decl marked = .ok claims) :
    decl.norig = decl.types.length := by
  unfold blockClaims at h
  split at h
  · next shape => exact shape.2
  · cases h

theorem blockClaims_uniform {marked : Bool} {soE : SortOracle} {soT : FieldOracle} {decl : InductDecl}
    {claims : List Claim × List Claim} (h : blockClaims soE soT decl marked = .ok claims) :
    RawUniform decl := by
  unfold blockClaims at h
  split at h
  · next shape => exact shape.1.2
  · cases h

variable {so fo}

theorem allClaims_sound {α : Type} {g : α → Res (List Claim)} {J : Judgment} :
    ∀ {xs : List α} {cs : List Claim}, allClaims g xs = .ok cs → J.AllAt cs →
      ∀ x ∈ xs, ∃ c, g x = .ok c ∧ J.AllAt c
  | [], _, _, _ => fun _ h => nomatch h
  | x :: xs, cs, h, hJ => by
    simp only [allClaims] at h
    obtain ⟨c, cs', hc, hcs, rfl⟩ := Res.zipWith_eq_ok h
    rw [Judgment.AllAt.append] at hJ
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨c, hc, hJ.1⟩
    · exact allClaims_sound hcs hJ.2 y hy

theorem fieldClaims_sound {marked : Bool} {J : Judgment} {decl : InductDecl} {Γ : List Expr} {f : Field}
    {cs : List Claim} (h : fieldClaims fo decl Γ f marked = .ok cs) (hJ : J.AllAt cs) :
    FieldWF J decl Γ f marked := by
  obtain ⟨dom, type, level, kind⟩ := f
  by_cases hc : level.WF decl.uvars ∧ (decl.resultLevel ≈ .zero ∨ level ≤ decl.resultLevel)
  · rw [fieldClaims, ite_eq_left hc] at h
    cases kind with
    | nonrecursive =>
      dsimp only at h
      obtain ⟨a, _, witness⟩ := Res.bind_eq_ok h
      split at witness
      · cases witness
      · exact (fieldWitness_iff hc.1 hc.2).mp ⟨a, cs, Res.ofOption_eq_ok witness, hJ⟩
    | recursive xs j is =>
      by_cases hr : j < decl.ntypes ∧
          Inputs marked decl Γ.length ⟨dom,type,level,.recursive xs j is⟩ xs j is ∧
          (∀ e ∈ is, Expr.mentions decl.typeNames e = false)
      · dsimp only at h
        rw [ite_eq_left hr] at h
        obtain ⟨cs', h₁, rfl⟩ := Res.map_eq_ok h
        obtain ⟨cx, ci, hx, hi, rfl⟩ := Res.zipWith_eq_ok h₁
        rw [Judgment.AllAt.cons, Judgment.AllAt.cons, Judgment.AllAt.append] at hJ
        exact ⟨hc.1, hJ.1, hc.2, hr.1, telClaims_sound hx hJ.2.2.1,
          argsClaims_sound hi hJ.2.2.2, hr.2.1, hr.2.2, hJ.2.1⟩
      · dsimp only at h
        rw [ite_eq_right hr] at h
        cases h
  · rw [fieldClaims, ite_eq_right hc] at h
    cases h

theorem fieldsClaims_sound {marked : Bool} {J : Judgment} {decl : InductDecl} :
    ∀ {Γ : List Expr} {fs : List Field} {cs : List Claim},
    fieldsClaims fo decl Γ fs marked = .ok cs → J.AllAt cs → FieldsWF J decl Γ fs marked
  | _, [], _, _, _ => trivial
  | Γ, f :: fs, cs, h, hJ => by
    simp only [fieldsClaims] at h
    obtain ⟨c, cs', hc, hcs, rfl⟩ := Res.zipWith_eq_ok h
    rw [Judgment.AllAt.append] at hJ
    exact ⟨fieldClaims_sound hc hJ.1, fieldsClaims_sound hcs hJ.2⟩

theorem typeClaims_sound {J : Judgment} {inEnv : InductDecl → Prop} {decl : InductDecl}
    {t : InductiveType} {cs : List Claim} (h : typeClaims so decl t = .ok cs)
    (hJ : J.AllAt cs) : TypeWF J inEnv decl t := by
  unfold typeClaims at h
  split at h
  · next hc =>
    obtain ⟨v, cs', -, hcs, rfl⟩ := Res.zipWith_eq_ok h
    rw [Judgment.AllAt.cons] at hJ
    refine ⟨hc.1, hc.2.1, telClaims_sound hcs hJ.2, ?_⟩
    rw [hc.2.2]
    exact ⟨v, hJ.1⟩
  · cases h

theorem ctorClaims_sound {marked : Bool} {J : Judgment} {decl : InductDecl} {d : Nat} {c : Constructor}
    {cs : List Claim} (h : ctorClaims fo decl d c marked = .ok cs) (hJ : J.AllAt cs) :
    CtorWF J decl d c marked := by
  unfold ctorClaims at h
  split at h
  · next hc =>
    obtain ⟨cf, c₁, hf, h₁, rfl⟩ := Res.zipWith_eq_ok h
    obtain ⟨cr, c₂, hr, h₂, rfl⟩ := Res.zipWith_eq_ok h₁
    obtain ⟨cp, c₃, hp, h₃, rfl⟩ := Res.zipWith_eq_ok h₂
    obtain ⟨u, -, rfl⟩ := Res.map_eq_ok h₃
    rw [Judgment.AllAt.append, Judgment.AllAt.append, Judgment.AllAt.append] at hJ
    refine ⟨fieldsClaims_sound hf hJ.1, argsClaims_sound hr hJ.2.1, hc.1, ?_⟩
    rw [hc.2]
    exact ⟨telDefEqClaims_sound hp hJ.2.2.1, u, hJ.2.2.2 _ (List.mem_singleton_self _)⟩
  · cases h

/-- **The claims establish the check**: when a block's claims are defined and hold for `J` and
`JT`, the block passes the check over `J` and `JT`. -/
theorem blockClaims_wf {marked : Bool} {soE : SortOracle} {soT : FieldOracle} {decl : InductDecl} {cs csT : List Claim}
    (h : blockClaims soE soT decl marked = .ok (cs, csT)) {J JT : Judgment}
    (hJ : J.AllAt cs) (hJT : JT.AllAt csT) (inEnv : InductDecl → Prop) :
    WF J inEnv JT decl marked := by
  unfold blockClaims at h
  split at h
  · next hn =>
    obtain ⟨cpt, cc, h₁, hc, h⟩ := Res.zipWith_eq_ok h
    obtain ⟨cp, ct, hp, ht, rfl⟩ := Res.zipWith_eq_ok h₁
    cases h
    rw [Judgment.AllAt.append] at hJ
    refine ⟨hn.1.1, ?_, telClaims_sound hp hJ.1, ?_, ?_⟩
    · rw [hn.2, List.drop_length]
      exact fun _ h => nomatch h
    · intro t ht'
      obtain ⟨c, hc', hJc⟩ := allClaims_sound ht hJ.2 t ht'
      exact typeClaims_sound hc' hJc
    · intro dc hdc
      obtain ⟨c, hc', hJc⟩ := allClaims_sound hc hJT dc hdc
      exact ctorClaims_sound hc' hJc
  · cases h

/-- **The block passes the check over its own claims.** -/
theorem blockClaims_wf_ofList {marked : Bool} {soE : SortOracle} {soT : FieldOracle} {decl : InductDecl} {cs csT : List Claim}
    (h : blockClaims soE soT decl marked = .ok (cs, csT)) (inEnv : InductDecl → Prop) :
    WF (Judgment.ofList cs) inEnv (Judgment.ofList csT) decl marked :=
  blockClaims_wf (J := Judgment.ofList cs) (JT := Judgment.ofList csT) h
    (fun ⟨_, _, _, _, _⟩ h => h) (fun ⟨_, _, _, _, _⟩ h => h) inEnv

/-! ### An oracle that answers more

Every part of the claims reads the oracle through monotone operations, so the claims
answer with an oracle that answers more as they do with the other, unless they end without an
answer. -/

section Le

variable {so' : SortOracle}

theorem telClaims_le (h : SortOracle.Le so so') (U : Nat) :
    ∀ Γ Δ, (telClaims so U Γ Δ).Le (telClaims so' U Γ Δ)
  | _, [] => .refl _
  | Γ, A :: Δ => by
    simp only [telClaims]
    exact Res.zipWith_le (h U Γ A) (telClaims_le h U (A :: Γ) Δ)

theorem telDefEqClaims_le (h : SortOracle.Le so so') (U : Nat) :
    ∀ Γ Δ Δ', (telDefEqClaims so U Γ Δ Δ').Le (telDefEqClaims so' U Γ Δ Δ')
  | _, [], [] => .refl _
  | Γ, A :: Δ, A' :: Δ' => by
    simp only [telDefEqClaims]
    exact Res.zipWith_le (h U Γ A') (telDefEqClaims_le h U (A' :: Γ) Δ Δ')
  | _, [], _ :: _ | _, _ :: _, [] => .refl _

variable {fo' : FieldOracle}

theorem fieldClaims_le {marked : Bool} (h : FieldOracle.Le fo fo') (decl : InductDecl) (Γ : List Expr)
    (f : Field) : (fieldClaims fo decl Γ f marked).Le (fieldClaims fo' decl Γ f marked) := by
  obtain ⟨dom, type, level, kind⟩ := f
  cases kind with
  | nonrecursive =>
    simp only [fieldClaims]
    split
    · apply Res.bind_le _ (fun _ => .refl _)
      split
      · exact Res.orElse_le (h.2 _ _ _) (.refl _)
      · exact .refl _
    · exact .refl _
  | recursive xs j is =>
    simp only [fieldClaims]
    split
    · split
      · exact Res.map_le (Res.zipWith_le (telClaims_le h.1 _ _ _) (.refl _))
      · exact .refl _
    · exact .refl _

theorem fieldsClaims_le {marked : Bool} (h : FieldOracle.Le fo fo') (decl : InductDecl) :
    ∀ Γ fs, (fieldsClaims fo decl Γ fs marked).Le (fieldsClaims fo' decl Γ fs marked)
  | _, [] => .refl _
  | Γ, f :: fs => by
    simp only [fieldsClaims]
    exact Res.zipWith_le (fieldClaims_le h decl Γ f) (fieldsClaims_le h decl (f.type :: Γ) fs)

theorem typeClaims_le (h : SortOracle.Le so so') (decl : InductDecl) (t : InductiveType) :
    (typeClaims so decl t).Le (typeClaims so' decl t) := by
  unfold typeClaims
  split
  · exact Res.zipWith_le (h _ _ _) (telClaims_le h _ _ _)
  · exact .refl _

theorem ctorClaims_le {marked : Bool} (h : FieldOracle.Le fo fo') (decl : InductDecl) (d : Nat)
    (c : Constructor) : (ctorClaims fo decl d c marked).Le (ctorClaims fo' decl d c marked) := by
  unfold ctorClaims
  split
  · exact Res.zipWith_le (fieldsClaims_le h decl _ _) <| Res.zipWith_le (.refl _) <|
      Res.zipWith_le (telDefEqClaims_le h.1 _ _ _ _) (Res.map_le (h.1 _ _ _))
  · exact .refl _

theorem allClaims_le {α : Type} {g g' : α → Res (List Claim)} (h : ∀ x, (g x).Le (g' x)) :
    ∀ xs, (allClaims g xs).Le (allClaims g' xs)
  | [] => .refl _
  | x :: xs => Res.zipWith_le (h x) (allClaims_le h xs)

/-- **An oracle that answers more answers the claims more**: with oracles that answer at least
as much, a block's claims answer as they do with the others, unless those end without an
answer. -/
theorem blockClaims_le {marked : Bool} {soE soE' : SortOracle} {soT soT' : FieldOracle} (hE : SortOracle.Le soE soE')
    (hT : FieldOracle.Le soT soT') (decl : InductDecl) :
    (blockClaims soE soT decl marked).Le (blockClaims soE' soT' decl marked) := by
  unfold blockClaims
  split
  · exact Res.zipWith_le
      (Res.zipWith_le (telClaims_le hE _ _ _) (allClaims_le (typeClaims_le hE decl) _))
      (allClaims_le (fun dc : Nat × Constructor => ctorClaims_le hT decl dc.1 dc.2) _)
  · exact .refl _

end Le

end Block

end Mettapedia.Languages.Lean.Spec
