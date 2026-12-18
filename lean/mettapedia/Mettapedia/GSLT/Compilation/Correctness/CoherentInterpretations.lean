module

public import Mettapedia.GSLT.Compilation.Correctness.CompilationMorphisms
public import Mettapedia.GSLT.LanguageDef.BindingSignature

/-!
# A common syntax for the two actions of an interpretation

Forgetting the sorts is a strict map of binding signatures. A constructor
retains its label and every slot, including the input scopes of abstractions
and explicit substitutions. Test the two interpretations on each operation
applied to its generic arguments. These tests determine the entire square,
including on open terms and under specialization of the caller's unknowns.

The final projection to patterns uses only nullary named unknowns. The
signature square itself retains arbitrary contextual unknowns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity SigMor DerivedSigMor
  mapArities mapArity mapSorts_comp mapVar VarMap liftVarMap)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
open Mettapedia.GSLT.LanguageDef.BindingSyntax (variableIndex)
open CompilationMorphisms (RealizesPattern)

variable {r t u : List GrammarRule} {a b c : List (String × Nat)}

/-- Every constructor has its actual arity in the table. Extra entries can
reserve names, as when a replacement checks the new name at the source. -/
def Declares (r : List GrammarRule) (a : List (String × Nat)) : Prop :=
  ∀ x ∈ r, ∀ n, (x.label, n) ∈ a ↔ n = x.params.length

namespace Declares

theorem of_labels (unique : ∀ x ∈ r, ∀ y ∈ r, x.label = y.label →
    x.params.length = y.params.length) : Declares r (declaredArities r) := by
  intro x hx n
  simp only [declaredArities, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨y,hy,h,rfl⟩
    exact unique _ hy _ hx h
  · rintro rfl
    exact ⟨_,hx,rfl,rfl⟩

variable (h : Declares r a)

def operator : {s : ValueSort} → TypedOp r s → ArityOp a
  | _, .ctor i slots ok =>
    .apply (r.get i).label slots.length fun k present =>
      (paramSlots_length ok).trans ((h _ (List.get_mem r i) k).mp present).symm
  | _, .coll kind n rest _ => .collection kind n rest
  | _, .lam name _ _ => .lambda name
  | _, .mlam n names _ _ => .multiLambda n names
  | _, .subst _ _ => .subst

private theorem flat (slots : List ValueSort) :
    List.replicate slots.length ([], ()) =
      mapArities (fun _ : ValueSort => ()) (slots.map fun s => ([], s)) := by
  induction slots with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons ([], ())) ih

/-- The strict erasure preserves the number and order of local parameters
on each argument. The display names of binders survive as well. -/
def forget : SigMor (typedSignature r) (aritySignature a) where
  sortMap _ := ()
  opMap := h.operator
  carriesArity op := by
    cases op with
    | ctor _ slots _ => exact flat slots
    | coll | mlam =>
      simp [typedSignature, aritySignature, operator, typedArity, arityOpArity,
        mapArities, mapArity, List.map_replicate]
    | lam | subst => rfl

end Declares

section Action

variable {S T U : Signature} {V : Type} {d : V → MetaArity S}
  {Γ : Ctx S} {s : S.Srt}

/-- Apply a derived map at the given positions of the caller's variables. -/
abbrev act (F : DerivedSigMor S T) (x : Term (signature S d) Γ s) :=
  F.mapTerm d (mapVar F.sortMap) x

theorem act_comp (F : DerivedSigMor S T) (G : DerivedSigMor T U)
    (x : Term (signature S d) Γ s) :
    HEq (act G (act F x)) (act (F.comp G) x) := by
  refine (F.mapTerm_comp G d (mapVar F.sortMap) (mapVar G.sortMap) x).trans ?_
  rw [funext fun s => funext fun v => DerivedSigMor.mapVar_twice F.sortMap G.sortMap (Γ := Γ) s v]
  exact (F.comp G).mapTerm_cast d (mapVar (F.comp G).sortMap)
    (mapSorts_comp F.sortMap G.sortMap Γ) x

private theorem act_congr {F G : DerivedSigMor S T} (eq : F = G)
    (x : Term (signature S d) Γ s) : HEq (act F x) (act G x) := by
  subst G
  rfl

end Action

variable (p : Declares r a) (q : Declares t b) (w : Declares u c)
  (F : DerivedSigMor (typedSignature r) (typedSignature t))
  (G : DerivedSigMor (aritySignature a) (aritySignature b))

/-- The arguments in a test are distinct unknowns, each applied to all its
bound variables in order. Even a sort with no closed terms is tested. -/
def OnGenerators : Prop :=
  ∀ (s : ValueSort) (op : TypedOp r s),
    let x := DerivedSigMor.form (S := typedSignature r) op
    HEq (act q.forget.toDerived (act F x)) (act G (act p.forget.toDerived x))

namespace OnGenerators

theorem iff_square :
    OnGenerators p q F G ↔
      F.comp q.forget.toDerived = p.forget.toDerived.comp G := by
  constructor
  · intro test
    refine DerivedSigMor.ext_action (funext fun _ => Subsingleton.elim (α := Unit) _ _) ?_
    intro s op
    let x := DerivedSigMor.form (S := typedSignature r) op
    exact (act_comp F q.forget.toDerived x).symm.trans <|
      (test s op).trans (act_comp p.forget.toDerived G x)
  · intro square s op
    let x := DerivedSigMor.form (S := typedSignature r) op
    exact (act_comp F q.forget.toDerived x).trans <|
      (act_congr square x).trans (act_comp p.forget.toDerived G x).symm

theorem ident :
    OnGenerators p p (DerivedSigMor.ident _) (DerivedSigMor.ident _) := by
  rw [iff_square, DerivedSigMor.ident_comp, DerivedSigMor.comp_ident]

variable {p q w F G}
  {D : DerivedSigMor (typedSignature t) (typedSignature u)}
  {E : DerivedSigMor (aritySignature b) (aritySignature c)}
  {V W : Type} {d : V → MetaArity (typedSignature r)}
  {e : W → MetaArity (typedSignature t)} {Γ : Ctx (typedSignature r)} {s : ValueSort}

theorem comp (h : OnGenerators p q F G) (k : OnGenerators q w D E) :
    OnGenerators p w (F.comp D) (G.comp E) := by
  rw [iff_square, DerivedSigMor.comp_assoc, (iff_square _ _ _ _).mp k,
    ← DerivedSigMor.comp_assoc, (iff_square _ _ _ _).mp h, DerivedSigMor.comp_assoc]

theorem term (h : OnGenerators p q F G) (x : Term (signature (typedSignature r) d) Γ s) :
    HEq (act q.forget.toDerived (act F x)) (act G (act p.forget.toDerived x)) :=
  (act_comp F q.forget.toDerived x).trans <|
    (act_congr ((iff_square _ _ _ _).mp h) x).trans (act_comp p.forget.toDerived G x).symm

theorem declarations (h : OnGenerators p q F G) (d : V → MetaArity (typedSignature r)) :
    q.forget.toDerived.mapDeclaration (F.mapDeclaration d) =
      G.mapDeclaration (p.forget.toDerived.mapDeclaration d) := by
  rw [F.declaration_comp, p.forget.toDerived.declaration_comp, (iff_square _ _ _ _).mp h]

theorem contexts (h : OnGenerators p q F G) (Γ : Ctx (typedSignature r)) :
    (Γ.map F.sortMap).map q.forget.sortMap = (Γ.map p.forget.sortMap).map G.sortMap := by
  have eq := congrArg DerivedSigMor.sortMap ((iff_square _ _ _ _).mp h)
  exact (mapSorts_comp F.sortMap q.forget.sortMap Γ).trans <|
    (congrArg (fun f => Γ.map f) eq).trans (mapSorts_comp p.forget.sortMap G.sortMap Γ).symm

/-- The receiving assignment is obtained by erasing the given assignment
at its full contextual arity, including all its locally bound parameters. -/
def assignment (h : OnGenerators p q F G) (σ : Assignment (F.mapDeclaration d) e) :
    Assignment (G.mapDeclaration (p.forget.toDerived.mapDeclaration d))
      (q.forget.toDerived.mapDeclaration e) :=
  DerivedSigMor.transfer (h.declarations d) (q.forget.toDerived.mapAssignment σ)

theorem image (h : OnGenerators p q F G) (σ : Assignment (F.mapDeclaration d) e)
    (x : Term (signature (typedSignature r) d) Γ s) :
    HEq (act q.forget.toDerived (F.image σ x))
      (G.image (h.assignment σ) (act p.forget.toDerived x)) := by
  unfold act DerivedSigMor.image
  rw [← q.forget.toDerived.instantiate_mapTerm]
  exact DerivedSigMor.instantiate_heq (h.declarations d) (h.contexts Γ)
    (q.forget.toDerived.mapAssignment σ) (h.term x)

end OnGenerators

section Strict

open Mettapedia.OSLF.Binding (withMetas castArgsArity mapArities_id)

variable {S T U : Signature}

private theorem templates {f g : DerivedSigMor S T} (sorts : f.sortMap = g.sortMap) :
    f = g ↔ ∀ s (op : S.Op s), HEq (f.template op) (g.template op) := by
  constructor
  · rintro rfl _ _
    rfl
  · obtain ⟨f,x⟩ := f
    obtain ⟨g,y⟩ := g
    change f = g at sorts
    subst g
    intro same
    have eq : @x = @y := funext fun s => funext fun op => eq_of_heq (same s op)
    subst y
    rfl

private theorem slots_heq {M N : List (MetaArity S)} (eq : M = N)
    {s : S.Srt} (x : Term (withMetas S M) [] s) :
    HEq (DerivedSigMor.castSlots eq x) x := by
  subst N
  rfl

private theorem map_heq (g : DerivedSigMor S T) {M N : List (MetaArity S)}
    (eq : M = N) {s : S.Srt} {x : Term (withMetas S M) [] s} {y : Term (withMetas S N) [] s}
    (same : HEq x y) : HEq (g.mapTemplate x) (g.mapTemplate y) := by
  subst N
  rw [eq_of_heq same]

private def full {s : S.Srt} (op : S.Op s) : Term (withMetas S (S.arity op)) [] s :=
  .op (.inl op) (DerivedSigMor.genericArgs _)

private theorem full_heq {s : S.Srt} (op : S.Op s) {M : List (MetaArity S)}
    (same : M = S.arity op) :
    HEq (Term.op (S := withMetas S M) (.inl op)
      (castArgsArity (T := withMetas S M) same (DerivedSigMor.genericArgs M))) (full op) := by
  subst M
  rfl

private theorem map_full (g : DerivedSigMor S T) {s : S.Srt} (op : S.Op s) :
    HEq (g.mapTemplate (full op)) (g.template op) := by
  have eq := (templates (f := (DerivedSigMor.ident S).comp g) (g := g) rfl).mp
    (DerivedSigMor.ident_comp g) s op
  have convert : HEq ((DerivedSigMor.ident S).template op) (full op) :=
    full_heq op (mapArities_id _)
  exact (map_heq g (mapArities_id _) convert).symm.trans <|
    (slots_heq _ _).symm.trans eq

private theorem map_strict (f : SigMor S T) (g : DerivedSigMor T U) {s : S.Srt} (op : S.Op s) :
    HEq (g.mapTemplate (f.toDerived.template op)) (g.template (f.opMap op)) :=
  (map_heq g (f.carriesArity op).symm (full_heq (f.opMap op) _)).trans (map_full g _)

/-- It is equivalent to erase each typed template and compare it with the
arity template at the source label. The formal slots include their scopes. -/
theorem OnGenerators.iff_templates :
    OnGenerators p q F G ↔ ∀ s (op : TypedOp r s),
      HEq (q.forget.toDerived.mapTemplate (F.template op)) (G.template (sort := ()) (p.operator op)) := by
  rw [OnGenerators.iff_square, templates (funext fun _ => Subsingleton.elim (α := Unit) _ _)]
  refine forall_congr' fun s => forall_congr' fun op => ?_
  have left : HEq ((F.comp q.forget.toDerived).template op)
      (q.forget.toDerived.mapTemplate (F.template op)) := slots_heq _ _
  have right : HEq ((p.forget.toDerived.comp G).template op)
      (G.template (sort := ()) (p.operator op)) :=
    (slots_heq _ _).trans (map_strict p.forget G op)
  exact ⟨fun h => left.symm.trans (h.trans right), fun h => left.trans (h.trans right.symm)⟩

/-- A pass-through template for a binder, substitution or collection
automatically satisfies the test at that operator. -/
theorem Declares.strict (h : Declares r a) {s : ValueSort} (op : TypedOp r s) :
    HEq (h.forget.toDerived.mapTemplate (strictTemplate (U := typedSignature r) op))
      (strictTemplate (U := aritySignature a) (s := ()) (h.operator op)) := by
  have exactOp : HEq (strictTemplate (U := typedSignature r) op)
      (full (S := typedSignature r) op) := slots_heq _ _
  refine (map_heq h.forget.toDerived (mapArities_id _) exactOp).trans ?_
  refine (map_full h.forget.toDerived op).trans ?_
  exact (full_heq (S := aritySignature a) (s := ()) (h.operator op)
    (h.forget.carriesArity op).symm).trans (slots_heq _ _).symm

/-- In the strict case it suffices to compare the actual image operators.
Their binding arities already determine the action on the generic tuple. -/
theorem OnGenerators.strict (f : SigMor (typedSignature r) (typedSignature t))
    (g : SigMor (aritySignature a) (aritySignature b))
    (operators : ∀ s (op : TypedOp r s), q.operator (f.opMap op) = g.opMap (s := ()) (p.operator op)) :
    OnGenerators p q f.toDerived g.toDerived := by
  apply (OnGenerators.iff_templates _ _ _ _).mpr
  intro s op
  refine (map_strict f q.forget.toDerived op).trans ?_
  refine (full_heq (q.forget.opMap (f.opMap op)) (q.forget.carriesArity _).symm).trans ?_
  change HEq (full (S := aritySignature b) (s := ()) (q.operator (f.opMap op))) _
  rw [operators s op]
  exact (full_heq _ (g.carriesArity _).symm).symm

private theorem erase_cast {s s' : ValueSort} (e : s = s') (o : TypedOp r s) :
    p.operator (castOpSort (S := typedSignature r) e o) = p.operator o := by
  subst s'
  rfl

theorem OnGenerators.ofImport (embed : Fin r.length → Fin t.length)
    (preserves : ∀ i, t.get (embed i) = r.get i)
    (sub : ∀ x, x ∈ declaredArities t → x ∈ declaredArities r)
    (src : Declares r (declaredArities r)) (tgt : Declares t (declaredArities t)) :
    let I := SourceInterpretation.ofImport r t embed preserves sub
    OnGenerators src tgt I.typed I.erased := by
  apply OnGenerators.strict src tgt (importSigMor _ _ embed preserves) (importAritySigMor _ _ sub)
  intro _ op
  cases op with
  | ctor i slots ok =>
    dsimp only [importSigMor]
    erw [erase_cast]
    simp [Declares.operator, importAritySigMor, importArityOpMap]
    exact congrArg GrammarRule.label (preserves i)
  | coll | lam | mlam | subst => rfl

theorem OnGenerators.ofRename (old new : String)
    (src : Declares r (declaredArities r))
    (tgt : Declares (r.map (renameGrammarRuleSort old new))
      (declaredArities (r.map (renameGrammarRuleSort old new)))) :
    let I := SourceInterpretation.ofRename r old new
    OnGenerators src tgt I.typed I.erased := by
  let sub : ∀ x, x ∈ declaredArities (r.map (renameGrammarRuleSort old new)) →
      x ∈ declaredArities r := by
    intro x hx
    simpa [declaredArities, Function.comp_def, renameGrammarRuleSort] using hx
  apply OnGenerators.strict src tgt (renameSigMor _ old new) (importAritySigMor _ _ sub)
  intro _ op
  cases op with
  | ctor i slots ok =>
    dsimp only [renameSigMor]
    erw [erase_cast]
    simp [Declares.operator, importAritySigMor, importArityOpMap, renameGrammarRuleSort]
  | coll | lam | mlam | subst => rfl

end Strict

section Patterns

/-- Free names have typed values. A bound variable is always a context
position, even if its display name coincides with a free name. -/
abbrev names (r : List GrammarRule) (v : String → ValueSort) :
    String → MetaArity (typedSignature r) := fun x => ([], v x)

abbrev Scoped (r : List GrammarRule) (v : String → ValueSort) :=
  signature (typedSignature r) (names r v)

variable {v : String → ValueSort}

mutual
/-- Read the grammar and typed arguments directly, with no arity table. -/
def pattern : {Γ : List ValueSort} → {s : ValueSort} → Term (Scoped r v) Γ s → Pattern
  | _, _, .var i => .bvar (variableIndex i)
  | _, _, .op (.inr (.mk x)) _ => .fvar x
  | _, _, .op (.inl op) xs =>
    match op with
    | .ctor i _ _ => .apply (r.get i).label (patterns xs)
    | .coll k _ rest _ => .collection k (patterns xs) rest
    | .lam name _ _ =>
      match xs with | .cons x .nil => .lambda name (pattern x)
    | .mlam n ns _ _ =>
      match xs with | .cons x .nil => .multiLambda n ns (pattern x)
    | .subst _ _ =>
      match xs with | .cons x (.cons y .nil) => .subst (pattern x) (pattern y)

def patterns : {as : List (MetaArity (typedSignature r))} → {Γ : List ValueSort} →
    Args (Scoped r v) as Γ → List Pattern
  | _, _, .nil => []
  | _, _, .cons x xs => pattern x :: patterns xs
end

private theorem position {Γ : List ValueSort} {s : ValueSort} (i : Var Γ s) :
    natOfUnitVar (mapVar (fun _ : ValueSort => ()) s i) = variableIndex i := by
  induction i with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

private theorem lift_position {Γ : List ValueSort} {Δ : List Unit}
    (ν : VarMap (fun _ : ValueSort => ()) Γ Δ)
    (same : ∀ s (i : Var Γ s), natOfUnitVar (ν _ i) = variableIndex i) (bs : List ValueSort) :
    ∀ s (i : Var (bs ++ Γ) s),
      natOfUnitVar (liftVarMap (fun _ : ValueSort => ()) ν bs _ i) = variableIndex i := by
  induction bs with
  | nil => exact same
  | cons _ _ ih =>
    intro s i
    cases i with
    | zero => rfl
    | succ j => exact congrArg Nat.succ (ih _ j)

mutual
private theorem read_term :
    ∀ {Γ : List ValueSort} {Δ : List Unit} (ν : VarMap p.forget.sortMap Γ Δ),
      (∀ s (i : Var Γ s), natOfUnitVar (ν _ i) = variableIndex i) →
      ∀ {s : ValueSort} (x : Term (Scoped r v) Γ s),
        readbackTerm (p.forget.toDerived.mapTerm (names r v) ν x) = pattern x
  | _, _, _, same, _, .var i => congrArg Pattern.bvar (same _ i)
  | _, _, _, _, _, .op (.inr (.mk _)) _ => rfl
  | _, _, ν, same, _, .op (.inl op) xs => by
    erw [p.forget.mapTerm_toDerived (names r v) ν op xs, readback_op_unit, read_args ν same xs]
    cases op with
    | ctor | coll => rfl
    | lam | mlam => match xs with | .cons _ .nil => rfl
    | subst => match xs with | .cons _ (.cons _ .nil) => rfl

private theorem read_args :
    ∀ {as : List (MetaArity (typedSignature r))} {Γ : List ValueSort} {Δ : List Unit}
      (ν : VarMap p.forget.sortMap Γ Δ),
      (∀ s (i : Var Γ s), natOfUnitVar (ν _ i) = variableIndex i) →
      ∀ (xs : Args (Scoped r v) as Γ),
        readbackArgs (p.forget.toDerived.mapArgs (names r v) ν xs) = patterns xs
  | _, _, _, _, _, .nil => rfl
  | _, _, _, ν, same, .cons (bs := bs) x xs =>
    congrArg₂ List.cons (read_term _ (lift_position ν same bs) x) (read_args ν same xs)
end

variable {Γ : List ValueSort} {s : ValueSort}

theorem read_forget (x : Term (Scoped r v) Γ s) :
    readbackTerm (act p.forget.toDerived x) = pattern x :=
  read_term p (mapVar p.forget.sortMap) (fun _ => position) x

private theorem size_args {Δ : Ctx (aritySignature a)} :
    ∀ {as : List (MetaArity (aritySignature a))}
      (xs : Args (signature (aritySignature a) (fvarDecl a)) as Δ), (readbackArgs xs).length = as.length
  | _, .nil => rfl
  | _, .cons _ xs => congrArg Nat.succ (size_args xs)

private def MatchesArity (a calls : List (String × Nat)) :=
  ∀ c n k, (c, n) ∈ calls → (c, k) ∈ a → n = k

private theorem append {xs ys : List (String × Nat)}
    (left : MatchesArity a xs) (right : MatchesArity a ys) : MatchesArity a (xs ++ ys) :=
  fun c n k mem hk => (List.mem_append.mp mem).elim
    (fun hx => left c n k hx hk) (fun hy => right c n k hy hk)

mutual
private theorem formed_term : ∀ {Δ : Ctx (aritySignature a)} {s : (aritySignature a).Srt}
    (x : Term (signature (aritySignature a) (fvarDecl a)) Δ s),
    ArityWellFormed a (readbackTerm x)
  | _, (), .var _ | _, (), .op (.inr (.mk _)) _ => fun _ _ _ mem => nomatch mem
  | _, (), .op (.inl (.apply _ n ok)) xs => by
    intro c l k mem hk
    rcases List.mem_cons.mp mem with eq | inner
    · cases eq
      have len : (readbackArgs xs).length = n :=
        (size_args xs).trans (List.length_replicate (n := n))
      exact len.trans (ok _ hk)
    · exact formed_args xs _ _ _ inner hk
  | _, (), .op (.inl (.collection _ _ _)) xs => formed_args xs
  | _, (), .op (.inl (.lambda _)) (.cons x .nil) => formed_term x
  | _, (), .op (.inl (.multiLambda _ _)) (.cons x .nil) => formed_term x
  | _, (), .op (.inl .subst) (.cons x (.cons y .nil)) => append (formed_term x) (formed_term y)

private theorem formed_args : ∀ {as : List (MetaArity (aritySignature a))} {Δ : Ctx (aritySignature a)}
    (xs : Args (signature (aritySignature a) (fvarDecl a)) as Δ), MatchesArity a (allAppliesList (readbackArgs xs))
  | _, _, .nil => fun _ _ _ mem => nomatch mem
  | _, _, .cons x xs => append (formed_term x) (formed_args xs)
end

include p in
/-- A typed input always passes the arity check, including at interior
applications. This uses compatibility of the grammar with the table. -/
theorem formed (x : Term (Scoped r v) Γ s) : ArityWellFormed a (pattern x) := by
  rw [← read_forget p x]
  exact formed_term (act p.forget.toDerived x)

private theorem read_congr {Γ Δ : List Unit}
    {x : Term (signature (aritySignature b) (fvarDecl b)) Γ ()}
    {y : Term (signature (aritySignature b) (fvarDecl b)) Δ ()}
    (ctx : Γ = Δ) (same : HEq x y) : readbackTerm x = readbackTerm y := by
  subst Δ
  rw [eq_of_heq same]

variable {p q F G}

theorem OnGenerators.readback (h : OnGenerators p q F G) {f : Pattern → Pattern}
    (real : RealizesPattern G f) (x : Term (Scoped r v) Γ s) :
    pattern (v := F.sortMap ∘ v) (act F x) = f (pattern x) := by
  have same := read_congr (b := b) (h.contexts Γ) (h.term x)
  have atPos : ∀ i : Var (Γ.map p.forget.sortMap) (),
      natOfUnitVar (mapVar G.sortMap () i) = natOfUnitVar i := by
    rw [real.1]
    exact natOfUnitVar_mapVar_id
  exact (read_forget q (v := F.sortMap ∘ v) (act F x)).symm.trans <| same.trans <|
    (real.2 (mapVar G.sortMap) atPos (act p.forget.toDerived x)).trans (congrArg f (read_forget p x))

theorem OnGenerators.applyErased_eq (h : OnGenerators p q F G) {f : Pattern → Pattern}
    (real : RealizesPattern G f) (x : Term (Scoped r v) Γ s) :
    applyErased G (pattern x) = .ok (pattern (v := F.sortMap ∘ v) (act F x)) := by
  rw [h.readback real x, real.applyErased_of_wf (formed p x)]

/-- How the type action on a rule context acts on its three sorts of slots. -/
def valueMap (m : TypeExpr → TypeExpr) : ValueSort → ValueSort
  | .expr t => .expr (m t)
  | .abs d t => .abs (m d) (m t)
  | .multiAbs d t => .multiAbs (m d) (m t)

structure OnSorts (I : SourceInterpretation r t a b) : Prop where
  base : ∀ n, I.sortMap (.base n) = .base (I.sortNameMap n)
  slots : I.typed.sortMap = valueMap I.sortMap

variable {I : SourceInterpretation r t a b} {f : Pattern → Pattern}

theorem OnGenerators.sorted (h : OnGenerators p q I.typed I.erased) (sorts : OnSorts I)
    (real : RealizesPattern I.erased f) (x : Term (Scoped r v) Γ s) :
    ∃ y : Term (Scoped t (valueMap I.sortMap ∘ v)) (Γ.map (valueMap I.sortMap)) (valueMap I.sortMap s),
      HEq y (act I.typed x) ∧ pattern y = f (pattern x) ∧
      I.applyPattern (pattern x) = .ok (pattern y) := by
  rw [← sorts.slots]
  exact ⟨act I.typed x, HEq.rfl, h.readback real x, h.applyErased_eq real x⟩

/-- The result inhabits the category named by the export, over the ordered
image of the original context, even when two source sorts are identified. -/
theorem OnGenerators.exported (h : OnGenerators p q I.typed I.erased) (sorts : OnSorts I)
    (real : RealizesPattern I.erased f) {n : String} (x : Term (Scoped r v) Γ (.expr (.base n))) :
    ∃ y : Term (Scoped t (valueMap I.sortMap ∘ v)) (Γ.map (valueMap I.sortMap))
        (.expr (.base (I.sortNameMap n))),
      HEq y (act I.typed x) ∧ pattern y = f (pattern x) ∧
      I.applyPattern (pattern x) = .ok (pattern y) := by
  rw [← sorts.base]
  exact h.sorted sorts real x

end Patterns

#print axioms OnGenerators.iff_square
#print axioms OnGenerators.iff_templates
#print axioms OnGenerators.comp
#print axioms OnGenerators.image
#print axioms OnGenerators.ofRename
#print axioms OnGenerators.ofImport
#print axioms OnGenerators.applyErased_eq
#print axioms OnGenerators.exported

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations
