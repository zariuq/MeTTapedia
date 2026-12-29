module

public import Mettapedia.Languages.Lean.Spec.EnvironmentViews
public import Mettapedia.Languages.Lean.Spec.JudgmentSupport
public import Mettapedia.Languages.Lean.Spec.AdmissionTransport
public import Mathlib.Logic.Equiv.Basic

/-!
# Renaming the constants of an environment

A map `f` on names renames a term: its constants, and the structure names that its projections carry
(`Expr.rename`). It renames records, equations and contexts with it. An environment is a target
along `f` if it shows, under the new names, at least what the source shows: every equation, and
every constant in full or by its statement (`Env.Renames`).

* **Renaming carries judgments** (`TypedDefEq.rename`). Every judgment of the source holds, renamed,
  in the target. The map may give two constants one name. A constant that the source shows only by
  its statement may become any constant with that statement, so an axiom may become a theorem, and a
  source with a consistent target is consistent (`Env.Renames.consistent`). One condition concerns
  literals. They are terms of the types called `Nat` and `String`, so `f` keeps those names, and the
  names of the constructor forms of literals, where the source declares them (`Env.KeepsLiterals`).
* **A permutation of names changes no judgment** (`TypedDefEq.rename_iff`).
* **A value is checked once** (`TypedDeclStep.rename_iff`). A theorem or a safe definition admitted
  in the source is admitted in the target, renamed, exactly when its new name is free there. A list
  of theorems and safe definitions, each used by later ones, moves as a whole
  (`TypedDeclStep.Sequence.rename`). Blocks of inductive types are not covered: the names of their
  recursors are generated, and a renaming would have to respect that.

Examples (`RenamingControl`): two propositions with one new name (`identified`); a pair type under a
new name, with its projections (`renamed_pair`); a constant without a target, whose judgment is lost
(`undeclared`); and a judgment of the target that the source does not have (`converse_fails`).

## Literature

A map of constants that respects their declarations is a signature morphism (Harper, Sannella and
Tarlecki, *Structured theory presentations and logic representations*, Annals of Pure and Applied
Logic 67, 1994). That a judgment is invariant under permutations of names, and depends on finitely
many of them, is the point of view of nominal sets (Gabbay and Pitts, *A new approach to abstract
syntax with variable binding*, Formal Aspects of Computing 13, 2002).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

variable {f g : Name → Name}

/-! ## 1. Terms -/

namespace Expr

/-- The term with `f c` for every constant `c`, and for the structure name of every projection. -/
def rename (f : Name → Name) : Expr → Expr
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const c ls => .const (f c) ls
  | .app a b => .app (a.rename f) (b.rename f)
  | .lam A b => .lam (A.rename f) (b.rename f)
  | .forallE A b => .forallE (A.rename f) (b.rename f)
  | .letE A v b => .letE (A.rename f) (v.rename f) (b.rename f)
  | .lit l => .lit l
  | .proj c i s => .proj (f c) i (s.rename f)

theorem rename_id (e : Expr) : e.rename id = e := by
  induction e <;> simp_all only [rename, id]

theorem rename_rename (e : Expr) : (e.rename f).rename g = e.rename (g ∘ f) := by
  induction e <;> simp_all only [rename, Function.comp]

theorem rename_liftN (e : Expr) (n k : Nat) :
    (e.liftN n k).rename f = (e.rename f).liftN n k := by
  induction e generalizing k with
  | bvar i =>
    show ((Expr.bvar i).liftN n k).rename f = (Expr.bvar i).liftN n k
    rw [liftN_bvar]; rfl
  | sort | const | lit => rfl
  | app _ _ l r | lam _ _ l r | forallE _ _ l r => simp only [liftN, rename, l, r]
  | letE _ _ _ l m r => simp only [liftN, rename, l, m, r]
  | proj _ _ _ s => simp only [liftN, rename, s]

theorem rename_inst (e a : Expr) (k : Nat) :
    (e.inst a k).rename f = (e.rename f).inst (a.rename f) k := by
  induction e generalizing k with
  | bvar i =>
    show ((Expr.bvar i).inst a k).rename f = (Expr.bvar i).inst (a.rename f) k
    rw [inst_bvar, inst_bvar]
    split
    · rfl
    split
    · exact rename_liftN ..
    · rfl
  | sort | const | lit => rfl
  | app _ _ l r | lam _ _ l r | forallE _ _ l r => simp only [inst, rename, l, r]
  | letE _ _ _ l m r => simp only [inst, rename, l, m, r]
  | proj _ _ _ s => simp only [inst, rename, s]

theorem rename_instL (e : Expr) (ls : List VLevel) :
    (e.instL ls).rename f = (e.rename f).instL ls := by
  induction e <;> simp_all only [instL, rename]

theorem rename_appN (e : Expr) (as : List Expr) :
    (e.appN as).rename f = (e.rename f).appN (as.map (rename f)) :=
  appN_hom (rename f) (fun _ _ => rfl) e as

theorem rename_forallTel (Δ : List Expr) (B : Expr) :
    (forallTel Δ B).rename f = forallTel (Δ.map (rename f)) (B.rename f) := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => simp only [forallTel_cons, rename, ih, List.map_cons]

theorem hasLooseBVar_rename (e : Expr) (k : Nat) :
    (e.rename f).hasLooseBVar k = e.hasLooseBVar k := by
  induction e generalizing k <;> simp_all only [rename, hasLooseBVar]

theorem levelWF_rename (e : Expr) (U : Nat) : (e.rename f).LevelWF U ↔ e.LevelWF U := by
  induction e <;> simp_all only [rename, LevelWF]

theorem closedN_rename (e : Expr) (k : Nat) : (e.rename f).ClosedN k ↔ e.ClosedN k := by
  induction e generalizing k <;> simp_all only [rename, ClosedN]

end Expr

/-! ## 2. Records, equations and contexts -/

/-- The computation rule with its constructor and its right side renamed. -/
def RecRule.rename (f : Name → Name) (r : RecRule) : RecRule :=
  ⟨f r.ctor, r.nfields, r.rhs.rename f⟩

/-- The record with its own name, and every name in it, renamed. -/
def ConstInfo.rename (f : Name → Name) : ConstInfo → ConstInfo
  | .axiomInfo n u t b => .axiomInfo (f n) u (t.rename f) b
  | .defnInfo n u t v s => .defnInfo (f n) u (t.rename f) (v.rename f) s
  | .thmInfo n u t v => .thmInfo (f n) u (t.rename f) (v.rename f)
  | .opaqueInfo n u t v b => .opaqueInfo (f n) u (t.rename f) (v.rename f) b
  | .quotInfo n u t k => .quotInfo (f n) u (t.rename f) k
  | .inductInfo n u t p i m all ctors r x b =>
    .inductInfo (f n) u (t.rename f) p i m (all.map f) (ctors.map f) r x b
  | .ctorInfo n u t I c p m b => .ctorInfo (f n) u (t.rename f) (f I) c p m b
  | .recInfo n u t all p i m k rules a b =>
    .recInfo (f n) u (t.rename f) (all.map f) p i m k (rules.map (·.rename f)) a b

/-- The equation with its two sides and its type renamed. -/
def Equation.rename (f : Name → Name) (df : Equation) : Equation :=
  ⟨df.uvars, df.lhs.rename f, df.rhs.rename f, df.type.rename f, df.isUnsafe⟩

/-- The local declaration with its type and value renamed. -/
def LocalDecl.rename (f : Name → Name) : LocalDecl → LocalDecl
  | .cdecl A => .cdecl (A.rename f)
  | .ldecl A v => .ldecl (A.rename f) (v.rename f)

theorem RecRule.rename_rename (r : RecRule) : (r.rename f).rename g = r.rename (g ∘ f) := by
  simp only [RecRule.rename, Expr.rename_rename, Function.comp]

theorem RecRule.rename_id (r : RecRule) : r.rename id = r := by
  simp only [RecRule.rename, Expr.rename_id, id]

theorem Equation.rename_rename (df : Equation) :
    (df.rename f).rename g = df.rename (g ∘ f) := by
  simp only [Equation.rename, Expr.rename_rename]

theorem Equation.rename_id (df : Equation) : df.rename id = df := by
  simp only [Equation.rename, Expr.rename_id]

theorem LocalDecl.rename_rename (d : LocalDecl) :
    (d.rename f).rename g = d.rename (g ∘ f) := by
  cases d <;> simp only [LocalDecl.rename, Expr.rename_rename]

theorem LocalDecl.rename_id (d : LocalDecl) : d.rename id = d := by
  cases d <;> simp only [LocalDecl.rename, Expr.rename_id]

namespace ConstInfo

variable (ci : ConstInfo)

theorem rename_rename : (ci.rename f).rename g = ci.rename (g ∘ f) := by
  cases ci <;> simp [rename, Expr.rename_rename, RecRule.rename_rename]

theorem rename_id : ci.rename id = ci := by
  cases ci <;> simp [rename, Expr.rename_id, RecRule.rename_id]

@[simp] theorem name_rename : (ci.rename f).name = f ci.name := by cases ci <;> rfl
@[simp] theorem uvars_rename : (ci.rename f).uvars = ci.uvars := by cases ci <;> rfl
@[simp] theorem type_rename : (ci.rename f).type = ci.type.rename f := by cases ci <;> rfl
@[simp] theorem deltaValue?_rename :
    (ci.rename f).deltaValue? = ci.deltaValue?.map (Expr.rename f) := by cases ci <;> rfl

theorem constAllowed_rename (s : DefinitionSafety) :
    constAllowed s (ci.rename f) ↔ constAllowed s ci := by
  cases ci with
  | defnInfo _ _ _ _ t => cases t <;> rfl
  | _ => rfl

end ConstInfo

theorem LocalTyLookup.rename {Γ : List LocalDecl} {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) :
    LocalTyLookup (Γ.map (·.rename f)) i (A.rename f) := by
  induction h with
  | zeroC => rw [Expr.lift, Expr.rename_liftN]; exact .zeroC
  | zeroL => rw [Expr.lift, Expr.rename_liftN]; exact .zeroL
  | succ _ ih => rw [Expr.lift, Expr.rename_liftN]; exact ih.succ

theorem LocalValLookup.rename {Γ : List LocalDecl} {i : Nat} {v A : Expr}
    (h : LocalValLookup Γ i v A) :
    LocalValLookup (Γ.map (·.rename f)) i (v.rename f) (A.rename f) := by
  induction h with
  | zero => rw [Expr.lift, Expr.lift, Expr.rename_liftN, Expr.rename_liftN]; exact .zero
  | succ _ ih => rw [Expr.lift, Expr.lift, Expr.rename_liftN, Expr.rename_liftN]; exact ih.succ

/-! ## 3. Judgments -/

/-- The type of a natural-number literal and the constants of its constructor form. -/
def natLitNames : List Name := [natName, natZeroName, natSuccName]

/-- The type of a string literal and the constants of its constructor form. -/
def strLitNames : List Name :=
  [stringName, stringOfListName, listConsName, listNilName, charName, charOfNatName]

/-- `f` keeps the names that a literal refers to, for the literals whose type `E` declares. -/
structure Env.KeepsLiterals (f : Name → Name) (E : Env) : Prop where
  nat : E.lookup natName = some natInductInfo → ∀ c ∈ natLitNames, f c = c
  string : E.lookup stringName ≠ none → ∀ c ∈ strLitNames, f c = c

namespace Env.KeepsLiterals

theorem of_fixed (fixed : ∀ c ∈ natLitNames ++ strLitNames, f c = c) (E : Env) :
    E.KeepsLiterals f :=
  ⟨fun _ c hc => fixed c (List.mem_append_left _ hc),
    fun _ c hc => fixed c (List.mem_append_right _ hc)⟩

theorem of_le {E E' : Env} (h : E'.KeepsLiterals f) (le : E.LE E') : E.KeepsLiterals f where
  nat found := h.nat (le.lookup found)
  string found := h.string fun none => by
    obtain ⟨ci, hc⟩ := Option.ne_none_iff_exists'.mp found
    rw [le.lookup hc] at none
    cases none

end Env.KeepsLiterals

/-- `E'` with the equations `eqs'` shows, under the names given by `f`, at least what `E` with
`eqs` shows: every constant, in full or by its statement, and every equation. -/
structure Env.Renames (f : Name → Name) (E : Env) (eqs : Equation → Prop) (E' : Env)
    (eqs' : Equation → Prop) : Prop where
  constant : ∀ {c shown}, E.lookup c = some shown →
    ∃ ci, E'.lookup (f c) = some ci ∧ (shown.rename f).ShownOf ci
  equation : ∀ {df}, eqs df → eqs' (df.rename f)
  literals : E.KeepsLiterals f

variable {ext : Bool} {pg : ProjGuardPolicy} {E E' : Env} {eqs eqs' : Equation → Prop} {U : Nat}
  {safety : DefinitionSafety} {Γ : List LocalDecl} {a b A : Expr}

namespace Env.Renames

/-- A constant shown as more than a statement has its renamed record in the target. -/
theorem full (h : Env.Renames f E eqs E' eqs') {c : Name} {shown : ConstInfo}
    (found : E.lookup c = some shown) (more : ∀ n U t b, shown ≠ .axiomInfo n U t b) :
    E'.lookup (f c) = some (shown.rename f) := by
  obtain ⟨ci, hc, s⟩ := h.constant found
  generalize same : shown.rename f = r at s ⊢
  cases s with
  | all => exact hc
  | statement => cases shown <;> first | exact absurd rfl (more _ _ _ _) | cases same

/-- A constant that a judgment may use has a target that it may use, with the renamed type. -/
theorem allowed (h : Env.Renames f E eqs E' eqs') {c : Name} {shown : ConstInfo}
    (found : E.lookup c = some shown) (ok : constAllowed safety shown) :
    ∃ ci, E'.lookup (f c) = some ci ∧ constAllowed safety ci ∧ ci.uvars = shown.uvars ∧
      ci.type = shown.type.rename f := by
  obtain ⟨ci, hc, s⟩ := h.constant found
  have ok' := (ConstInfo.constAllowed_rename (f := f) shown safety).mpr ok
  have size := shown.uvars_rename (f := f)
  have type := shown.type_rename (f := f)
  generalize shown.rename f = r at s ok' size type
  cases s with
  | all => exact ⟨_, hc, ok', size, type⟩
  | statement _ _ allowed => exact ⟨_, hc, allowed _ ok', size, type⟩

end Env.Renames

private theorem fixed_natLit (h : ∀ c ∈ natLitNames, f c = c) (n : Nat) :
    (natLitToConstructor n).rename f = natLitToConstructor n := by
  have zero := h natZeroName (by simp [natLitNames])
  have succ := h natSuccName (by simp [natLitNames])
  cases n <;> simp only [natLitToConstructor, Expr.rename, zero, succ]

private theorem fixed_strLit (h : ∀ c ∈ strLitNames, f c = c) (s : String) :
    (strLitToConstructor s).rename f = strLitToConstructor s := by
  have chars (cs : List Char) :
      (charListToConstructor cs).rename f = charListToConstructor cs := by
    have cons := h listConsName (by simp [strLitNames])
    have nil := h listNilName (by simp [strLitNames])
    have char := h charName (by simp [strLitNames])
    have ofNat := h charOfNatName (by simp [strLitNames])
    unfold charListToConstructor
    induction cs with
    | nil => simp only [List.foldr_nil, Expr.rename, nil, char]
    | cons c cs ih => simp only [List.foldr_cons, Expr.rename, cons, char, ofNat, ih]
  have ofList := h stringOfListName (by simp [strLitNames])
  simp only [strLitToConstructor, Expr.rename, ofList, chars]

theorem Expr.arity?_rename (f : Name → Name) (n : Nat) (T : Expr) :
    (T.rename f).arity? n = (T.arity? n).map fun p => (p.1.map (Expr.rename f), p.2) := by
  have peel : ∀ (n : Nat) (T : Expr), (T.rename f).peelForall n =
      (T.peelForall n).map fun p => (p.1.map (Expr.rename f), p.2.rename f) := by
    intro n
    induction n with
    | zero => intro T; rfl
    | succ n ih =>
      intro T
      cases T <;> simp only [Expr.rename, Expr.peelForall, Option.map_none]
      rw [ih, Option.map_map, Option.map_map]
      rfl
  rw [Expr.arity?, Expr.arity?, peel]
  rcases T.peelForall n with - | ⟨Δ, B⟩
  · rfl
  · cases B <;> rfl

theorem Expr.ArityForm.rename {T : Expr} {uvars n : Nat} {Δ : List Expr} {l : VLevel}
    (h : T.ArityForm uvars n Δ l) (f : Name → Name) :
    (T.rename f).ArityForm uvars n (Δ.map (Expr.rename f)) l := by
  have image : (Expr.forallTel Δ (.sort l)).rename f =
      Expr.forallTel (Δ.map (Expr.rename f)) (.sort l) := Expr.rename_forallTel ..
  refine ⟨by simpa using h.length, ?_⟩
  rcases h.form with rfl | ⟨hidden, closed, levels⟩
  · exact .inl image
  · refine .inr ⟨by rw [Expr.arity?_rename, hidden]; rfl, ?_, ?_⟩ <;> rw [← image]
    · exact (Expr.closedN_rename _ _).mpr closed
    · exact (Expr.levelWF_rename _ _).mpr levels

/-- **Renaming carries judgments**: what the source derives, the target derives of the renamed
terms, in the renamed context. -/
theorem TypedDefEq.rename (h : Env.Renames f E eqs E' eqs')
    (H : TypedDefEq ext pg E eqs U safety Γ a b A) :
    TypedDefEq ext pg E' eqs' U safety (Γ.map (·.rename f)) (a.rename f) (b.rename f)
      (A.rename f) := by
  have mapped (xs : List Expr) (k : Nat) :
      (xs.map (Expr.rename f)).getD k (.sort .zero) = (xs.getD k (.sort .zero)).rename f :=
    getD_map_fix (Expr.rename f) xs _ rfl k
  have fields (params : List Expr) (tn : Name) (i : Nat) (s : Expr) :
      (params ++ (List.range i).map (fun j => Expr.proj tn j s)).map (Expr.rename f) =
        params.map (Expr.rename f) ++
          (List.range i).map (fun j => Expr.proj (f tn) j (s.rename f)) := by
    simp only [List.map_append, List.map_map, Function.comp_def, Expr.rename]
  induction H with
  | bvar h => exact .bvar h.rename
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨ci, hc, ok, size, type⟩ := h.allowed h1 h2
    rw [Expr.rename_instL, ← type]
    exact .constDF hc ok (by rwa [type, size, Expr.levelWF_rename]) h4 h5 (by rwa [size]) h7
  | appDF _ _ ihf iha => rw [Expr.rename_inst]; exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => rw [Expr.rename_inst, Expr.rename_inst]; exact .beta ihe iha
  | eta _ ihe =>
    have step := TypedDefEq.eta ihe
    rwa [Expr.lift, ← Expr.rename_liftN] at step
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | @delta _ c ci val ls h1 h2 h3 h4 h5 h6 h7 =>
    have found := h.full h1 (by rintro _ _ _ _ rfl; cases h3)
    rw [Expr.rename_instL, Expr.rename_instL, ← ConstInfo.type_rename]
    exact .delta found ((ConstInfo.constAllowed_rename ci _).mpr h2)
      (by rw [ConstInfo.deltaValue?_rename, h3]; rfl)
      (by rwa [ConstInfo.type_rename, ConstInfo.uvars_rename, Expr.levelWF_rename])
      (by rwa [ConstInfo.uvars_rename, Expr.levelWF_rename]) h6 (by rwa [ConstInfo.uvars_rename])
  | extra h1 h2 h3 h4 h5 h6 h7 =>
    rw [Expr.rename_instL, Expr.rename_instL, Expr.rename_instL]
    exact .extra (h.equation h1) h2 ((Expr.levelWF_rename _ _).mpr h3)
      ((Expr.levelWF_rename _ _).mpr h4) ((Expr.levelWF_rename _ _).mpr h5) h6 h7
  | bvarZeta h1 h2 => exact .bvarZeta h1 h2.rename
  | letDF h _ _ _ ihA ihv ihb => rw [Expr.rename_inst]; exact .letDF h ihA ihv ihb
  | zeta h _ _ ihv ihb => rw [Expr.rename_inst, Expr.rename_inst]; exact .zeta h ihv ihb
  | natLitDF hx hn _ ih =>
    have same := h.literals.nat hn
    have name := same natName (by simp [natLitNames])
    have zero := same natZeroName (by simp [natLitNames])
    have succ := same natSuccName (by simp [natLitNames])
    have found := h.full hn nofun
    simp only [natInductInfo, ConstInfo.rename, Expr.rename, List.map_cons, List.map_nil, name,
      zero, succ] at found
    simp only [fixed_natLit same, Expr.rename, name] at ih ⊢
    exact .natLitDF hx found ih
  | strLitDF hx hs _ ih =>
    obtain ⟨shown, h1, h2⟩ := hs
    have same := h.literals.string (by rw [h1]; nofun)
    have name := same stringName (by simp [strLitNames])
    obtain ⟨ci, hc, ok, -⟩ := h.allowed h1 h2
    simp only [fixed_strLit same, Expr.rename, name] at ih hc ⊢
    exact .strLitDF hx ⟨ci, hc, ok⟩ ih
  | @projDF Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ i ls params indices s₁ _ _ fieldTy ΓT ΔC lT vT BC rTys
      stepDoms stepBodies finalBody hext hl hlc hΓT _ hΔC hi hparams hindices hls1 hls2 hlsScope
      hctorScope _ _ hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihT ihsort ihs ihdep ihfield =>
    have type := h.full hl nofun
    have ctor := h.full hlc nofun
    simp only [ConstInfo.rename, Expr.rename_forallTel, List.map_cons, List.map_nil] at type ctor
    simp only [Expr.rename_appN, List.map_append, Expr.rename] at ihsort ihs
    refine .projDF (vT := vT) (rTys := rTys.map (Expr.rename f)) (stepDoms := stepDoms.map (Expr.rename f))
      (stepBodies := stepBodies.map (Expr.rename f)) (finalBody := finalBody.rename f)
      hext type ctor (hΓT.rename f) (fun hidden => ?_) (by simpa using hΔC) hi
      (by simpa using hparams)
      (by simpa using hindices) hls1 hls2 hlsScope
      (by rwa [← Expr.rename_forallTel, Expr.levelWF_rename]) ihsort ihs (by simpa using hrTys)
      (by simpa using hstepDoms) (by simpa using hstepBodies) ?_ ?_ ?_ ?_ ?_ ihfield hallowed
    · rw [Expr.arity?_rename, Option.map_eq_none_iff] at hidden
      have step := ihT hidden
      rwa [Expr.rename_instL, Expr.rename_instL, Expr.rename_forallTel] at step
    · rw [List.getElem?_map, hr0, Option.map_some, Expr.rename_instL, Expr.rename_forallTel]
    · intro k
      rw [List.getElem?_map, hsteps k, mapped, mapped]; rfl
    · intro k
      rw [List.getElem?_map, hrnext k, Option.map_some, Expr.rename_inst, ← mapped, ← mapped,
        fields]
    · intro k hk hn dep
      rw [mapped, Expr.hasLooseBVar_rename] at dep
      rw [mapped]
      exact ihdep k hk hn dep
    · rw [List.getElem?_map, hfinal]; rfl
  | @projBeta Γ tn _ _ _ _ _ _ _ _ _ _ _ _ _ i ls args fieldTy val ΔC BC aTys aDoms aBodies
      hext hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext _ _ _
      ihargs ih1 ih2 =>
    have type := h.full hl nofun
    have ctor := h.full hlc nofun
    simp only [ConstInfo.rename, Expr.rename_forallTel, List.map_cons, List.map_nil] at type ctor
    simp only [Expr.rename_appN, Expr.rename] at ih1 ⊢
    refine .projBeta (aTys := aTys.map (Expr.rename f)) (aDoms := aDoms.map (Expr.rename f))
      (aBodies := aBodies.map (Expr.rename f)) hext type ctor
      (by simpa using hΔC) hls hi (by simpa using hargs) (by rw [List.getElem?_map, hval]; rfl)
      (by simpa using haTys) (by simpa using haDoms) (by simpa using haBodies) ?_ ?_ ?_ ?_ ih1 ih2
    · rw [List.getElem?_map, ha0, Option.map_some, Expr.rename_instL, Expr.rename_forallTel]
    · intro k
      rw [List.getElem?_map, hasteps k, mapped, mapped]; rfl
    · intro k
      rw [List.getElem?_map, hanext k, Option.map_some, Expr.rename_inst, mapped, mapped]
    · intro k
      rw [mapped, mapped]
      exact ihargs k
  | structEta hext hl hlc hΔC hls hparams _ _ ihe ihs =>
    have type := h.full hl nofun
    have ctor := h.full hlc nofun
    simp only [ConstInfo.rename, Expr.rename_forallTel, List.map_cons, List.map_nil] at type ctor
    simp only [Expr.rename_appN, fields, Expr.rename] at ihe ihs ⊢
    exact .structEta hext type ctor (by simpa using hΔC) hls
      (by simpa using hparams) ihe ihs

/-- `False := ∀ p : Prop, p` mentions no constant, so an environment that can be renamed into a
consistent one is consistent. -/
theorem Env.Renames.consistent (h : Env.Renames f E eqs E' eqs')
    (sound : ¬ ∃ e, TypedHasType ext pg E' eqs' U safety [] e falseExpr) :
    ¬ ∃ e, TypedHasType ext pg E eqs U safety [] e falseExpr :=
  fun ⟨e, proof⟩ => sound ⟨e.rename f, proof.rename h⟩

/-! ## 4. Permutations -/

/-- The environment that declares `π c` as `E` declares `c`. -/
def Env.rename (π : Equiv.Perm Name) (E : Env) : Env :=
  ⟨fun c => (E.lookup (π.symm c)).map (·.rename π), E.quotInit⟩

/-- **A permutation of names changes no judgment**, if the names that literals refer to stay. -/
theorem TypedDefEq.rename_iff (π : Equiv.Perm Name)
    (fixed : ∀ c ∈ natLitNames ++ strLitNames, π c = c) :
    TypedDefEq ext pg (E.rename π) (fun df => eqs (df.rename π.symm)) U safety
        (Γ.map (·.rename π)) (a.rename π) (b.rename π) (A.rename π) ↔
      TypedDefEq ext pg E eqs U safety Γ a b A := by
  have undo : ⇑π.symm ∘ ⇑π = id := π.symm_comp_self
  constructor
  · intro H
    have back : Env.Renames π.symm (E.rename π) (fun df => eqs (df.rename π.symm)) E eqs := by
      refine ⟨fun found => ?_, id, .of_fixed (fun c hc => ?_) _⟩
      · obtain ⟨ci, hc, rfl⟩ := Option.map_eq_some_iff.mp found
        exact ⟨ci, hc, by rw [ConstInfo.rename_rename, undo, ConstInfo.rename_id]; exact .all ci⟩
      · exact (Equiv.symm_apply_eq π).mpr (fixed c hc).symm
    have term (e : Expr) : (e.rename π).rename π.symm = e := by
      rw [Expr.rename_rename, undo, Expr.rename_id]
    have decl (d : LocalDecl) : (d.rename π).rename π.symm = d := by
      rw [LocalDecl.rename_rename, undo, LocalDecl.rename_id]
    simpa only [List.map_map, Function.comp_def, term, decl, List.map_id'] using H.rename back
  · refine TypedDefEq.rename ⟨fun {c ci} found => ⟨ci.rename π, ?_, .all _⟩, fun {df} law => ?_,
      .of_fixed fixed E⟩
    · simp only [Env.rename, Equiv.symm_apply_apply, found, Option.map_some]
    · rwa [Equation.rename_rename, undo, Equation.rename_id]

/-! ## 5. Checked values -/

/-- What admission establishes of a theorem or a safe definition besides its name: the scope of its
universe parameters, a sort `u` of its type, which is `Prop` for a theorem, and the type of its
value `v`. -/
structure ConstInfo.Checks (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (ci : ConstInfo) (v : Expr) (u : VLevel) : Prop where
  value : ci.deltaValue? = some v
  safe : constAllowed .safe ci
  typeScope : ci.type.LevelWF ci.uvars
  valueScope : v.LevelWF ci.uvars
  type : TypedHasType ext pg E eqs ci.uvars .safe [] ci.type (.sort u)
  proposition : ∀ {n U T w}, ci = .thmInfo n U T w → u ≈ .zero
  typed : TypedHasType ext pg E eqs ci.uvars .safe [] v ci.type

theorem ConstInfo.Checks.rename {ci : ConstInfo} {v : Expr} {u : VLevel}
    (h : Env.Renames f E eqs E' eqs') (checks : ci.Checks ext pg E eqs v u) :
    (ci.rename f).Checks ext pg E' eqs' (v.rename f) u where
  value := by rw [deltaValue?_rename, checks.value, Option.map_some]
  safe := (constAllowed_rename ci _).mpr checks.safe
  typeScope := by rw [type_rename, uvars_rename, Expr.levelWF_rename]; exact checks.typeScope
  valueScope := by rw [uvars_rename, Expr.levelWF_rename]; exact checks.valueScope
  type := by rw [type_rename, uvars_rename]; exact checks.type.rename h
  proposition same := by
    cases ci <;> simp only [ConstInfo.rename, reduceCtorEq] at same
    exact checks.proposition rfl
  typed := by rw [type_rename, uvars_rename]; exact checks.typed.rename h

namespace TypedDeclStep

variable {policy next : AxiomPolicy} {ci : ConstInfo}

private theorem checks {st st' : Env × (Equation → Prop)}
    (step : TypedDeclStep ext pg policy st st') (missing : st.1.lookup ci.name = none)
    (installed : st'.1.lookup ci.name = some ci) (safe : constAllowed .safe ci)
    (value : ci.deltaValue? ≠ none) :
    isQuotFamily ci.name = false ∧ ∃ v u, ci.Checks ext pg st.1 st.2 v u := by
  have absent : st.1.lookup ci.name ≠ some ci := by rw [missing]; exact nofun
  cases step with
  | addDef n _ _ v s u _ plain _ _ scopeT scopeV ht hv =>
    obtain rfl := (Env.lookup_extend_cases installed).resolve_right absent
    exact ⟨plain, v, u, rfl, safe, scopeT, scopeV, ht, nofun, hv⟩
  | addThm n _ _ v u _ plain scopeT scopeV ht prop hv =>
    obtain rfl := (Env.lookup_extend_cases installed).resolve_right absent
    exact ⟨plain, v, u, rfl, safe, scopeT, scopeV, ht, fun _ => prop, hv⟩
  | addAxiom | addOpaque =>
    obtain rfl := (Env.lookup_extend_cases installed).resolve_right absent
    exact absurd rfl value
  | addMutual _ _ _ _ unsafeBlock =>
    have mem := ((Env.lookup_foldl_extend installed).resolve_right absent).1
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
    exact absurd (constAllowed_defnInfo safe) unsafeBlock
  | addInductive b d =>
    have mem := ((Env.lookup_foldl_extend installed).resolve_right absent).1
    exact absurd (Block.blockInfos_noDelta d b ci mem) value
  | addQuot =>
    have mem := ((Env.addQuot_lookup_cases installed).resolve_right absent).1
    simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact absurd rfl value

/-- A theorem or a safe definition is admitted exactly when it checks, under a free name outside
the quotient's. -/
theorem value_iff (safe : constAllowed .safe ci) (value : ci.deltaValue? ≠ none) :
    TypedDeclStep ext pg policy (E, eqs) (E.extend ci, eqs) ↔
      E.lookup ci.name = none ∧ isQuotFamily ci.name = false ∧
        ∃ v u, ci.Checks ext pg E eqs v u := by
  refine ⟨fun step => ⟨step.fresh, step.checks step.fresh (E.lookup_extend_self ci) safe value⟩,
    fun ⟨free, plain, v, u, checks⟩ => ?_⟩
  cases ci with
  | defnInfo n U T w s =>
    obtain rfl := Option.some.inj checks.value
    obtain rfl := constAllowed_defnInfo safe
    exact .addDef n U T w .safe u free plain nofun nofun checks.typeScope checks.valueScope
      checks.type checks.typed
  | thmInfo n U T w =>
    obtain rfl := Option.some.inj checks.value
    exact .addThm n U T w u free plain checks.typeScope checks.valueScope checks.type
      (checks.proposition rfl) checks.typed
  | _ => exact absurd rfl value

/-- **A checked value is admitted under any free name.** A theorem or a safe definition that `E`
admits is admitted, renamed, by every environment that shows what `E` shows, exactly when the new
name is free there. The new name can be chosen, since `E` does not declare the old one. -/
theorem rename_iff (h : Env.Renames f E eqs E' eqs')
    (step : TypedDeclStep ext pg policy (E, eqs) (E.extend ci, eqs))
    (safe : constAllowed .safe ci) (value : ci.deltaValue? ≠ none)
    (plain : isQuotFamily (f ci.name) = false) :
    TypedDeclStep ext pg next (E', eqs') (E'.extend (ci.rename f), eqs') ↔
      E'.lookup (f ci.name) = none := by
  obtain ⟨-, -, v, u, checks⟩ := (value_iff safe value).mp step
  rw [value_iff ((ConstInfo.constAllowed_rename ci _).mpr safe)
    (by rw [(checks.rename h).value]; exact nofun), ConstInfo.name_rename]
  exact ⟨And.left, fun free => ⟨free, plain, _, _, checks.rename h⟩⟩

end TypedDeclStep

/-! ## 6. Developments -/

/-- After a constant is added on both sides, under its old name and under a free new one, the
extended target still shows what the extended source shows. -/
theorem Env.Renames.extend (h : Env.Renames f E eqs E' eqs') {ci : ConstInfo}
    (free : E'.lookup (f ci.name) = none) (literals : (E.extend ci).KeepsLiterals f) :
    Env.Renames f (E.extend ci) eqs (E'.extend (ci.rename f)) eqs' := by
  refine ⟨fun {c shown} found => ?_, h.equation, literals⟩
  by_cases same : c = ci.name
  · subst same
    obtain rfl := Option.some.inj ((E.lookup_extend_self ci).symm.trans found)
    exact ⟨ci.rename f, ci.name_rename (f := f) ▸ Env.lookup_extend_self _ _, .all _⟩
  · rw [Env.lookup_extend_ne _ _ same] at found
    obtain ⟨d, hd, s⟩ := h.constant found
    have le : E'.LE (E'.extend (ci.rename f)) := .extend (by rwa [ConstInfo.name_rename])
    exact ⟨d, le.lookup hd, s⟩

namespace TypedDeclStep

variable {policy next : AxiomPolicy}

/-- **A development moves along a renaming of what it starts from.** Theorems and safe definitions
that `E` admits in some order are admitted, renamed and in the same order, by every environment
that shows what `E` shows, if their new names are distinct and free there. -/
theorem Sequence.rename {records : List ConstInfo} (steps : Sequence ext pg policy E eqs records)
    (h : Env.Renames f E eqs E' eqs')
    (values : ∀ c ∈ records, constAllowed .safe c ∧ c.deltaValue? ≠ none)
    (literals : (records.foldl Env.extend E).KeepsLiterals f)
    (free : ∀ c ∈ records, E'.lookup (f c.name) = none ∧ isQuotFamily (f c.name) = false)
    (distinct : (records.map fun c => f c.name).Nodup) :
    Sequence ext pg next E' eqs' (records.map (·.rename f)) := by
  induction records generalizing E E' with
  | nil => rw [Sequence, List.map_nil, List.scanl_nil]; exact .singleton E'
  | cons c cs ih =>
    obtain ⟨step, rest⟩ := sequence_cons.mp steps
    obtain ⟨other, distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨⟨safe, value⟩, values⟩ := List.forall_mem_cons.mp values
    obtain ⟨⟨new, plain⟩, free⟩ := List.forall_mem_cons.mp free
    have grown : (E.extend c).KeepsLiterals f := literals.of_le (rest.history (.refl _)).le
    rw [List.map_cons, sequence_cons]
    refine ⟨(step.rename_iff h safe value plain).mpr new,
      ih rest (h.extend new grown) values literals (fun d hd => ⟨?_, (free d hd).2⟩) distinct⟩
    rw [Env.lookup_extend_ne, (free d hd).1]
    rw [ConstInfo.name_rename]
    exact fun e => other (List.mem_map.mpr ⟨d, hd, e⟩)

end TypedDeclStep

/-! ## 7. Controls -/

namespace RenamingControl

/-- The environment that declares exactly the given constants. -/
def declaring (cs : List ConstInfo) : Env := cs.foldl Env.extend Env.empty

/-- Two propositions `P` and `Q`, a proof `h : P`, and an implication `i : P → Q`. -/
def two : List ConstInfo :=
  [.axiomInfo `P 0 (.sort .zero) false, .axiomInfo `Q 0 (.sort .zero) false,
    .axiomInfo `h 0 (.const `P []) false,
    .axiomInfo `i 0 (.forallE (.const `P []) (.const `Q [])) false]

/-- One proposition `P`, a proof `h : P`, and an implication `i : P → P`. -/
def one : List ConstInfo :=
  [.axiomInfo `P 0 (.sort .zero) false, .axiomInfo `h 0 (.const `P []) false,
    .axiomInfo `i 0 (.forallE (.const `P []) (.const `P [])) false]

/-- Both propositions become `P`, and the theorem `t` becomes `s`. -/
def identify (c : Name) : Name := if c = `Q then `P else if c = `t then `s else c

/-- The theorem `t : Q := i h`. -/
def composed : ConstInfo := .thmInfo `t 0 (.const `Q []) (.app (.const `i []) (.const `h []))

private theorem missing {cs : List ConstInfo} {c : Name} (new : c ∉ cs.map ConstInfo.name) :
    (declaring cs).lookup c = none :=
  Env.lookup_foldl_extend_of_not_mem new

private theorem typed {cs : List ConstInfo} (names : (cs.map ConstInfo.name).Nodup)
    {ext : Bool} {pg : ProjGuardPolicy} {c : Name} {T : Expr}
    (mem : .axiomInfo c 0 T false ∈ cs) (scope : T.LevelWF 0) :
    TypedHasType ext pg (declaring cs) (fun _ => False) 0 .safe [] (.const c []) T := by
  have := TypedDefEq.constDF (ext := ext) (pg := pg) (E := declaring cs) (eqs := fun _ => False)
    (U := 0) (safety := .safe) (Γ := []) (ls := []) (ls' := [])
    (Env.lookup_foldl_extend_of_mem names mem) ⟨nofun, nofun⟩ scope nofun nofun rfl .nil
  rwa [show (ConstInfo.axiomInfo c 0 T false).type.instL [] = T from scope.instL_params] at this

private theorem two_names : (two.map ConstInfo.name).Nodup := by simp [two, ConstInfo.name]
private theorem one_names : (one.map ConstInfo.name).Nodup := by simp [one, ConstInfo.name]

theorem two_renames :
    Env.Renames identify (declaring two) (fun _ => False) (declaring one) (fun _ => False) := by
  refine ⟨fun {c shown} known => ?_, False.elim, ⟨fun known => ?_, fun known => ?_⟩⟩
  · obtain ⟨mem, rfl⟩ | none := Env.lookup_foldl_extend known
    · refine ⟨shown.rename identify, ?_, .all _⟩
      rw [← shown.name_rename (f := identify)]
      apply Env.lookup_foldl_extend_of_mem one_names
      simp only [two, List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;>
        simp [one, identify, ConstInfo.rename, Expr.rename]
    · cases none
  · rw [missing (by simp [two, ConstInfo.name, natName])] at known
    cases known
  · exact absurd (missing (by simp [two, ConstInfo.name, stringName])) known

theorem composed_admitted (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep false pg policy (declaring two, fun _ => False)
      ((declaring two).extend composed, fun _ => False) :=
  .addThm `t 0 _ _ .zero (missing (by simp [two, ConstInfo.name]))
    (by simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]) nofun
    ⟨nofun, nofun⟩ (typed two_names (by simp [two]) trivial) rfl
    (.appDF (A := .const `P []) (B := .const `Q [])
      (typed two_names (by simp [two]) ⟨nofun, nofun⟩) (typed two_names (by simp [two]) nofun))

/-- **Two names may be identified.** `t : Q := i h`, admitted where `i : P → Q`, is admitted as
`s : P := i h` where `i : P → P`. -/
theorem identified (pg : ProjGuardPolicy) (policy next : AxiomPolicy) :
    TypedDeclStep false pg next (declaring one, fun _ => False)
      ((declaring one).extend
        (.thmInfo `s 0 (.const `P []) (.app (.const `i []) (.const `h []))), fun _ => False) := by
  have step := (TypedDeclStep.rename_iff (next := next) two_renames (composed_admitted pg policy)
    ⟨nofun, nofun⟩ nofun
    (by simp [composed, ConstInfo.name, identify, isQuotFamily, quotName, quotMkName, quotLiftName,
      quotIndName])).mpr (missing (by simp [composed, one, ConstInfo.name, identify]))
  simpa [composed, ConstInfo.rename, Expr.rename, identify] using step

/-- **The structure of a projection is renamed with it.** A pair equals the pair of its projections
under every name for the type of pairs. -/
theorem renamed_pair (pg : ProjGuardPolicy) :
    TypedDefEq true pg (EtaControl.env.rename (Equiv.swap `P2 `Pair)) (fun _ => False) 0 .safe
      [.cdecl (.const `Pair [])] (.bvar 0)
      (.app (.app (.const `P2.mk []) (.proj `Pair 0 (.bvar 0))) (.proj `Pair 1 (.bvar 0)))
      (.const `Pair []) := by
  have fixed : ∀ c ∈ natLitNames ++ strLitNames, Equiv.swap `P2 `Pair c = c := fun c hc =>
    Equiv.swap_apply_of_ne_of_ne
      (by rintro rfl; simp [natLitNames, strLitNames, natName, natZeroName, natSuccName, stringName,
        stringOfListName, listConsName, listNilName, charName, charOfNatName] at hc)
      (by rintro rfl; simp [natLitNames, strLitNames, natName, natZeroName, natSuccName, stringName,
        stringOfListName, listConsName, listNilName, charName, charOfNatName] at hc)
  have copy := (TypedDefEq.rename_iff (eqs := fun _ => False) _ fixed).mpr (EtaControl.eta_pair pg)
  simpa [EtaControl.Γx, EtaControl.kP, EtaControl.kPmk, Expr.rename, LocalDecl.rename,
    Equiv.swap_apply_of_ne_of_ne] using copy

/-- **Every constant in use needs an image.** Where nothing is declared, no constant is typed. -/
theorem undeclared (ext : Bool) (pg : ProjGuardPolicy) (c : Name) (ls : List VLevel) (A : Expr) :
    ¬ TypedHasType ext pg Env.empty (fun _ => False) 0 .safe [] (.const c ls) A := fun typed =>
  (typed.namesIn (P := fun _ => False) ⟨nofun, nofun, False.elim⟩ trivial).1

/-- **The converse fails**: the target may declare more. The empty environment is renamed into
every environment, and there `Q : Prop` fails, while its image `P : Prop` holds in `one`. -/
theorem converse_fails (ext : Bool) (pg : ProjGuardPolicy) :
    Env.Renames identify Env.empty (fun _ => False) (declaring one) (fun _ => False) ∧
      TypedHasType ext pg (declaring one) (fun _ => False) 0 .safe []
        ((Expr.const `Q []).rename identify) (.sort .zero) ∧
      ¬ TypedHasType ext pg Env.empty (fun _ => False) 0 .safe [] (.const `Q []) (.sort .zero) := by
  refine ⟨⟨nofun, False.elim, ⟨nofun, fun h => absurd rfl h⟩⟩, ?_, undeclared ext pg `Q [] _⟩
  have := typed (ext := ext) (pg := pg) (c := `P) (T := .sort .zero) one_names (by simp [one])
    trivial
  simpa [Expr.rename, identify] using this

end RenamingControl

end Mettapedia.Languages.Lean.Spec
