module

public import Mettapedia.Languages.MM0.GSLTQuotient
public import Mettapedia.GSLT.Compilation.Correctness.PresentationQuotient
public import Mettapedia.OSLF.Syntax.NominalAlpha

/-!
# Reading MM0 into named binding syntax

The input is an MM0 preterm. `readAt` uses the existing `readTermAt` to
select operators and arities, then annotates that tree with binder names
from the original application spines. Each regular argument takes its scope
from the same table of bound positions at the operator. This adapter shares
the MM0 reader and its parsing assumptions.

`read_commutes` and `judgment_commutes` prove agreement with the native
reader, including on failure. `class_eq_iff_alpha` identifies the classes
of well-typed inputs. The map on literal names can lose information already
at the raw stage. In particular a binder that governs no argument has no
place in the raw argument scopes. MM0 disjointness therefore continues to
use the original spine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.NominalReading

open Mettapedia.OSLF.Binding (Signature Ctx Term Args MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open Mettapedia.OSLF.Binding.Nominal (Atom Names Raw RawArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Kernel GSLTPresentation

variable {T : Theory} {B : Frame (mm0Sig T)}

/-- The order here is also the order in which the native context is extended. -/
def names : (xs : List (Nat × MM0Sort T)) → Names (xs.map Prod.snd)
  | [] => .nil
  | (x, _) :: xs => .cons x (names xs)

theorem names_atoms (xs : List (Nat × MM0Sort T)) :
    (names xs).atoms = xs.map (fun p => ⟨p.2, p.1⟩) := by
  induction xs <;> simp [names, *]

/-- An occurrence of a regular variable carries the actual dependency
indices as arguments of its contextual operator. -/
def parameters (B : Frame (mm0Sig T)) : (ss : List (MM0Sort T)) → List Nat →
    Option (RawArgs (signature (mm0Sig T) B.arity) (ss.map fun s => ([], s)))
  | [], [] => some .nil
  | _ :: ss, i :: is => do
      let tail ← parameters B ss is
      return .cons .nil (.atom i) tail
  | _, _ => none

def scopeNames (bound : List (Nat × Nat × MM0Sort T)) (bs : List (MM0Sort T))
    (ks : List Nat) : Option (Names bs) :=
  match h : buildBinderList bound bs ks with
  | none => none
  | some xs => some (buildBinderList_map_snd bound h ▸ names xs)

theorem scopeNames_of_build {bound : List (Nat × Nat × MM0Sort T)}
    {bs : List (MM0Sort T)} {ks : List Nat} {xs : List (Nat × MM0Sort T)}
    (h : buildBinderList bound bs ks = some xs) :
    scopeNames bound bs ks = some (buildBinderList_map_snd bound h ▸ names xs) := by
  unfold scopeNames
  split
  · rename_i he; rw [h] at he; cases he
  · rename_i ys he; obtain rfl := Option.some.inj (h.symm.trans he); rfl

mutual

/-- Recover raw annotations on the tree selected by the native reader. -/
def annotate (reg : RegMap T B) : {Γ : Ctx (mm0Sig T)} → {s : MM0Sort T} →
    Term (signature (mm0Sig T) B.arity) Γ s → Preterm →
    Option (Raw (signature (mm0Sig T) B.arity) s)
  | _, _, .var _, .var i => some (.atom i)
  | _, _, .op (.inr (.mk n)) _, .var i => do
      let ⟨_, indices⟩ ← reg i
      return .op (.inr (.mk n)) (← parameters B (B.arity n).1 indices)
  | _, _, .op (.inl op) ts, e => do
      let args := (spine e).2
      let bound ← collectBoundArgs T 0 op.decl.arguments args
      let regular ← collectRegularArgs op.decl op.decl.arguments args
      return .op (.inl op) (← annotateArgs reg op.decl bound ts regular)
  | _, _, _, _ => none

def annotateArgs (reg : RegMap T B) (d : TermDecl)
    (bound : List (Nat × Nat × MM0Sort T)) : {Γ : Ctx (mm0Sig T)} →
    {ar : List (MetaArity (mm0Sig T))} → Args (signature (mm0Sig T) B.arity) ar Γ →
    List (Finset Nat × Preterm) → Option (RawArgs (signature (mm0Sig T) B.arity) ar)
  | _, [], .nil, [] => some .nil
  | _, _, .cons (bs := bs) t ts, (deps, a) :: rest => do
      let binders ← scopeNames bound bs (boundDeps d.arguments deps)
      let head ← annotate reg t a
      let tail ← annotateArgs reg d bound ts rest
      return .cons binders head tail
  | _, _, .nil, _ :: _ => none
  | _, _, .cons .., [] => none

end

/-- The public reader checks the spine at the expected sort before decorating it. -/
def readAt (reg : RegMap T B) {Γ : Ctx (mm0Sig T)} (env : VarEnv (mm0Sig T) Γ)
    (s : MM0Sort T) (e : Preterm) :
    Option (Raw (signature (mm0Sig T) B.arity) s) := do
  let t ← readTermAt reg env s e
  annotate reg t e

variable {reg : RegMap T B} {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
  {e : Preterm} {s : MM0Sort T} {t : Term (signature (mm0Sig T) B.arity) Γ s}

open Mettapedia.OSLF.Binding (Var sameVar_self)

/-- Every bound index seen by MM0 is found at the same sorted position
in the named context. This direction also permits shadowing. -/
def Agrees (env : VarEnv (mm0Sig T) Γ) (ν : Names Γ) : Prop :=
  ∀ i (s : MM0Sort T) (v : Var Γ s), env i = some ⟨s, v⟩ → ν.find ⟨s, i⟩ = some v

theorem Agrees.extend {ν : Names Γ} (h : Agrees env ν) (xs : List (Nat × MM0Sort T)) :
    Agrees (T := T) (Γ := (xs.map Prod.snd : Ctx (mm0Sig T)) ++ Γ)
      (VarEnv.extend (S := mm0Sig T) xs env) ((names (T := T) xs).append ν) := by
  induction xs with
  | nil => exact h
  | cons p xs ih =>
      obtain ⟨j, t⟩ := p
      intro i s v hv
      simp only [VarEnv.extend, VarEnv.cons] at hv
      split at hv
      · subst i
        cases hv
        exact Names.find_cons_self _ _
      · rename_i ne
        obtain ⟨⟨u, w⟩, hw, eq⟩ := Option.map_eq_some_iff.mp hv
        cases eq
        have neq : (⟨u, i⟩ : Atom (MM0Sort T)) ≠ ⟨t, j⟩ :=
          fun e => ne (congrArg Atom.name e)
        exact (Names.find_cons_of_ne ((names xs).append ν) neq).trans
          (congrArg (Option.map Var.succ) (ih i _ w hw))

theorem parameters_total {ss : List (MM0Sort T)} {is : List Nat}
    {vs : Args (signature (mm0Sig T) B.arity) (ss.map fun a => ([], a)) Γ}
    (h : lookupVarArgs (S := mm0Sig T) (decl := B.arity) env ss is = some vs) :
    ∃ ys, parameters B ss is = some ys ∧ ∀ ν : Names Γ, Agrees env ν → RawArgs.read (S := signature (mm0Sig T) B.arity) ν ys = some vs := by
  induction ss generalizing is with
  | nil => cases is <;> cases h; exact ⟨_, rfl, fun _ _ => rfl⟩
  | cons u ss ih =>
      cases is with
      | nil => cases h
      | cons i is =>
          cases he : env i with
          | none => simp [lookupVarArgs, he] at h
          | some p =>
              obtain ⟨s, v⟩ := p
              by_cases eq : s = u
              · subst s
                cases hr : lookupVarArgs (S := mm0Sig T) (decl := B.arity) env ss is with
                | none => simp [lookupVarArgs, he, hr] at h
                | some ys =>
                    simp [lookupVarArgs, he, hr] at h
                    obtain ⟨_, rfl⟩ := h
                    obtain ⟨zs, hz, read⟩ := ih hr
                    refine ⟨.cons .nil (.atom i) zs, by simp [parameters, hz], ?_⟩
                    intro ν ag
                    erw [RawArgs.read_cons, read ν ag, Raw.read_atom, Names.nil_append, ag i u v he]
                    rfl
              · simp [lookupVarArgs, he, eq] at h

/-- The annotation pass succeeds on all native readings, including operators
with repeated or unused binding slots and nonempty variable dependencies. -/
theorem annotate_total (h : ReadsTerm reg env e s t) :
    ∃ u, annotate reg t e = some u ∧ ∀ ν : Names Γ, Agrees env ν → Raw.read (S := signature (mm0Sig T) B.arity) ν u = some t := by
  induction h using ReadsTerm.rec
      (motive_2 := fun {Γ} env d bound _ rs ts _ =>
        ∃ us, annotateArgs reg d bound ts rs = some us ∧
          ∀ ν : Names Γ, Agrees env ν → RawArgs.read (S := signature (mm0Sig T) B.arity) ν us = some ts) with
  | @bvar _ _ i s v hv =>
      refine ⟨.atom i, rfl, fun ν ag => ?_⟩
      erw [Raw.read_atom, ag i s v hv]
      rfl
  | @rvar _ _ _ n _ _ _ hr hv =>
      obtain ⟨ys, hy, read⟩ := parameters_total hv
      refine ⟨.op (.inr (.mk n)) ys, by simp [annotate, hr, hy], fun ν ag => ?_⟩
      erw [Raw.read_op, read ν ag]
      rfl
  | term op hb hr _ ih =>
      obtain ⟨ys, hy, read⟩ := ih
      refine ⟨.op (.inl op) ys, ?_, fun ν ag => ?_⟩
      · simp [annotate, spine_applyArgs_term, hb, hr]
        exact Option.bind_eq_some_iff.mpr ⟨ys, hy, rfl⟩
      · erw [Raw.read_op, read ν ag]
        rfl
  | nil => exact ⟨_, rfl, fun _ _ => rfl⟩
  | @cons Γ env d bound bs s ar deps a rs xs t rest hbl ht hrest ih it =>
      have eq := buildBinderList_map_snd bound hbl
      subst bs
      obtain ⟨u, hu, read⟩ := ih
      obtain ⟨us, hus, reads⟩ := it
      refine ⟨.cons (names xs) u us, ?_, fun ν ag => ?_⟩
      · simp [annotateArgs, scopeNames_of_build hbl, hus]
        exact Option.bind_eq_some_iff.mpr ⟨u, hu, rfl⟩
      · erw [RawArgs.read_cons, reads ν ag, read _ (ag.extend xs)]
        rfl

theorem readAt_iff {u : Raw (signature (mm0Sig T) B.arity) s} :
    readAt reg env s e = some u ↔ ∃ t, ReadsTerm reg env e s t ∧ annotate reg t e = some u := by
  simp only [readAt, Bind.bind, Option.bind_eq_some_iff, readTermAt_eq_some_iff]

theorem readAt_isSome (reg : RegMap T B) (env : VarEnv (mm0Sig T) Γ) (s : MM0Sort T)
    (e : Preterm) : (readAt reg env s e).isSome = (readTermAt reg env s e).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [Option.isSome_iff_exists, Option.isSome_iff_exists]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨t, ht, _⟩ := readAt_iff.mp hu
    exact ⟨t, (readTermAt_eq_some_iff _ _ _ _ _).mpr ht⟩
  · rintro ⟨t, ht⟩
    have d := (readTermAt_eq_some_iff _ _ _ _ _).mp ht
    obtain ⟨u, hu, _⟩ := annotate_total d
    exact ⟨u, readAt_iff.mpr ⟨t, d, hu⟩⟩

private theorem tabulate {σ : Type} [DecidableEq σ] (ctx : List σ)
    (f : ∀ s, Var ctx s → Nat) (inj : ∀ s, Function.Injective (f s)) :
    ∃ ν : Names ctx, ν.atoms.Nodup ∧ ∀ s (v : Var ctx s), ν.nameAt v = f s v := by
  induction ctx with
  | nil => exact ⟨.nil, List.nodup_nil, fun _ v => by cases v⟩
  | cons s ctx ih =>
      obtain ⟨ν, nd, atVar⟩ := ih (fun t v => f t (.succ v)) (by
        intro t v w he
        cases inj t he
        rfl)
      refine ⟨.cons (f s .zero) ν, List.nodup_cons.mpr ⟨?_, nd⟩, ?_⟩
      · intro mem
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((ν.find_isSome_iff _).mpr mem)
        have eq := congrArg Atom.name (ν.atomAt_of_find hv)
        have impossible := inj s ((atVar _ v).symm.trans eq)
        cases impossible
      · intro t v
        cases v with
        | zero => rfl
        | succ v => exact atVar _ v

/-- All full context readings induce a duplicate-free naming. -/
theorem exists_agrees {ctx : Context} (h : CtxReading T ctx Γ env B reg) :
    ∃ ν, ν.atoms.Nodup ∧ Agrees env ν := by
  choose f hf using h.env_surj
  have inj (s : MM0Sort T) : Function.Injective (f s) := by
    intro x y he
    have eq := hf s x
    rw [he, hf s y] at eq
    cases eq
    rfl
  obtain ⟨ν, nd, atVar⟩ := tabulate Γ f inj
  refine ⟨ν, nd, ?_⟩
  intro i s v hv
  have he := h.env_inj _ _ _ _ _ _ hv (hf s v) (sameVar_self (S := mm0Sig T) v)
  rw [he, ← atVar s v]
  exact ν.find_atomAt nd v

/-- The two executable readings agree, including on failure. The first
uses the MM0 spine to supply raw binder names, then reads them by lookup.
The second is the original native reader. -/
theorem read_commutes {ν : Names Γ} (ag : Agrees env ν) :
    (readAt reg env s e).bind (Raw.read (S := signature (mm0Sig T) B.arity) ν) =
      readTermAt reg env s e := by
  cases h : readTermAt reg env s e with
  | none => simp [readAt, h]
  | some t =>
      obtain ⟨u, hu, hr⟩ := annotate_total ((readTermAt_eq_some_iff _ _ _ _ _).mp h)
      have found := readAt_iff.mpr ⟨t, (readTermAt_eq_some_iff _ _ _ _ _).mp h, hu⟩
      rw [found]
      exact hr ν ag

/-- On well-typed inputs the MM0 quotient equality is exactly equality
after the new named reading followed by native interpretation. -/
theorem class_eq_iff {ctx : Context} (wf : tableWF T = true)
    (hc : Context.WellFormed T.sortSignature ctx)
    (cr : CtxReading T ctx Γ env B reg)
    (bij : GSLTCompleteness.RegBijective T B reg)
    {ν : Names Γ} (ag : Agrees env ν)
    {a b : Preterm} (ha : Preterm.HasType T.termSignature ctx a [] s.val)
    (hb : Preterm.HasType T.termSignature ctx b [] s.val)
    {x y : Raw (signature (mm0Sig T) B.arity) s}
    (hx : readAt reg env s a = some x) (hy : readAt reg env s b = some y) :
    GSLTQuotient.read T (ctx, a) = GSLTQuotient.read T (ctx, b) ↔
      Raw.read (S := signature (mm0Sig T) B.arity) ν x =
        Raw.read (S := signature (mm0Sig T) B.arity) ν y := by
  obtain ⟨u, hu, _⟩ := readAt_iff.mp hx
  obtain ⟨v, hv, _⟩ := readAt_iff.mp hy
  have rx := read_commutes (reg := reg) (s := s) (e := a) ag
  have ry := read_commutes (reg := reg) (s := s) (e := b) ag
  rw [hx, (readTermAt_eq_some_iff _ _ _ _ _).mpr hu] at rx
  rw [hy, (readTermAt_eq_some_iff _ _ _ _ _).mpr hv] at ry
  change Raw.read (S := signature (mm0Sig T) B.arity) ν x = some u at rx
  change Raw.read (S := signature (mm0Sig T) B.arity) ν y = some v at ry
  rw [GSLTQuotient.read_eq_iff wf hc cr bij ha hb, rx, ry, Option.some.injEq]
  constructor
  · rintro ⟨_, _, h₁, h₂⟩
    exact eq_of_heq ((hu.deterministic h₁).2.trans (h₂.deterministic hv).2)
  · rintro rfl
    exact ⟨s, u, hu, hv⟩

/-- The equality used in the inference quotient is precisely nominal
alpha-equivalence on the images of well-typed MM0 expressions. -/
theorem class_eq_iff_alpha {ctx : Context} (wf : tableWF T = true)
    (hc : Context.WellFormed T.sortSignature ctx)
    (cr : CtxReading T ctx Γ env B reg)
    (bij : GSLTCompleteness.RegBijective T B reg)
    {a b : Preterm} (ha : Preterm.HasType T.termSignature ctx a [] s.val)
    (hb : Preterm.HasType T.termSignature ctx b [] s.val)
    {x y : Raw (signature (mm0Sig T) B.arity) s}
    (hx : readAt reg env s a = some x) (hy : readAt reg env s b = some y) :
    GSLTQuotient.read T (ctx, a) = GSLTQuotient.read T (ctx, b) ↔
      Mettapedia.OSLF.Binding.Nominal.AlphaEq x y := by
  obtain ⟨ν, _, ag⟩ := exists_agrees cr
  have success := read_commutes (reg := reg) (s := s) (e := a) ag
  obtain ⟨u, hu, _⟩ := readAt_iff.mp hx
  rw [hx, (readTermAt_eq_some_iff _ _ _ _ _).mpr hu] at success
  exact (class_eq_iff wf hc cr bij ag ha hb hx hy).trans
    (Raw.alphaEq_iff_read_eq (S := signature (mm0Sig T) B.arity) ν
      (Option.isSome_iff_exists.mpr ⟨u, success⟩)).symm

open Mettapedia.GSLT.Compilation.Correctness.Presentation (NamedJudgment)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)

/-- The same projection on statements, retaining the supplied context names. -/
def judgment? (reg : RegMap T B) (env : VarEnv (mm0Sig T) Γ) (ν : Names Γ)
    (hd : MM0Head T) (e : Preterm) : Option (NamedJudgment (mm0JudgeArity T) B) := do
  let t ← readAt reg env hd.val e
  NamedJudgment.ofArgs? (mm0JudgeArity T) B hd ν (.cons .nil t .nil)

/-- Reading a statement through the named presentation agrees with
the original statement reader, at the same head, scope and frame. -/
theorem judgment_commutes {ν : Names Γ} (ag : Agrees env ν) (hd : MM0Head T) :
    (judgment? reg env ν hd e).map NamedJudgment.toNative = readJudgment reg env hd e := by
  unfold judgment? readJudgment
  rw [← read_commutes ag]
  cases h : readAt reg env hd.val e with
  | none => rfl
  | some t =>
      simp only [Bind.bind, Option.bind]
      erw [NamedJudgment.map_ofArgs?]
      erw [RawArgs.read_cons, RawArgs.read_nil, Names.nil_append]
      cases Raw.read (S := signature (mm0Sig T) B.arity) ν t <;> rfl

open GSLTCompleteness (GroundRegular RegBijective binderSortsNonFree)

/-- Every well-formed statement has a representative in the named presentation. -/
theorem judgment_of_statement {ctx : Context} (wf : tableWF T = true)
    (hc : Context.WellFormed T.sortSignature ctx) (cr : CtxReading T ctx Γ env B reg)
    {ν : Names Γ} (ag : Agrees env ν)
    (h : Preterm.IsStatement T.sortSignature T.termSignature ctx e) :
    ∃ hd j, judgment? reg env ν hd e = some j := by
  obtain ⟨hd, _, _, hr⟩ := readJudgment_of_isStatement wf hc cr h
  rw [← judgment_commutes ag] at hr
  obtain ⟨j, hj, _⟩ := Option.map_eq_some_iff.mp hr
  exact ⟨hd, j, hj⟩

/-- Mathematical Transform execution at a named conclusion, with named
hypotheses frozen in their original frame. This concerns the least call
model, independently of any search procedure or fuel bound. -/
theorem transform_iff {ctx : Context} (wf : tableWF T = true)
    (allowed : binderSortsNonFree T = true)
    (hc : Context.WellFormed T.sortSignature ctx) (ground : GroundRegular ctx)
    (cr : CtxReading T ctx Γ env B reg) (bij : RegBijective T B reg)
    {ν : Names Γ} (ag : Agrees env ν)
    {hs : List Preterm} {js : List (NamedJudgment (mm0JudgeArity T) B)}
    (typed : ∀ a ∈ hs, ∃ s, Preterm.HasType T.termSignature ctx a [] s)
    (reads : List.Forall₂ (fun a j => ∃ h, judgment? reg env ν h a = some j) hs js)
    {hd : MM0Head T} {j : NamedJudgment (mm0JudgeArity T) B}
    (ht : Preterm.HasType T.termSignature ctx e [] hd.val.val)
    (hj : judgment? reg env ν hd e = some j) :
    let G := withHypotheses (mm0Presentation T) B (js.map NamedJudgment.toNative)
    (G.firings (B := emptyFrame (signature (mm0Sig T) B.arity))
      (fun a (_ : Unit) => freezeJudgment (NamedJudgment.toNative a))).calls.leastModel j () ↔
      GSLTQuotient.Modulo T ctx hs e := by
  intro G
  refine (G.transform_iff_holds (B := emptyFrame (signature (mm0Sig T) B.arity))
    (fun a (_ : Unit) => freezeJudgment (NamedJudgment.toNative a)) ?_ j ()).trans ?_
  · intro a
    refine ⟨NamedJudgment.ofNative (unfreezeJudgment a), (), ?_⟩
    rw [NamedJudgment.toNative_ofNative, freezeJudgment_unfreezeJudgment]
  have native {a h j} (r : judgment? reg env ν h a = some j) :
      readJudgment reg env h a = some j.toNative := by
    rw [← judgment_commutes ag, r]
    rfl
  have below : ∀ a ∈ hs, Preterm.VarsBelow ctx.length a := by
    intro a ha
    obtain ⟨_, ty⟩ := typed a ha
    exact ty.varsBelow
  obtain ⟨t, rt, eq⟩ := (readJudgment_eq_some_iff _ _ _ _ _).mp (native hj)
  change G.Holds (B := emptyFrame (signature (mm0Sig T) B.arity))
    (freezeJudgment j.toNative) ↔ _
  rw [eq]
  refine (GSLTQuotient.modulo_iff_holds (hd := hd) (hypsJ := js.map NamedJudgment.toNative)
    wf allowed hc ground cr bij below typed ?_ ht rt).symm
  apply List.forall₂_map_right_iff.mpr
  refine reads.imp ?_
  rintro a k ⟨h, r⟩
  obtain ⟨u, ru, ek⟩ := (readJudgment_eq_some_iff _ _ _ _ _).mp (native r)
  rw [ek]
  exact ⟨u, rfl, ru⟩

namespace Controls

open BindingArguments.Vacuous

def expr : MM0Sort table := ⟨0, rfl⟩
abbrev F := emptyFrame (mm0Sig table)
def vacReg : RegMap table F := fun _ => none
def vacEnv : VarEnv (mm0Sig table) [expr, expr] :=
  VarEnv.cons (S := mm0Sig table) 0 expr (VarEnv.cons (S := mm0Sig table) 1 expr VarEnv.empty)

/-- The MM0 slot invisible to the argument scopes is lost before any
alpha quotient is taken. Both typed inputs project to this same raw node. -/
theorem vacuous :
    ∃ t, readAt vacReg vacEnv expr (app 0) = some t ∧ readAt vacReg vacEnv expr (app 1) = some t ∧
      t.occurs = ∅ := by
  let op : MM0Op table expr := ⟨0, vac, rfl, rfl, [], rfl⟩
  exact ⟨.op (.inl op) .nil, rfl, rfl, rfl⟩

/-- A single MM0 name governs two distinct arguments of this operator. -/
def shared : TermDecl := ⟨[.bound 0, .regular 0 {0}, .regular 0 {0}], 0, ∅⟩
def sharedTable : Theory where
  sorts := [(0, {})]
  terms := [(0, shared)]

def ss : MM0Sort sharedTable := ⟨0, rfl⟩
abbrev E := emptyFrame (mm0Sig sharedTable)
def sharedReg : RegMap sharedTable E := fun _ => none
def sharedEnv : VarEnv (mm0Sig sharedTable) [ss, ss] :=
  VarEnv.cons (S := mm0Sig sharedTable) 0 ss (VarEnv.cons (S := mm0Sig sharedTable) 1 ss VarEnv.empty)

def sharedApp (i : Nat) := Preterm.applyArgs (.term 0) [.var i, .var i, .var i]
def sharedOp : MM0Op sharedTable ss :=
  ⟨0, shared, rfl, rfl, [([ss], ss), ([ss], ss)], rfl⟩

def sharedRaw (i : Nat) : Raw (signature (mm0Sig sharedTable) E.arity) ss :=
  .op (.inl sharedOp) (.cons (.cons i .nil) (.atom i) (.cons (.cons i .nil) (.atom i) .nil))

theorem shared_scopes :
    tableWF sharedTable = true ∧ BindingArguments.covered shared = true ∧
    readAt sharedReg sharedEnv ss (sharedApp 0) = some (sharedRaw 0) ∧
    readAt sharedReg sharedEnv ss (sharedApp 1) = some (sharedRaw 1) ∧
    sharedRaw 0 ≠ sharedRaw 1 ∧ (sharedRaw 0).free = ∅ ∧ (sharedRaw 1).free = ∅ := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl, ?_, ?_, ?_⟩
  · intro eq
    cases eq
  · decide +kernel
  · decide +kernel

open Mettapedia.OSLF.Binding.Nominal (AlphaEq AlphaArgs Perm)

/-- These two raw readings are different before taking the quotient.
Renaming both uses of the same binder gives alpha-equivalent terms. -/
theorem shared_alpha (i j : Nat) : AlphaEq (sharedRaw i) (sharedRaw j) := by
  have body (S : Signature) [DecidableEq S.Srt] (s : S.Srt) (cs : Names [s]) :
      AlphaEq (Names.swaps (.cons i .nil) cs • (Raw.atom i : Raw S s))
        (Names.swaps (.cons j .nil) cs • (Raw.atom j : Raw S s)) := by
    cases cs with
    | cons c rest =>
        cases rest
        simp [Names.swaps, Perm.swap_apply_same]
        exact .atom c
  let S := signature (mm0Sig sharedTable) E.arity
  exact AlphaEq.op (S := S) (s := ss) (Sum.inl sharedOp)
    (AlphaArgs.cons ∅ (fun cs _ => body S ss cs) (.cons ∅ (fun cs _ => body S ss cs) .nil))

end Controls

end Mettapedia.Languages.MM0.NominalReading

