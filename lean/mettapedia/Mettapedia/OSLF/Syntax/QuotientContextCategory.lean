module

public import Mettapedia.OSLF.Syntax.LocatedEventCategory
public import Mettapedia.OSLF.Syntax.DeepPositionClasses

/-!
# Composition of locations modulo equations

An equation may change a representative and its list of paths. Use
classes with at least one linear representative. These form a category
for arbitrary equations. Balance additionally lets us test linearity
on any representative. Changing the representative commutes with nesting and with substitution.

A located firing can retain its entire root assignment while its enclosing
context is observed up to equations. This projects the raw occurrence graph
onto the new one. The two graphs have the same endpoints in the quotient.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding

open CategoryTheory

variable {S : Signature} {M : List (MetaArity S)} {E : List (EqAxiom S M)}
  {Γ Δ : Ctx S} {a b c d : S.Srt}

namespace ContextCat

/-- Composition descends in both arguments, before imposing linearity. -/
def compQ : TermQ E (b :: Γ) c → TermQ E (a :: Γ) b → TermQ E (a :: Γ) c :=
  Quotient.map₂ comp fun _ K h L L' k =>
    EqClosure.trans (eqClosure_bind (holeSub L) h)
      (eqClosure_bind_pointwise (holeSub L) (holeSub L') (fun _ x => by
        cases x with
        | zero => exact k
        | succ _ => exact .refl _) K)

theorem inst_compQ (K : TermQ E (b :: Γ) c) (L : TermQ E (a :: Γ) b)
    (x : TermQ E Γ a) : instQ (compQ K L) x = instQ K (instQ L x) := by
  induction K using Quotient.inductionOn with
  | _ K =>
    induction L using Quotient.inductionOn with
    | _ L =>
      induction x using Quotient.inductionOn with
      | _ x => exact congrArg (Quotient.mk _) (inst_comp K L x)

end ContextCat

/-- A class contains a single-use context. The same class may also have
representatives that copy or erase their argument. -/
abbrev LinearClass (E : List (EqAxiom S M)) (Γ : Ctx S) (a b : S.Srt) :=
  {K : TermQ E (a :: Γ) b // ∃ L : LinCtx S a Γ b, Quotient.mk _ L.toTerm = K}

namespace LinearClass

variable (E : List (EqAxiom S M))

def ofContext (K : LinCtx S a Γ b) : LinearClass E Γ a b :=
  ⟨Quotient.mk _ K.toTerm, K, rfl⟩

theorem representative (K : LinearClass E Γ a b) :
    ∃ L : LinCtx S a Γ b, ofContext E L = K :=
  K.property.imp fun _ eq => Subtype.ext eq

theorem ofContext_eq_iff (K L : LinCtx S a Γ b) :
    ofContext E K = ofContext E L ↔ EqClosure E K.toTerm L.toTerm :=
  ⟨fun eq => Quotient.exact (congrArg Subtype.val eq),
   fun eq => Subtype.ext (Quotient.sound eq)⟩

def comp (K : LinearClass E Γ b c) (L : LinearClass E Γ a b) : LinearClass E Γ a c :=
  ⟨ContextCat.compQ K.val L.val, by
    obtain ⟨K, rfl⟩ := representative E K
    obtain ⟨L, rfl⟩ := representative E L
    exact ⟨LinCtx.comp K L, congrArg (Quotient.mk _) (LinCtx.toTerm_comp K L)⟩⟩

def plug (K : LinearClass E Γ a b) (t : TermQ E Γ a) : TermQ E Γ b := instQ K.val t

def substitute (σ : Sub S Γ Δ) (K : LinearClass E Γ a b) : LinearClass E Δ a b :=
  ⟨bindQ (liftSub σ [a]) K.val, by
    obtain ⟨K, rfl⟩ := representative E K
    exact ⟨ContextualLinearSubstitution.map σ K,
      congrArg (Quotient.mk _) (ContextualLinearSubstitution.toTerm_map σ K)⟩⟩

/-- In a balanced theory this is exactly the occurrence-count definition. -/
def balanced (h : Occurrences.Balanced E) :
    LinearClass E Γ a b ≃ Occurrences.OneHole h Γ a b where
  toFun K := ⟨K.val, (Occurrences.one_iff h _).mpr K.property⟩
  invFun K := ⟨K.val, (Occurrences.one_iff h _).mp K.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Duplication in
theorem duplicated_representative :
    (∃ K : LinearClass dupE [] Srt2.tm Srt2.tm, K.val = Quotient.mk _ hole2) ∧
      holeCount hole2 ≠ 1 :=
  ⟨⟨ofContext dupE .hole, Quotient.sound hole1_eq_hole2⟩,
   by rw [holeCount_hole2]; decide⟩

theorem comp_ofContext (K : LinCtx S b Γ c) (L : LinCtx S a Γ b) :
    comp E (ofContext E K) (ofContext E L) = ofContext E (LinCtx.comp K L) := by
  apply Subtype.ext
  exact congrArg (Quotient.mk _) (LinCtx.toTerm_comp K L).symm

theorem plug_comp (K : LinearClass E Γ b c) (L : LinearClass E Γ a b) (t : TermQ E Γ a) :
    plug E (comp E K L) t = plug E K (plug E L t) :=
  ContextCat.inst_compQ K.val L.val t

theorem substitute_ofContext (σ : Sub S Γ Δ) (K : LinCtx S a Γ b) :
    substitute E σ (ofContext E K) =
      ofContext E (ContextualLinearSubstitution.map σ K) := by
  apply Subtype.ext
  exact congrArg (Quotient.mk _) (ContextualLinearSubstitution.toTerm_map σ K).symm

theorem substitute_comp (σ : Sub S Γ Δ) (K : LinearClass E Γ b c) (L : LinearClass E Γ a b) :
    substitute E σ (comp E K L) = comp E (substitute E σ K) (substitute E σ L) := by
  obtain ⟨K, rfl⟩ := representative E K
  obtain ⟨L, rfl⟩ := representative E L
  rw [comp_ofContext, substitute_ofContext, substitute_ofContext, substitute_ofContext,
    comp_ofContext, ContextualLinearSubstitution.map_nesting]

/-- Holes of a given sort with the chosen equation theory. -/
structure Obj (E : List (EqAxiom S M)) (_Γ : Ctx S) where
  sort : S.Srt

instance : Category (Obj E Γ) where
  Hom x y := LinearClass E Γ x.sort y.sort
  id _ := ofContext E .hole
  comp f g := comp E g f
  id_comp f := by
    obtain ⟨K, rfl⟩ := representative E f
    rw [comp_ofContext, LinCtx.comp_hole]
  comp_id f := by
    obtain ⟨K, rfl⟩ := representative E f
    rw [comp_ofContext, LinCtx.hole_comp]
  assoc f g i := by
    obtain ⟨K, rfl⟩ := representative E f
    obtain ⟨L, rfl⟩ := representative E g
    obtain ⟨T, rfl⟩ := representative E i
    simp only [comp_ofContext, LinCtx.comp_assoc]

def project (Γ : Ctx S) : LinCtx.Obj S Γ ⥤ Obj E Γ where
  obj x := ⟨x.sort⟩
  map f := ofContext E f
  map_id _ := rfl
  map_comp f g := (comp_ofContext E g f).symm

instance : (project E Γ).Full where
  map_surjective := representative E

/-- The state action retains the actual equation-class endpoints. -/
def states (Γ : Ctx S) : Obj E Γ ⥤ Type where
  obj x := TermQ E Γ x.sort
  map f := TypeCat.ofHom (plug E f)
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro t
    induction t using Quotient.inductionOn with
    | _ t => exact congrArg (Quotient.mk _) (inst_hole t)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro t
    exact plug_comp E g f t

end LinearClass

theorem DeepPositions.listed_iff_represented (x : TermQ E Γ b) (K : TermQ E (a :: Γ) b)
    (t : TermQ E Γ a) :
    Listed x K t ↔ (∃ L : LinCtx S a Γ b, Quotient.mk _ L.toTerm = K) ∧ instQ K t = x := by
  constructor
  · rintro ⟨rep, rfl, L, u, hp, one, _, rfl, rfl⟩
    obtain ⟨l, rfl⟩ := LinCtx.exists_linCtx_of_holeCount L one
    exact ⟨⟨l, rfl⟩, congrArg (Quotient.mk _) hp⟩
  · rintro ⟨⟨L, rfl⟩, rfl⟩
    induction t using Quotient.inductionOn with
    | _ t => exact ⟨_, rfl, listedAt_plug _ _ (LinCtx.holeCount_toTerm _)⟩

namespace ContextualLocatedEvents

variable (E : List (EqAxiom S M)) (r : UnpositionedRewrite (withMetas S M))

/-- Quotient the frame and keep all the evidence at the root. -/
def placementsQ (Γ : Ctx S) : LinearClass.Obj E Γ ⥤ Type where
  obj x := ContextualRootEvents.Instance r Γ × LinearClass E Γ r.sort x.sort
  map K := TypeCat.ofHom fun e => (e.1, LinearClass.comp E K e.2)
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro e
    let f : (⟨r.sort⟩ : LinearClass.Obj E Γ) ⟶ x := e.2
    exact Prod.ext rfl (Category.comp_id f)
  map_comp K L := by
    apply ConcreteCategory.hom_ext
    intro e
    let f : (⟨r.sort⟩ : LinearClass.Obj E Γ) ⟶ _ := e.2
    exact Prod.ext rfl (Category.assoc f K L).symm

def project (Γ : Ctx S) : placements r Γ ⟶ LinearClass.project E Γ ⋙ placementsQ E r Γ where
  app _ := TypeCat.ofHom (fun e => (e.root, LinearClass.ofContext E e.context))
  naturality _ _ K := by
    apply ConcreteCategory.hom_ext
    intro e
    exact Prod.ext rfl (LinearClass.comp_ofContext E K e.context).symm

theorem project_surjective (s : LinCtx.Obj S Γ) :
    Function.Surjective ((project E r Γ).app s) := by
  rintro ⟨p, K⟩
  obtain ⟨L, rfl⟩ := LinearClass.representative E K
  exact ⟨⟨p, L⟩, rfl⟩

/-- Projecting two events identifies them exactly when the same root
assignment fired in equivalent surrounding contexts. -/
theorem project_eq_iff (e d : Instance r Γ a) :
    (project E r Γ).app ⟨a⟩ e = (project E r Γ).app ⟨a⟩ d ↔
      e.root = d.root ∧ EqClosure E e.context.toTerm d.context.toTerm := by
  change (e.root, LinearClass.ofContext E e.context) = (d.root, LinearClass.ofContext E d.context) ↔ _
  rw [Prod.mk.injEq, LinearClass.ofContext_eq_iff]

/-- The source and residual are both obtained at the same quotient
location. Either representative can change its tree of raw positions. -/
theorem stepModE_iff_common_cut (P : PositionedRewrite (withMetas S M)) (t u : Term S [] a) :
    StepModE E P t u ↔
      ∃ (p : ContextualRootEvents.Instance P.unpositioned [])
        (K : TermQ E [P.sort] a),
        DeepPositions.Listed (Quotient.mk _ t) K (Quotient.mk _ p.source) ∧
        DeepPositions.Listed (Quotient.mk _ u) K (Quotient.mk _ p.target) := by
  rw [stepModE_iff P E]
  constructor
  · rintro ⟨e, hs, ht⟩
    refine ⟨e.root, Quotient.mk _ e.context.toTerm, ?_, ?_⟩
    · exact (DeepPositions.listed_iff_represented _ _ _).mpr ⟨⟨e.context, rfl⟩, hs⟩
    · exact (DeepPositions.listed_iff_represented _ _ _).mpr ⟨⟨e.context, rfl⟩, ht⟩
  · rintro ⟨p, K, hs, ht⟩
    obtain ⟨one, left⟩ := (DeepPositions.listed_iff_represented _ _ _).mp hs
    obtain ⟨_, right⟩ := (DeepPositions.listed_iff_represented _ _ _).mp ht
    obtain ⟨L, rfl⟩ := one
    exact ⟨⟨p, L⟩, left, right⟩

end ContextualLocatedEvents

end Mettapedia.OSLF.Binding
