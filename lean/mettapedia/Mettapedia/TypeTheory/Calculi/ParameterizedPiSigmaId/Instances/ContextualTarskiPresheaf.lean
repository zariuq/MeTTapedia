module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ContextualTarski
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SyntacticContextualCategory
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Yoneda

/-!
# Contextual codes and the universe display over the tower syntax

The base consists of well-formed telescopes and typed substitutions.
The Russell side takes every term typed at the given sort. The Tarski
side takes only derivable codes in the given template signature.
The two display maps record actual terms of the selected type.

The comparison uses literal substitution and equality of raw syntax.
It describes the represented families in this presheaf category, with
no assertion that every small presheaf is definable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.RussellTarski.Contextual.Presheaf

open CategoryTheory Opposite SyntacticContextual
open Mettapedia.TypeTheory.UniverseLevel (LevelExpr)

abbrev World := FormedContext Tower.rules
abbrev Level := LevelExpr ℕ
abbrev Psh := Worldᵒᵖ ⥤ Type

variable {count : ℕ} {S : TemplateSignature count} {i j : Level} {Γ Δ Θ : World}

/-- All terms of a universe, before any choice of code. -/
abbrev TypeAt (i : Level) (Γ : World) :=
  {A : Tower.Tm Γ.arity // Tower.HasType Γ.context A (sortTm i)}

abbrev CodeAt (S : TemplateSignature count) (i : Level) (Γ : World) :=
  {a : Code S Γ.arity // HasCode Γ.context a i}

def restrictType (σ : Δ ⟶ Γ) (A : TypeAt i Γ) : TypeAt i Δ :=
  ⟨subst σ.substitution A.val,A.property.substitute σ.typed⟩

def restrictCode (σ : Δ ⟶ Γ) (a : CodeAt S i Γ) : CodeAt S i Δ :=
  ⟨a.val.subst σ.substitution,a.property.substitute σ.typed⟩

def russell (i : Level) : Psh where
  obj X := TypeAt i X.unop
  map f := TypeCat.ofHom (restrictType f.unop)
  map_id X := by
    ext x
    exact subst_ids x.val
  map_comp f g := by
    ext x
    exact (subst_subComp g.unop.substitution f.unop.substitution x.val).symm

def tarski (S : TemplateSignature count) (i : Level) : Psh where
  obj X := CodeAt S i X.unop
  map f := TypeCat.ofHom (restrictCode f.unop)
  map_id X := by
    ext x
    exact Code.subst_ids x.val
  map_comp f g := by
    ext x
    exact (Code.subst_comp g.unop.substitution f.unop.substitution x.val).symm

def read (a : CodeAt S i Γ) : TypeAt i Γ := ⟨decode a.val,a.property.decode_hasType⟩

theorem read_restrict (σ : Δ ⟶ Γ) (a : CodeAt S i Γ) :
    read (restrictCode σ a) = restrictType σ (read a) :=
  Subtype.ext (decode_subst σ.substitution a.val)

def decoding (S : TemplateSignature count) (i : Level) : tarski S i ⟶ russell i where
  app _ := TypeCat.ofHom read
  naturality _ _ f := by
    ext a
    exact read_restrict f.unop a

@[ext] structure Element (i : Level) (Γ : World) where
  type : TypeAt i Γ
  term : Tower.Tm Γ.arity
  typed : Tower.HasType Γ.context term type.val

@[ext] structure InstanceOf (S : TemplateSignature count) (i : Level) (Γ : World) where
  code : CodeAt S i Γ
  term : Tower.Tm Γ.arity
  typed : Tower.HasType Γ.context term (decode code.val)

def restrictElement (σ : Δ ⟶ Γ) (t : Element i Γ) : Element i Δ :=
  ⟨restrictType σ t.type,subst σ.substitution t.term,t.typed.substitute σ.typed⟩

def restrictInstance (σ : Δ ⟶ Γ) (t : InstanceOf S i Γ) : InstanceOf S i Δ :=
  ⟨restrictCode σ t.code,subst σ.substitution t.term,by
    change Tower.HasType _ _ (decode (t.code.val.subst σ.substitution))
    rw [decode_subst]
    exact t.typed.substitute σ.typed⟩

def elements (i : Level) : Psh where
  obj X := Element i X.unop
  map f := TypeCat.ofHom (restrictElement f.unop)
  map_id X := by
    ext t
    · exact subst_ids t.type.val
    · exact subst_ids t.term
  map_comp f g := by
    ext t
    · exact (subst_subComp g.unop.substitution f.unop.substitution t.type.val).symm
    · exact (subst_subComp g.unop.substitution f.unop.substitution t.term).symm

def instances (S : TemplateSignature count) (i : Level) : Psh where
  obj X := InstanceOf S i X.unop
  map f := TypeCat.ofHom (restrictInstance f.unop)
  map_id X := by
    ext t
    · exact Code.subst_ids t.code.val
    · exact subst_ids t.term
  map_comp f g := by
    ext t
    · exact (Code.subst_comp g.unop.substitution f.unop.substitution t.code.val).symm
    · exact (subst_subComp g.unop.substitution f.unop.substitution t.term).symm

def typeOf (i : Level) : elements i ⟶ russell i where
  app _ := TypeCat.ofHom Element.type
  naturality _ _ _ := rfl

def codeOf (S : TemplateSignature count) (i : Level) : instances S i ⟶ tarski S i where
  app _ := TypeCat.ofHom InstanceOf.code
  naturality _ _ _ := rfl

def forget (S : TemplateSignature count) (i : Level) : instances S i ⟶ elements i where
  app _ := TypeCat.ofHom fun t => ⟨read t.code,t.term,t.typed⟩
  naturality _ _ f := by
    ext t
    exact Element.ext (read_restrict f.unop t.code) rfl

/-- Giving a Tarski code and an element at its decoded Russell type
gives exactly one element above that code, naturally in the world. -/
theorem comparison (S : TemplateSignature count) (i : Level) :
    IsPullback (forget S i) (codeOf S i) (typeOf i) (decoding S i) := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply (Limits.Types.isPullback_iff ..).mpr
  refine ⟨rfl,?_,?_⟩
  · rintro a b ⟨same,code⟩
    exact InstanceOf.ext code (congrArg Element.term same)
  · intro t c same
    change t.type = read c at same
    have typed := t.typed
    rw [same] at typed
    exact ⟨(⟨c,t.term,typed⟩ : InstanceOf S i X.unop),Element.ext same.symm rfl,rfl⟩

/-- A type at one world and its full family of substitutions. -/
def nameType (A : TypeAt i Γ) : yoneda.obj Γ ⟶ russell i :=
  (yonedaEquiv (X := Γ) (F := russell i)).symm A

def nameCode (a : CodeAt S i Γ) : yoneda.obj Γ ⟶ tarski S i :=
  (yonedaEquiv (X := Γ) (F := tarski S i)).symm a

theorem name_read (a : CodeAt S i Γ) :
    nameCode a ≫ decoding S i = nameType (read a) :=
  yonedaEquiv_symm_naturality_right Γ (decoding S i) a

theorem name_restrict (σ : Δ ⟶ Γ) (a : CodeAt S i Γ) :
    yoneda.map σ ≫ nameCode a = nameCode (restrictCode σ a) :=
  yonedaEquiv_symm_naturality_left σ (tarski S i) a

/-- Without templates, the maps into the code presheaf represent
exactly the independently generated Russell fragment. -/
theorem generated_image (A : TypeAt i Γ) :
    RussellForm Γ.context A.val i ↔
      ∃ c : yoneda.obj Γ ⟶ tarski noTemplates i, c ≫ decoding noTemplates i = nameType A := by
  constructor
  · intro formed
    obtain ⟨code,typed,eq⟩ := formed.elaborates
    let a : CodeAt noTemplates i Γ := ⟨ofGenerated code, HasCode.ofGenerated typed⟩
    have same : read a = A := Subtype.ext ((decode_ofGenerated code).trans eq)
    exact ⟨nameCode a,(name_read a).trans (congrArg nameType same)⟩
  · rintro ⟨c,eq⟩
    have same := (congrArg yonedaEquiv eq).trans
      ((yonedaEquiv (X := Γ) (F := russell i)).apply_symm_apply A)
    let a : CodeAt noTemplates i Γ := yonedaEquiv c
    have val : read a = A := same
    exact (russellForm_iff_code_image ..).mpr
      ⟨toGenerated a.val, a.property.toGenerated,
        (decode_eq_generated_decode a.val).symm.trans (congrArg Subtype.val val)⟩

def asType (A : TypeAt i Γ) : TypeOver Γ := ⟨A.val,.sort i,.sort i,A.property⟩

abbrev extension (A : TypeAt i Γ) : World := extendContext Γ (asType A)
abbrev drop (A : TypeAt i Γ) : extension A ⟶ Γ := projectionHom Γ (asType A)

def display (A : TypeAt i Γ) : yoneda.obj (extension A) ⟶ yoneda.obj Γ :=
  yoneda.map (drop A)

def variableAt (A : TypeAt i Γ) : Element i (extension A) :=
  ⟨restrictType (drop A) A,.var (newestIndex Γ (asType A)),(newestVariable Γ (asType A)).typed⟩

def generic (A : TypeAt i Γ) : yoneda.obj (extension A) ⟶ elements i :=
  (yonedaEquiv (X := extension A) (F := elements i)).symm (variableAt A)

theorem generic_type (A : TypeAt i Γ) : generic A ≫ typeOf i = display A ≫ nameType A :=
  (yonedaEquiv_symm_naturality_right (extension A) (typeOf i) (variableAt A)).trans
    (yonedaEquiv_symm_naturality_left (drop A) (russell i) A).symm

/-- Comprehension represents the entire display pulled back along
the name of A. The inverse pairs the given substitution and term. -/
theorem represented (A : TypeAt i Γ) :
    IsPullback (generic A) (display A) (typeOf i) (nameType A) := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply (Limits.Types.isPullback_iff ..).mpr
  have square := NatTrans.congr_app (generic_type A) X
  refine ⟨square,?_,?_⟩
  · rintro a b ⟨term,base⟩
    change X.unop ⟶ extension A at a b
    change a ≫ drop A = b ≫ drop A at base
    have same := congrArg Element.term term
    apply ContextHom.ext
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact same
    · exact congrFun (congrArg ContextHom.substitution base) k
  · intro t σ same
    change Element i X.unop at t
    change X.unop ⟶ Γ at σ
    change t.type = restrictType σ A at same
    have typed := t.typed
    rw [same] at typed
    let v : Term X.unop ((asType A).reindex σ) := ⟨t.term,typed⟩
    let τ := extendHom σ v
    have base : (display A).app X τ = σ := extendHom_projection σ v
    refine ⟨τ,Element.ext ?_ rfl,base⟩
    have under := ConcreteCategory.congr_hom square τ
    change ((generic A).app X τ).type = (nameType A).app X ((display A).app X τ) at under
    rw [base] at under
    exact under.trans same.symm

/-- The same represented display classifies a contextual code.
Cancelling the decoding pullback identifies the whole family, including
the terms over nonidentity substitutions. -/
theorem represented_code (a : CodeAt S i Γ) :
    ∃ g : yoneda.obj (extension (read a)) ⟶ instances S i,
      IsPullback g (display (read a)) (codeOf S i) (nameCode a) ∧
      g ≫ forget S i = generic (read a) := by
  have square := comparison S i
  have eq : generic (read a) ≫ typeOf i =
      (display (read a) ≫ nameCode a) ≫ decoding S i := by
    rw [Category.assoc,name_read,generic_type]
  let g := square.lift _ _ eq
  have top : g ≫ forget S i = generic (read a) := square.lift_fst _ _ eq
  refine ⟨g,?_,top⟩
  apply IsPullback.of_right _ (square.lift_snd _ _ eq) square
  rw [top,name_read]
  exact represented (read a)

/-- The context of the generic element of a universe. -/
def point (i : Level) : World where
  arity := 1
  context := .snoc .nil (sortTm i)
  wellFormed := .snoc .nil (.headType (.sort i)) (.sort (.succ i))

def neutral (i : Level) : TypeAt i (point i) := ⟨.var (0 : Fin 1),.var (0 : Fin 1)⟩

def classify (A : TypeAt i Γ) : Γ ⟶ point i where
  substitution _ := A.val
  typed := by
    intro k
    change Fin 1 at k
    have eq : k = 0 := Subsingleton.elim ..
    subst k
    exact A.property

theorem neutral_restrict (A : TypeAt i Γ) :
    restrictType (classify A) (neutral i) = A := Subtype.ext rfl

theorem classify_restrict (σ : Δ ⟶ Γ) (A : TypeAt i Γ) :
    classify (restrictType σ A) = σ ≫ classify A :=
  ContextHom.ext (by funext k; rfl)

/-- Every way of naming the generic type determines a natural choice
of code at all worlds. The typing of the arrow matters here. -/
def substituteCode (c : CodeAt S i (point i)) : russell i ⟶ tarski S i where
  app X := TypeCat.ofHom fun A => restrictCode (classify A) c
  naturality X Y f := by
    ext A
    exact Subtype.ext (Code.subst_comp f.unop.substitution (classify A).substitution c.val).symm

/-- A natural section exists exactly when the template signature
can denote the neutral universe variable in its own telescope. -/
theorem split_iff (S : TemplateSignature count) (i : Level) :
    (∃ write : russell i ⟶ tarski S i, write ≫ decoding S i = 𝟙 _) ↔
      ∃ c : CodeAt S i (point i), read c = neutral i := by
  constructor
  · rintro ⟨choose,same⟩
    exact ⟨choose.app _ (neutral i),ConcreteCategory.congr_hom
      (NatTrans.congr_app same (op (point i))) (neutral i)⟩
  · rintro ⟨code,eq⟩
    refine ⟨substituteCode code,?_⟩
    ext X A
    exact (read_restrict (classify A) code).trans
      ((congrArg (restrictType (classify A)) eq).trans (neutral_restrict A))

/-- Every natural choice is recovered from this one generic code. -/
theorem determined (write : russell i ⟶ tarski S i) :
    substituteCode (S := S) (i := i) (write.app (op (point i)) (neutral i)) = write := by
  ext X A
  have act := NatTrans.naturality_apply write (classify (i := i) (Γ := X.unop) A).op (neutral i)
  exact act.symm

private theorem generated_not_variable {n : ℕ} (a : RussellTarski.Code n) (x : Fin n) :
    RussellTarski.decode a ≠ .var x := by
  induction a with
  | lift _ _ _ ih => exact ih x
  | _ => simp [RussellTarski.decode]

theorem no_generated_section (i : Level) :
    ¬ ∃ write : russell i ⟶ tarski noTemplates i, write ≫ decoding noTemplates i = 𝟙 _ := by
  intro sectionExists
  obtain ⟨a,eq⟩ := (split_iff noTemplates i).mp sectionExists
  exact generated_not_variable (toGenerated a.val) (0 : Fin 1)
    ((decode_eq_generated_decode a.val).symm.trans (congrArg Subtype.val eq))

/-- A single typed parameter at this level. A use requires a typed
substitution, including when its value is an open dependent family. -/
def parameter (i : Level) : TemplateSignature 1 :=
  fun _ => ⟨1,(point i).context,(point i).wellFormed,(neutral i).val,i,(neutral i).property⟩

theorem parameter_section (i : Level) :
    ∃ write : russell i ⟶ tarski (parameter i) i, write ≫ decoding (parameter i) i = 𝟙 _ := by
  apply (split_iff _ _).mpr
  exact ⟨⟨.template 0 ids,.template (CtxMor.identity _ _)⟩,Subtype.ext rfl⟩

/-- Successor formation selects the actual lower universe as a type
at the next level. -/
def universeCode (S : TemplateSignature count) (i : Level) (Γ : World) :
    CodeAt S (.succ i) Γ := ⟨.univ i,.univ i⟩

def raiseType (le : Tower.Cumulative (.sort i) (.sort j)) : russell i ⟶ russell j where
  app _ := TypeCat.ofHom fun A => ⟨A.val,.cumul A.property le⟩
  naturality _ _ _ := rfl

def raiseCode (S : TemplateSignature count) (le : Tower.Cumulative (.sort i) (.sort j)) :
    tarski S i ⟶ tarski S j where
  app _ := TypeCat.ofHom fun a => ⟨.lift i j a.val,.lift a.property le⟩
  naturality _ _ _ := rfl

theorem raise_read (S : TemplateSignature count) (le : Tower.Cumulative (.sort i) (.sort j)) :
    raiseCode S le ≫ decoding S j = decoding S i ≫ raiseType le := by
  ext X a
  exact Subtype.ext rfl

/-- A lift can make a new code even at the same level. Its decoded
display agrees with the old one. -/
theorem distinct_lifts (S : TemplateSignature count) (Γ : World) :
    ∃ a b : CodeAt S Tower.zero Γ, a ≠ b ∧ read a = read b ∧
      nameCode a ≠ nameCode b ∧ nameCode a ≫ decoding S Tower.zero =
        nameCode b ≫ decoding S Tower.zero := by
  let a : CodeAt S Tower.zero Γ := ⟨.ground,.ground⟩
  let b : CodeAt S Tower.zero Γ := ⟨.lift _ _ .ground,.lift .ground (fun _ => le_rfl)⟩
  have diff : a ≠ b := fun eq => by cases congrArg Subtype.val eq
  refine ⟨a,b,diff,Subtype.ext rfl,?_,?_⟩
  · exact fun eq => diff ((yonedaEquiv (X := Γ) (F := tarski S Tower.zero)).symm.injective eq)
  · rw [name_read,name_read]
    exact congrArg nameType (Subtype.ext rfl)

abbrev empty : World := emptyContext Tower.rules

def toTerminal (i : Level) : russell i ⟶ yoneda.obj empty where
  app X := TypeCat.ofHom fun _ => toEmpty X.unop
  naturality X Y f := by
    ext A
    exact (toEmpty_unique Y.unop (f.unop ≫ toEmpty X.unop)).symm

/-- An element of the lower universe supplies an actual term of the
upper display at the universe code, in every context. -/
def next (S : TemplateSignature count) (i : Level) : russell i ⟶ instances S (.succ i) where
  app X := TypeCat.ofHom fun A => ⟨universeCode S i X.unop,A.val,A.property⟩
  naturality _ _ _ := rfl

/-- The upper code classifies exactly the presheaf of lower types.
The fibre is recovered by the term in the upper display. -/
theorem successor (S : TemplateSignature count) (i : Level) :
    IsPullback (next S i) (toTerminal i) (codeOf S (.succ i))
      (nameCode (universeCode S i empty)) := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply (Limits.Types.isPullback_iff ..).mpr
  refine ⟨rfl,?_,?_⟩
  · rintro a b ⟨same,_⟩
    exact Subtype.ext (congrArg InstanceOf.term same)
  · intro t σ eq
    change InstanceOf S (.succ i) X.unop at t
    change t.code = universeCode S i X.unop at eq
    have typed := t.typed
    rw [eq] at typed
    exact ⟨(⟨t.term,typed⟩ : TypeAt i X.unop),InstanceOf.ext eq.symm rfl,
      (toEmpty_unique X.unop σ).symm⟩

/-- A code at a higher level has precisely the old terms. The
universe of the code changes while the term is preserved. -/
def raiseInstance (S : TemplateSignature count) (le : Tower.Cumulative (.sort i) (.sort j)) :
    instances S i ⟶ instances S j where
  app _ := TypeCat.ofHom fun t => ⟨⟨.lift i j t.code.val,.lift t.code.property le⟩,
    t.term,t.typed⟩
  naturality _ _ _ := rfl

theorem cumulative (S : TemplateSignature count) (le : Tower.Cumulative (.sort i) (.sort j)) :
    IsPullback (raiseInstance S le) (codeOf S i) (codeOf S j) (raiseCode S le) := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply (Limits.Types.isPullback_iff ..).mpr
  refine ⟨rfl,?_,?_⟩
  · rintro a b ⟨same,code⟩
    exact InstanceOf.ext code (congrArg (fun t : InstanceOf S j X.unop => t.term) same)
  · intro t c same
    change InstanceOf S j X.unop at t
    change t.code = (raiseCode S le).app X c at same
    have typed := t.typed
    rw [same] at typed
    exact ⟨(⟨c,t.term,typed⟩ : InstanceOf S i X.unop),InstanceOf.ext same.symm rfl,rfl⟩

theorem levels_compose {k : Level} (ab : Tower.Cumulative (.sort i) (.sort j))
    (bc : Tower.Cumulative (.sort j) (.sort k)) :
    raiseType ab ≫ raiseType bc = raiseType (i := i) (j := k)
      (fun ρ => Nat.le_trans (ab ρ) (bc ρ)) := by
  ext X a
  exact Subtype.ext rfl

theorem lifts_agree (S : TemplateSignature count) {k : Level}
    (ab : Tower.Cumulative (.sort i) (.sort j)) (bc : Tower.Cumulative (.sort j) (.sort k)) :
    raiseCode S ab ≫ raiseCode S bc ≫ decoding S k =
      raiseCode S (i := i) (j := k) (fun ρ => Nat.le_trans (ab ρ) (bc ρ)) ≫ decoding S k := by
  rw [raise_read,← Category.assoc,raise_read,Category.assoc,levels_compose]
  exact (raise_read S (i := i) (j := k) (fun ρ => Nat.le_trans (ab ρ) (bc ρ))).symm

/-- A substitution between the bases of two codes extends by the
newly bound variable. The target type of that variable is forced by
the decoding equation. -/
def under (σ : Δ ⟶ Γ) (a : CodeAt S i Γ) :
    extension (read (restrictCode σ a)) ⟶ extension (read a) where
  substitution := liftSub σ.substitution
  typed := by
    change CtxMor Tower.rules (.snoc Γ.context (decode a.val))
      (.snoc Δ.context (decode (a.val.subst σ.substitution))) _
    rw [decode_subst]
    exact CtxMor.lift σ.typed (decode a.val)

theorem under_projection (σ : Δ ⟶ Γ) (a : CodeAt S i Γ) :
    under σ a ≫ drop (read a) = drop (read (restrictCode σ a)) ≫ σ := by
  apply ContextHom.ext
  funext k
  change rename wk (σ.substitution k) = subst projection (σ.substitution k)
  exact (subst_projection _).symm

def product (a : CodeAt S i Γ) (b : CodeAt S j (extension (read a))) :
    CodeAt S (.max i j) Γ := ⟨.pi a.val b.val,.pi a.property b.property⟩

def sum (a : CodeAt S i Γ) (b : CodeAt S j (extension (read a))) :
    CodeAt S (.max i j) Γ := ⟨.sigma a.val b.val,.sigma a.property b.property⟩

def identity (a : CodeAt S i Γ) (x y : Term Γ (asType (read a))) :
    CodeAt S i Γ := ⟨.id a.val x.code y.code,.id a.property x.typed y.typed⟩

/-- Independent Russell formation at the maximum of the two source
levels. The second type is allowed to use the first variable. -/
def functionType (A : TypeAt i Γ) (B : TypeAt j (extension A)) :
    TypeAt (.max i j) Γ :=
  ⟨.pi A.val B.val,.piForm A.property (.sort _) B.property (.sort _) (.sorts _ _)⟩

def pairType (A : TypeAt i Γ) (B : TypeAt j (extension A)) :
    TypeAt (.max i j) Γ :=
  ⟨.sigma A.val B.val,.sigmaForm A.property (.sort _) B.property (.sort _) (.sorts _ _)⟩

theorem product_substitution (σ : Δ ⟶ Γ) (a : CodeAt S i Γ)
    (b : CodeAt S j (extension (read a))) :
    yoneda.map σ ≫ nameCode (product a b) ≫ decoding S (.max i j) =
      nameType (functionType (read (restrictCode σ a)) (read (restrictCode (under σ a) b))) := by
  rw [← Category.assoc,name_restrict,name_read]
  exact congrArg nameType (Subtype.ext rfl)

theorem sum_substitution (σ : Δ ⟶ Γ) (a : CodeAt S i Γ)
    (b : CodeAt S j (extension (read a))) :
    yoneda.map σ ≫ nameCode (sum a b) ≫ decoding S (.max i j) =
      nameType (pairType (read (restrictCode σ a)) (read (restrictCode (under σ a) b))) := by
  rw [← Category.assoc,name_restrict,name_read]
  exact congrArg nameType (Subtype.ext rfl)

def argument (σ : Δ ⟶ Γ) (a : CodeAt S i Γ) (x : Term Γ (asType (read a))) :
    Term Δ (asType (read (restrictCode σ a))) where
  code := subst σ.substitution x.code
  typed := by
    change Tower.HasType Δ.context _ (decode (a.val.subst σ.substitution))
    rw [decode_subst]
    exact x.typed.substitute σ.typed

theorem identity_substitution (σ : Δ ⟶ Γ) (a : CodeAt S i Γ)
    (x y : Term Γ (asType (read a))) :
    yoneda.map σ ≫ nameCode (identity a x y) =
      nameCode (identity (restrictCode σ a) (argument σ a x) (argument σ a y)) := by
  rw [name_restrict]
  exact congrArg nameCode (Subtype.ext rfl)

/-- When a type has no name in a given signature, not even
a presentation of its entire Yoneda family can supply one. -/
theorem name_iff (S : TemplateSignature count) (A : TypeAt i Γ) :
    (∃ c : yoneda.obj Γ ⟶ tarski S i, c ≫ decoding S i = nameType A) ↔
      ∃ a : CodeAt S i Γ, read a = A := by
  constructor
  · rintro ⟨c,eq⟩
    exact ⟨yonedaEquiv c,(congrArg yonedaEquiv eq).trans
      ((yonedaEquiv (X := Γ) (F := russell i)).apply_symm_apply A)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨nameCode a,name_read a⟩

/-- The neutral family B x over A, B and x has no generated code.
Adding its declared telescope makes all its substitutions nameable. -/
def familyBase : World := ⟨3,familyContextABX,familyTemplate.contextWellFormed⟩

def family : TypeAt familyCodomainLevel familyBase :=
  ⟨familyBody,familyBody_hasType⟩

theorem open_family :
    (¬ ∃ c : yoneda.obj familyBase ⟶ tarski noTemplates familyCodomainLevel,
        c ≫ decoding noTemplates familyCodomainLevel = nameType family) ∧
    ∀ {Δ : World} (σ : Δ ⟶ familyBase),
      ∃ c : yoneda.obj Δ ⟶ tarski familyTemplates familyCodomainLevel,
        c ≫ decoding familyTemplates familyCodomainLevel = yoneda.map σ ≫ nameType family := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨a,eq⟩ := (name_iff noTemplates family).mp ⟨c,h⟩
    have impossible : ∀ {n} (x : RussellTarski.Code n) (f y : Tower.Tm n),
        RussellTarski.decode x ≠ .app f y := by
      intro n x
      induction x with
      | lift _ _ _ ih => exact ih
      | _ => simp [RussellTarski.decode]
    exact impossible (toGenerated a.val) (.var (1 : Fin 3)) (.var (0 : Fin 3))
      ((decode_eq_generated_decode a.val).symm.trans (congrArg Subtype.val eq))
  · intro Δ σ
    let a : CodeAt familyTemplates familyCodomainLevel familyBase :=
      ⟨openFamilyCode,openFamilyCode_hasCode⟩
    have eq : read a = family := Subtype.ext decode_openFamilyCode
    refine ⟨yoneda.map σ ≫ nameCode a,?_⟩
    rw [Category.assoc,name_read,eq]

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.RussellTarski.Contextual.Presheaf
