module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedContextualYoneda
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedContextualProducts
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedContextualSums
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.Completeness
public import Mettapedia.TypeTheory.CwfTarskiUniverse
public import Mettapedia.TypeTheory.CwfTarskiUniverseHierarchy

/-!
# The universe of a typed context category

A Russell type class is small at u when it has a representative
formed at u. An internal universe code is a term class at the type u.
The representative witnessing smallness need not be the representative
chosen for the quotient. Furthermore, type equality may initially be
witnessed in a higher universe.

Conversion completeness followed by soundness at u reflects that
equality back to the common level. This is the step needed to compare
the two presheaves without quotienting by arbitrary untyped equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedContextual.Universe

open CategoryTheory TypedEquality TypedEquality.Normalization
open Mettapedia.TypeTheory.CwfTarskiUniverse
open QuotientCwf (QContext tySub totalSub)

variable {H L : Type} [UniverseLevel.LevelOrder L] {S : Setting H L}

structure Stage (S : Setting H L) where
  lower : H
  upper : H
  low : S.R.isUniverse lower
  high : S.R.isUniverse upper
  step : S.R.headTyping lower upper

structure Conversion (S : Setting H L) : Prop where
  facts : FormFacts S.R S.roles
  roots : RootPreserving S.R
  heads : HeadPreserving S.R
  algebra : CumulativeAlgebra S.R
  complete : AlgorithmicComplete S.R S.roles

namespace Stage

variable (u : Stage S) {Γ Δ Θ : QContext S.R}

def sort (γ : Context S.R) : TypeOver γ := ⟨.head u.lower,u.upper,u.high,.headType u.step⟩

def carrier (Γ : QContext S.R) : QType S.levels Γ.as := QType.mk S.levels (u.sort Γ.as)

abbrev Code (Γ : QContext S.R) := QuotientCwf.Tm S.levels Γ (u.carrier Γ)

def Small (Γ : QContext S.R) :=
  {A : QType S.levels Γ.as // ∃ X : TypeOver Γ.as, X.level = u.lower ∧ QType.mk S.levels X = A}

def underlying {γ : Context S.R} (x : Term γ (u.sort γ)) : TypeOver γ :=
  ⟨x.code,u.lower,u.low,x.typed⟩

def pack {Γ : QContext S.R} (x : Term Γ.as (u.sort Γ.as)) : u.Code Γ :=
  ⟨QTerm.mk S.levels x,rfl⟩

noncomputable def representative (c : u.Code Γ) : Term Γ.as (u.sort Γ.as) :=
  QuotientCwf.termRepresentative (u.sort Γ.as) c.val c.property

theorem pack_representative (c : u.Code Γ) : u.pack (u.representative c) = c :=
  Subtype.ext (QuotientCwf.termRepresentative_class _ _ _)

noncomputable def decode (c : u.Code Γ) : QType S.levels Γ.as :=
  QType.mk S.levels (u.underlying (u.representative c))

theorem decode_pack (x : Term Γ.as (u.sort Γ.as)) :
    u.decode (u.pack (Γ := Γ) x) = QType.mk S.levels (u.underlying x) := by
  let c := u.pack (Γ := Γ) x
  have same : QTerm.mk S.levels (u.representative c) = QTerm.mk S.levels x :=
    QuotientCwf.termRepresentative_class (u.sort Γ.as) c.val c.property
  exact (QType.mk_eq_iff S.levels _ _).mpr
    ⟨u.lower,u.low,((QTerm.mk_eq_iff S.levels _ _).mp same).2⟩

noncomputable def classify (c : u.Code Γ) : u.Small Γ :=
  ⟨u.decode c, u.underlying (u.representative c),rfl,rfl⟩

theorem onto (Γ : QContext S.R) : Function.Surjective (u.classify (Γ := Γ)) := by
  rintro ⟨A,X,level,rfl⟩
  have typing : Typed S.R Γ.as.raw X.code (.head u.lower) := level ▸ X.formed
  let x : Term Γ.as (u.sort Γ.as) := ⟨X.code,typing⟩
  refine ⟨u.pack x, Subtype.ext ((u.decode_pack (Γ := Γ) x).trans ?_)⟩
  exact congrArg (QType.mk S.levels) (TypeOver.ext rfl level.symm)

theorem one_to_one (normal : Conversion S) (Γ : QContext S.R) :
    Function.Injective (u.decode (Γ := Γ)) := by
  intro a b equal
  let x := u.representative a
  let y := u.representative b
  have same := (QType.mk_eq_iff S.levels (u.underlying x) (u.underlying y)).mp equal
  have compare := TypeEq.algorithm (S := S) normal.complete same Γ.as.formed
  have agree : Equal S.R Γ.as.raw x.code y.code (.head u.lower) :=
    Algorithm.sound (S := S) normal.facts normal.roots normal.heads normal.algebra
      compare Γ.as.formed u.low x.typed y.typed
  have eq : QTerm.mk S.levels x = QTerm.mk S.levels y :=
    (QTerm.mk_eq_iff S.levels x y).mpr ⟨(u.sort Γ.as).isType.refl,agree⟩
  exact (u.pack_representative a).symm.trans ((Subtype.ext eq).trans (u.pack_representative b))

noncomputable def equiv (normal : Conversion S) (Γ : QContext S.R) :
    u.Code Γ ≃ u.Small Γ :=
  Equiv.ofBijective u.classify
    ⟨fun _ _ h => u.one_to_one normal Γ (congrArg Subtype.val h),u.onto Γ⟩

theorem carrier_sub (σ : Δ ⟶ Γ) : tySub (u.carrier Γ) σ = u.carrier Δ := by
  induction σ using Quot.inductionOn with
  | h raw => rfl

def restrict (σ : Δ ⟶ Γ) (c : u.Code Γ) : u.Code Δ :=
  ⟨totalSub c.val σ,(QuotientCwf.totalSub_type c.val σ).trans
    ((congrArg (fun A => tySub A σ) c.property).trans (u.carrier_sub σ))⟩

theorem decode_restrict (σ : Δ ⟶ Γ) (c : u.Code Γ) :
    u.decode (u.restrict σ c) = tySub (u.decode c) σ := by
  obtain ⟨x,rfl⟩ : ∃ x, u.pack x = c := ⟨u.representative c,u.pack_representative c⟩
  induction σ using Quot.inductionOn with
  | h raw =>
    let reindexed : Term Δ.as (u.sort Δ.as) := x.reindex raw
    rw [decode_pack]
    exact u.decode_pack (Γ := Δ) reindexed

def restrictSmall (σ : Δ ⟶ Γ) (A : u.Small Γ) : u.Small Δ :=
  ⟨tySub A.val σ,by
    obtain ⟨X,h,e⟩ := A.property
    rw [← e]
    induction σ using Quot.inductionOn with
    | h raw => exact ⟨X.reindex raw,h,rfl⟩⟩

def codes : (QContext S.R)ᵒᵖ ⥤ Type where
  obj X := u.Code X.unop
  map f := TypeCat.ofHom (u.restrict f.unop)
  map_id _ := by
    ext x
    exact QuotientCwf.totalSub_id x.val
  map_comp f g := by
    ext x
    exact QuotientCwf.totalSub_comp x.val g.unop f.unop

def smallTypes : (QContext S.R)ᵒᵖ ⥤ Type where
  obj X := u.Small X.unop
  map f := TypeCat.ofHom (u.restrictSmall f.unop)
  map_id _ := by
    ext A
    exact Subtype.ext (QuotientCwf.tySub_id A.val)
  map_comp f g := by
    ext A
    exact Subtype.ext (QuotientCwf.tySub_comp A.val g.unop f.unop)

/-- This comparison is natural on the quotient category itself.
Equivalent substitutions do not induce different decoding maps. -/
noncomputable def comparison (normal : Conversion S) : u.codes ≅ u.smallTypes :=
  NatIso.ofComponents (fun X => (u.equiv normal X.unop).toIso) (by
    intro X Y f
    ext x
    exact Subtype.ext (u.decode_restrict f.unop x))

noncomputable def tarski : TarskiUniverse (QuotientCwf.cwf S.levels) where
  univ := u.carrier
  el := u.decode

private theorem cast_val {A B : QuotientCwf.Ty S.levels Γ} (e : A = B)
    (x : QuotientCwf.Tm S.levels Γ A) :
    (TarskiUniverse.castTm (C := QuotientCwf.cwf S.levels) e x).val = x.val := by
  cases e
  rfl

theorem stable : u.tarski.SubstitutionStable where
  univ_sub σ := u.carrier_sub σ
  el_sub := by
    intro Δ Γ c σ
    have same : TarskiUniverse.castTm (C := QuotientCwf.cwf S.levels)
        (u.carrier_sub σ) (QuotientCwf.tmSub c σ) = u.restrict σ c := by
      exact Subtype.ext (cast_val (S := S) (u.carrier_sub σ) (QuotientCwf.tmSub c σ))
    change u.decode _ = tySub (u.decode c) σ
    exact (congrArg (u.decode (Γ := Δ)) same).trans (u.decode_restrict σ c)

/-- A section of the represented universe over every future
substitution and a small source class determine one another. -/
noncomputable def sections (normal : Conversion S) (Γ : QContext S.R) :
    (CwfYoneda.family (QuotientCwf.cwf S.levels) (u.carrier Γ)).sections ≃ u.Small Γ :=
  (CwfYoneda.termSectionEquiv (QuotientCwf.cwf S.levels) (u.carrier Γ)).symm.trans
    (u.equiv normal Γ)

section Families

variable (v w : Stage S) (join : S.R.join u.lower v.lower w.lower)

noncomputable def domain (a : u.Code Γ) := u.underlying (u.representative a)

theorem domain_eq (a : u.Code Γ) :
    TypeEq S.R Γ.as.raw (u.domain a).code
      (QuotientCwf.typeRepresentative (u.decode a)).code :=
  (QType.mk_eq_iff S.levels _ _).mp (QuotientCwf.typeRepresentative_class (u.decode a)).symm

/-- The extension in the quotient was built using a selected type
representative. Use conversion of the last context entry to recover a
body over the actual small domain, at the body's original level. -/
noncomputable def body (a : u.Code Γ) (b : v.Code (QuotientCwf.ext Γ (u.decode a))) :
    TypeOver (extend Γ.as (u.domain a)) where
  code := (v.domain b).code
  level := v.lower
  universeWitness := v.low
  formed := Typed.ctxConv (v.domain b).formed (u.domain_eq a).symm

theorem body_eq (a : u.Code Γ) (b : v.Code (QuotientCwf.ext Γ (u.decode a))) :
    TypeEq S.R (extend Γ.as (u.domain a)).raw (u.body v a b).code
      (QuotientCwf.typeRepresentative (v.decode b)).code := by
  obtain ⟨step,h,eq⟩ := v.domain_eq b
  exact ⟨step,h,Equal.ctxConv eq (u.domain_eq a).symm⟩

noncomputable def piCode (a : u.Code Γ) (b : v.Code (QuotientCwf.ext Γ (u.decode a))) :
    w.Code Γ :=
  w.pack ⟨.pi (u.domain a).code (u.body v a b).code,
    .piForm (u.domain a).formed u.low (u.body v a b).formed v.low join⟩

noncomputable def sigmaCode (a : u.Code Γ) (b : v.Code (QuotientCwf.ext Γ (u.decode a))) :
    w.Code Γ :=
  w.pack ⟨.sigma (u.domain a).code (u.body v a b).code,
    .sigmaForm (u.domain a).formed u.low (u.body v a b).formed v.low join⟩

/-- Mixed universe formation agrees with the independent product
operation on quotient families, including its chosen representatives. -/
theorem pi_decode (a : u.Code Γ) (b : v.Code (QuotientCwf.ext Γ (u.decode a))) :
    w.decode (u.piCode v w join a b) = Products.pi S.levels (u.decode a) (v.decode b) := by
  unfold piCode
  rw [decode_pack]
  apply (QType.mk_eq_iff S.levels _ _).mpr
  obtain ⟨_,hA,eqA⟩ := u.domain_eq a
  obtain ⟨_,hB,eqB⟩ := u.body_eq v a b
  obtain ⟨_,j⟩ := S.levels.join_exists hA hB
  exact ⟨_,(S.levels.join_level j).1,.piCong eqA hA eqB hB j⟩

theorem sigma_decode (a : u.Code Γ) (b : v.Code (QuotientCwf.ext Γ (u.decode a))) :
    w.decode (u.sigmaCode v w join a b) = Sums.sigma S.levels (u.decode a) (v.decode b) := by
  unfold sigmaCode
  rw [decode_pack]
  apply (QType.mk_eq_iff S.levels _ _).mpr
  obtain ⟨_,hA,eqA⟩ := u.domain_eq a
  obtain ⟨_,hB,eqB⟩ := u.body_eq v a b
  obtain ⟨_,j⟩ := S.levels.join_exists hA hB
  exact ⟨_,(S.levels.join_level j).1,.sigmaCong eqA hA eqB hB j⟩

/-- Cumulative transport retains the original type class. -/
noncomputable def raise (le : S.R.cumulative u.lower v.lower) (a : u.Code Γ) : v.Code Γ :=
  v.pack ⟨(u.domain a).code,.cumul (u.domain a).formed le⟩

theorem raise_decode (le : S.R.cumulative u.lower v.lower) (a : u.Code Γ) :
    v.decode (u.raise v le a) = u.decode a := by
  unfold raise
  rw [decode_pack]
  exact (QType.mk_eq_iff S.levels _ _).mpr (u.domain a).isType.refl

theorem raise_comp (normal : Conversion S)
    (ab : S.R.cumulative u.lower v.lower) (bc : S.R.cumulative v.lower w.lower)
    (ac : S.R.cumulative u.lower w.lower) (a : u.Code Γ) :
    v.raise w bc (u.raise v ab a) = u.raise w ac a := by
  apply w.one_to_one normal Γ
  rw [raise_decode,raise_decode,raise_decode]

theorem raise_restrict (normal : Conversion S) (le : S.R.cumulative u.lower v.lower)
    (σ : Δ ⟶ Γ) (a : u.Code Γ) :
    v.restrict σ (u.raise v le a) = u.raise v le (u.restrict σ a) := by
  apply v.one_to_one normal Δ
  rw [decode_restrict,raise_decode,raise_decode,decode_restrict]

/-- A higher code for the lower universe represents its entire
typed term fibre, which by the comparison consists of small classes. -/
def next (step : S.R.headTyping u.lower v.lower) (Γ : QContext S.R) : v.Code Γ :=
  v.pack ⟨.head u.lower,.headType step⟩

theorem next_decode (step : S.R.headTyping u.lower v.lower) (Γ : QContext S.R) :
    v.decode (u.next v step Γ) = u.carrier Γ := by
  unfold next
  rw [decode_pack]
  exact (QType.mk_eq_iff S.levels _ _).mpr (u.sort Γ.as).isType.refl

end Families

end Stage

section Paths

open QuotientComprehensionSyntax (chosenTerm chosenTerm_class heq_of_value)

variable {Γ Δ : QContext S.R}

def paths {γ : Context S.R} {A : TypeOver γ} (x y : Term γ A) : TypeOver γ :=
  ⟨.id A.code x.code y.code,A.level,A.universeWitness,
    .idForm A.formed A.universeWitness x.typed y.typed⟩

theorem paths_equal {γ : Context S.R} {A B : TypeOver γ}
    {x y : Term γ A} {x' y' : Term γ B}
    (l : QTerm.mk S.levels x = QTerm.mk S.levels x')
    (r : QTerm.mk S.levels y = QTerm.mk S.levels y') :
    QType.mk S.levels (paths x y) = QType.mk S.levels (paths x' y') := by
  obtain ⟨⟨u,hu,eq⟩,left⟩ := (QTerm.mk_eq_iff S.levels x x').mp l
  have right := ((QTerm.mk_eq_iff S.levels y y').mp r).2
  exact (QType.mk_eq_iff S.levels _ _).mpr ⟨u,hu,.idCong eq hu left right⟩

noncomputable def identityType (A : QuotientCwf.Ty S.levels Γ)
    (x y : QuotientCwf.Tm S.levels Γ A) : QuotientCwf.Ty S.levels Γ :=
  QType.mk S.levels (paths (chosenTerm x) (chosenTerm y))

theorem chosen_reindexed {A : QuotientCwf.Ty S.levels Γ}
    (x : QuotientCwf.Tm S.levels Γ A) (f : Δ.as ⟶ Γ.as) :
    QTerm.mk S.levels ((chosenTerm x).reindex f) =
      QTerm.mk S.levels (chosenTerm (QuotientCwf.tmSub x (QuotientCwf.project f))) := by
  rw [chosenTerm_class,← QTerm.reindex_mk,chosenTerm_class]
  rfl

theorem identity_sub (σ : Δ ⟶ Γ) (A : QuotientCwf.Ty S.levels Γ)
    (x y : QuotientCwf.Tm S.levels Γ A) :
    tySub (identityType A x y) σ =
      identityType (tySub A σ) (QuotientCwf.tmSub x σ) (QuotientCwf.tmSub y σ) := by
  induction σ using Quot.inductionOn with
  | h raw => exact paths_equal (chosen_reindexed x raw) (chosen_reindexed y raw)

noncomputable def identityFormation (S : Setting H L) :
    ContextualIdentityTypes.IdentityFormation (QuotientCwf.cwf S.levels) where
  idTy := identityType
  idTy_sub := identity_sub

def rawRefl {γ : Context S.R} {A : TypeOver γ} (x : Term γ A) : Term γ (paths x x) :=
  ⟨.refl x.code,.reflIntro x.typed⟩

noncomputable def reflexivity {A : QuotientCwf.Ty S.levels Γ} (x : QuotientCwf.Tm S.levels Γ A) :
    QuotientCwf.Tm S.levels Γ (identityType A x x) :=
  ⟨QTerm.mk S.levels (rawRefl (chosenTerm x)),rfl⟩

theorem refl_equal {γ : Context S.R} {A B : TypeOver γ} {x : Term γ A} {y : Term γ B}
    (e : QTerm.mk S.levels x = QTerm.mk S.levels y) :
    QTerm.mk S.levels (rawRefl x) = QTerm.mk S.levels (rawRefl y) :=
  (QTerm.mk_eq_iff S.levels _ _).mpr
    ⟨(QType.mk_eq_iff S.levels _ _).mp (paths_equal e e),
     .reflCong ((QTerm.mk_eq_iff S.levels x y).mp e).2⟩

theorem reflexivity_sub (σ : Δ ⟶ Γ) {A : QuotientCwf.Ty S.levels Γ}
    (x : QuotientCwf.Tm S.levels Γ A) :
    HEq (QuotientCwf.tmSub (reflexivity x) σ) (reflexivity (QuotientCwf.tmSub x σ)) := by
  apply heq_of_value
  induction σ using Quot.inductionOn with
  | h raw => exact refl_equal (chosen_reindexed x raw)

noncomputable def identityReflexivity (S : Setting H L) :
    ContextualIdentityTypes.IdentityReflexivity (QuotientCwf.cwf S.levels) (identityFormation S) where
  refl := reflexivity
  refl_sub := reflexivity_sub

variable (u : Stage S)

noncomputable def Stage.endpoint (a : u.Code Γ) (x : QuotientCwf.Tm S.levels Γ (u.decode a)) :
    Term Γ.as (u.domain a) :=
  QuotientCwf.termRepresentative (u.domain a) x.val x.property

theorem Stage.endpoint_class (a : u.Code Γ) (x : QuotientCwf.Tm S.levels Γ (u.decode a)) :
    QTerm.mk S.levels (u.endpoint a x) = QTerm.mk S.levels (chosenTerm x) :=
  (QuotientCwf.termRepresentative_class (u.domain a) x.val x.property).trans (chosenTerm_class x).symm

noncomputable def Stage.idCode (a : u.Code Γ) (x y : QuotientCwf.Tm S.levels Γ (u.decode a)) :
    u.Code Γ :=
  u.pack ⟨(paths (u.endpoint a x) (u.endpoint a y)).code,
    (paths (u.endpoint a x) (u.endpoint a y)).formed⟩

theorem Stage.id_decode (a : u.Code Γ) (x y : QuotientCwf.Tm S.levels Γ (u.decode a)) :
    u.decode (u.idCode a x y) = identityType (u.decode a) x y := by
  unfold idCode
  rw [Stage.decode_pack]
  exact paths_equal (u.endpoint_class a x) (u.endpoint_class a y)

end Paths

namespace Hierarchy

open CwfTarskiUniverseHierarchy
variable {I : Type} (levels : I → Stage S)

noncomputable def family : TarskiUniverseFamily I (QuotientCwf.cwf S.levels) where
  univ Γ i := (levels i).carrier Γ
  el {_ i} c := (levels i).decode c

theorem stable : (family levels).SubstitutionStable where
  univ_sub i σ := (levels i).carrier_sub σ
  el_sub := by
    intro Δ Γ i c σ
    exact (levels i).stable.el_sub c σ

noncomputable def cumulative : (family levels).StrictlyCumulative
    (fun i j => S.R.cumulative (levels i).lower (levels j).lower) where
  liftCode {i j} le {_} a := (levels i).raise (levels j) le a
  el_liftCode {i j} le {_} a := (levels i).raise_decode (levels j) le a

noncomputable def identities : (family levels).IdClosed (identityFormation S) where
  idCode {_ i} a x y := (levels i).idCode a x y
  el_idCode {_ i} a x y := (levels i).id_decode a x y

/- A join such as max(i,i) may be a different expression for
the same level. Use the actual join rule and an explicit cumulative
comparison back to i. -/
variable (join : I → Stage S)
    (forms : ∀ i, S.R.join (levels i).lower (levels i).lower (join i).lower)
    (back : ∀ i, S.R.cumulative (join i).lower (levels i).lower)

noncomputable def products : (family levels).PiClosed (Products.qualified S.levels) where
  piCode {_ i} a b := (join i).raise (levels i) (back i)
    ((levels i).piCode (levels i) (join i) (forms i) a b)
  el_piCode {_ i} a b := ((join i).raise_decode (levels i) (back i) _).trans
    ((levels i).pi_decode (levels i) (join i) (forms i) a b)

noncomputable def sums : (family levels).SigmaClosed (Sums.qualified S.levels) where
  sigmaCode {_ i} a b := (join i).raise (levels i) (back i)
    ((levels i).sigmaCode (levels i) (join i) (forms i) a b)
  el_sigmaCode {_ i} a b := ((join i).raise_decode (levels i) (back i) _).trans
    ((levels i).sigma_decode (levels i) (join i) (forms i) a b)

end Hierarchy

namespace Stage

variable {Γ Δ : QContext S.R} (u v w : Stage S)

/-- Even when a code has a complicated representative and only
converts to a universe, its level must be strictly higher than that
universe. Reduction preserves the original, smaller typing. -/
theorem strictly_above (normal : Conversion S) (c : v.Code Γ)
    (same : v.decode c = u.carrier Γ) :
    S.levels.level u.lower < S.levels.level v.lower := by
  let A := v.domain c
  have eq := (QType.mk_eq_iff S.levels A (u.sort Γ.as)).mp same
  obtain ⟨X,red,form⟩ := normal.facts.typeForm A.isType Γ.as.formed
  obtain ⟨h,rfl,agree⟩ := (normal.facts.forms (TypeEq.trans S.levels eq.symm red.typeEq)
    Γ.as.formed (.inl ⟨u.lower,rfl⟩) form).head_left
  have value : Typed S.R Γ.as.raw (.head h) (.head v.lower) :=
    (Reduces.preserve (S := S) normal.facts normal.roots normal.heads Γ.as.formed
      red.red.reduces A.formed).1
  obtain ⟨k,typed,below⟩ := Typed.generation value
  obtain ⟨isUniverse,level⟩ := HeadSame.level S.levels agree
  obtain ⟨hk,up⟩ := S.levels.universe_typing (isUniverse.mp u.low) typed
  have cum := TypeLe.cumulative_of_heads (S := S) normal.facts normal.algebra
    Γ.as.formed below hk (IsType.refl (IsType.head_of_universe (S := S) hk)) rfl
  have height := (S.levels.cumulative_universe cum).2.2
  rw [up,← level] at height
  exact UniverseLevel.LevelOrder.lt_of_succ_le height

theorem no_self_code (normal : Conversion S) (c : u.Code Γ) : u.decode c ≠ u.carrier Γ :=
  fun eq => (lt_irrefl _) (u.strictly_above u normal c eq)

open Mettapedia.GSLT.Core.ContextualLadder.TypeOver (extensionSubstitution)

/-- The base of the substituted body has the decoded substituted
domain. Use the decoding equation before extending the substitution. -/
noncomputable def liftAt (σ : Δ ⟶ Γ) {A : QuotientCwf.Ty S.levels Γ}
    {B : QuotientCwf.Ty S.levels Δ} (eq : B = tySub A σ) :
    QuotientCwf.ext Δ B ⟶ QuotientCwf.ext Γ A := by
  subst B
  exact extensionSubstitution (C := QuotientCwf.cwf S.levels) σ A

private theorem typeFormer_sub (σ : Δ ⟶ Γ) {A : QuotientCwf.Ty S.levels Γ}
    {B : QuotientCwf.Ty S.levels Δ} (eq : B = tySub A σ)
    (C : QuotientCwf.Ty S.levels (QuotientCwf.ext Γ A)) :
    tySub (Products.pi S.levels A C) σ =
      Products.pi S.levels B (tySub C (liftAt σ eq)) ∧
    tySub (Sums.sigma S.levels A C) σ =
      Sums.sigma S.levels B (tySub C (liftAt σ eq)) := by
  subst B
  exact ⟨Products.formation_substitution S.levels σ A C,Sums.formation_substitution S.levels σ A C⟩

theorem former_substitution (normal : Conversion S)
    (join : S.R.join u.lower v.lower w.lower) (σ : Δ ⟶ Γ)
    (a : u.Code Γ) (b : v.Code (QuotientCwf.ext Γ (u.decode a))) :
    let a' := u.restrict σ a
    let b' := v.restrict (liftAt σ (u.decode_restrict σ a)) b
    w.restrict σ (u.piCode v w join a b) = u.piCode v w join a' b' ∧
    w.restrict σ (u.sigmaCode v w join a b) = u.sigmaCode v w join a' b' := by
  have parts := typeFormer_sub σ (u.decode_restrict σ a) (v.decode b)
  constructor
  · apply w.one_to_one normal Δ
    rw [decode_restrict,pi_decode,pi_decode,decode_restrict v]
    exact parts.1
  · apply w.one_to_one normal Δ
    rw [decode_restrict,sigma_decode,sigma_decode,decode_restrict v]
    exact parts.2

end Stage

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedContextual.Universe
