module

public import Mettapedia.Logic.TierZero.Certification.Models

/-!
# Derived rules: derivations with holes and the free monad of a judgment signature

A **derivation with holes** (`Signature.Free S H j`) is a derivation of `j` whose leaves may be
holes from a family `H`: a derivation in the extension of `S` by the holes as axioms
(`Signature.axioms`), so that a hole is a premise-free rule at its judgment. Filling every hole
with a derivation with holes (`Signature.Free.bind`) is the substitution of the free monad of the
signature's rules. A closed derivation is one with no holes (`Signature.freeEquiv`).

A **derived-rule morphism** (`Signature.DerivedMorphism`) from `S` to `T` along an encoding `e` of
judgments sends each rule of `S` to a `T`-derivation of the encoded conclusion whose holes are the
rule's premise positions, at the encoded premises: the rule becomes a derived rule of `T`, as
HOL's `SYM` is derived from `REFL` and `MK_COMB`. It pulls every algebra of `T` back to an algebra
of `S` (`DerivedMorphism.pullback`), and it maps derivations to derivations by interpretation in
the pullback of the generated algebra (`DerivedMorphism.map`), the way a translation of signatures
does (`SignatureMap.translate`). All of these constructions compute.

## Results

* **The monad laws**: `Free.bind_hole` (by definition), `Free.bind_holes`, `Free.bind_bind`.
  Interpreting a derivation with holes is natural in the algebra (`Free.map_interpret`), and
  interpreting after filling holes is interpreting with each hole valued by its filling
  (`Free.interpret_bind`).
* **Closed derivations with holes are the derivations** (`Signature.freeEquiv`): the inclusion of
  a signature in its extension by no axioms is adequate (`Signature.noHoles_adequate`), and the
  equivalence is the one adequacy gives (`Signature.freeEquiv_symm`).
* **Derived-rule morphisms act on derivations** (`DerivedMorphism.map`, computed rule by rule by
  `DerivedMorphism.map_node`); interpreting after the map is interpreting in the pullback
  (`DerivedMorphism.interpret_map`). They preserve provability (`DerivedMorphism.provable`), and
  each gives an interpretation in the sense of `Models` (`DerivedMorphism.toInterpretation`): the
  provability-level statement is the truncation of this one.
* **Every translation of signatures is a derived-rule morphism** whose derived rules are single
  rules (`SignatureMap.toDerived`), and the two maps agree (`SignatureMap.toDerived_map`).
* **Derived rules compose** (`DerivedMorphism.comp`), through the translation of derivations with
  holes (`DerivedMorphism.lift`), which commutes with filling holes (`DerivedMorphism.lift_bind`)
  and is read by interpretation in the pullback (`DerivedMorphism.interpret_lift`). Pullbacks
  along a composite are iterated pullbacks (`DerivedMorphism.interpret_comp`), so **the maps
  compose** (`DerivedMorphism.comp_map`): encodings by derived rules form commuting triangles. On
  closed derivations the map is translation (`DerivedMorphism.map_toDerivation`,
  `DerivedMorphism.comp_map_lift`).
* **Elaborating derivable axioms is a derived-rule morphism** (`Signature.elaborate`): when every
  added axiom has a derivation, keeping each rule and replacing each axiom by its derivation maps
  the extension back to the signature, and it **retracts the inclusion**
  (`Signature.elaborate_inclusion`, along `Extension.original`). For the computed instances of
  tier 1 (`Computation`) this is elaboration to tier 0, at the level of derivations.

Controls (`Controls`): a derived-rule morphism need not be injective on derivations
(`Controls.derived_not_injective`), unlike an adequate translation; a derived rule of two steps
transfers provability (`Controls.intoPair_provable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.JudgmentDerivation

universe u v w

/-! ## Derivations with holes -/

namespace Signature

/-- **Derivations with holes** from a family `H`: the derivations of the extension of `S` by the
holes as axioms, so that a hole is a premise-free rule at its judgment. -/
abbrev Free (S : Signature.{u}) (H : S.Judgment → Type u) : S.Judgment → Type u :=
  Derivation (S.axioms H).signature

variable {S : Signature.{u}} {H H' H'' : S.Judgment → Type u}

namespace Free

/-- A hole. -/
def hole {j : S.Judgment} (h : H j) : S.Free H j :=
  Derivation.node (S := (S.axioms H).signature) (.inr h) fun e => e.elim

/-- A rule of `S` applied to derivations with holes of its premises. -/
def node {j : S.Judgment} (r : S.Rule j)
    (premises : (p : S.Premise r) → S.Free H (S.hypothesis r p)) : S.Free H j :=
  Derivation.node (S := (S.axioms H).signature) (.inl r) premises

/-- **Induction on derivations with holes**: a property of the holes that every rule preserves
holds of every derivation with holes. -/
@[elab_as_elim]
theorem induction {motive : ∀ j, S.Free H j → Prop}
    (hole : ∀ {j} (h : H j), motive j (Free.hole h))
    (node : ∀ {j} (r : S.Rule j) (premises : (p : S.Premise r) → S.Free H (S.hypothesis r p)),
      (∀ p, motive _ (premises p)) → motive j (Free.node r premises))
    {j : S.Judgment} (t : S.Free H j) : motive j t := by
  refine Derivation.rec (S := (S.axioms H).signature) (motive := fun j t => motive j t) ?_ t
  rintro k (r | h) premises ih
  · exact node r premises ih
  · obtain rfl : premises = fun e => e.elim := funext fun e => e.elim
    exact hole h

/-- **Fill every hole** with a derivation with holes: the substitution of the free monad, the
interpretation in the derivations with holes of `H'` that keeps every rule and replaces every hole
by its filling. -/
def bind {j : S.Judgment} (t : S.Free H j) (f : ∀ {k}, H k → S.Free H' k) : S.Free H' j :=
  interpret ((S.axioms H).extendAlgebra ((S.axioms H').inclusion.pullback (generated _))
    fun h _ => f h) t

@[simp] theorem bind_hole {j : S.Judgment} (h : H j) (f : ∀ {k}, H k → S.Free H' k) :
    (hole h : S.Free H j).bind f = f h :=
  rfl

theorem bind_node {j : S.Judgment} (r : S.Rule j)
    (premises : (p : S.Premise r) → S.Free H (S.hypothesis r p))
    (f : ∀ {k}, H k → S.Free H' k) :
    (node r premises).bind f = node r fun p => (premises p).bind f :=
  rfl

/-- Interpreting a derivation with holes depends only on the values of its holes. -/
private theorem interpret_congr_holes {A : Algebra.{u, v} S}
    {value value' : ∀ {k}, H k → A.Carrier k} (same : ∀ {k} (h : H k), value h = value' h)
    {j : S.Judgment} (t : S.Free H j) :
    interpret ((S.axioms H).extendAlgebra A fun h _ => value h) t =
      interpret ((S.axioms H).extendAlgebra A fun h _ => value' h) t := by
  obtain rfl : @value = @value' := funext fun _ => funext fun h => same h
  rfl

/-- **Interpreting derivations with holes is natural in the algebra**: a homomorphism takes the
interpretation at given values of the holes to the interpretation at their images. -/
theorem map_interpret {A : Algebra.{u, v} S} {B : Algebra.{u, w} S} (f : Hom A B)
    (value : ∀ {k}, H k → A.Carrier k) {j : S.Judgment} (t : S.Free H j) :
    f.map (interpret ((S.axioms H).extendAlgebra A fun h _ => value h) t) =
      interpret ((S.axioms H).extendAlgebra B fun h _ => f.map (value h)) t := by
  refine interpret_naturality (A := (S.axioms H).extendAlgebra A fun h _ => value h)
    (B := (S.axioms H).extendAlgebra B fun h _ => f.map (value h)) ⟨f.map, ?_⟩ t
  rintro _ (r | h) premises
  · exact f.map_conclude r premises
  · rfl

/-- **Interpreting after filling holes** is interpreting with each hole valued by the
interpretation of its filling. -/
theorem interpret_bind {B : Algebra.{u, v} S} (value : ∀ {k}, H' k → B.Carrier k)
    {j : S.Judgment} (t : S.Free H j) (f : ∀ {k}, H k → S.Free H' k) :
    interpret ((S.axioms H').extendAlgebra B fun h _ => value h) (t.bind f) =
      interpret ((S.axioms H).extendAlgebra B fun h _ =>
        interpret ((S.axioms H').extendAlgebra B fun h _ => value h) (f h)) t :=
  map_interpret (A := (S.axioms H').inclusion.pullback (generated _)) (B := B)
    ⟨fun t => interpret ((S.axioms H').extendAlgebra B fun h _ => value h) t, fun _ _ => rfl⟩
    (fun h => f h) t

/-- Filling every hole by itself changes nothing. -/
theorem bind_holes {j : S.Judgment} (t : S.Free H j) : t.bind (fun h => hole h) = t := by
  induction t using Free.induction with
  | hole h => rfl
  | node r premises ih => exact congrArg (node r) (funext ih)

/-- **Associativity of filling.** -/
theorem bind_bind {j : S.Judgment} (t : S.Free H j) (f : ∀ {k}, H k → S.Free H' k)
    (g : ∀ {k}, H' k → S.Free H'' k) :
    (t.bind f).bind g = t.bind fun h => (f h).bind g :=
  interpret_bind (B := (S.axioms H'').inclusion.pullback (generated _)) (fun h => g h) t f

/-- A derivation with holes proves its judgment from the judgments of its holes. -/
theorem provable_withHyps {j : S.Judgment} (t : S.Free H j) :
    (S.axioms fun k => ULift (PLift (Nonempty (H k)))).signature.Provable j :=
  ⟨t.bind fun h => hole ⟨⟨⟨h⟩⟩⟩⟩

end Free

/-! ## Closed derivations -/

/-- No holes. -/
abbrev NoHoles (J : Type u) : J → Type u := fun _ => PEmpty

/-- A closed derivation with holes is a derivation. -/
def Free.toDerivation {j : S.Judgment} (t : S.Free (NoHoles _) j) : Derivation S j :=
  interpret ((S.axioms (NoHoles _)).extendAlgebra (generated S) fun h _ => h.elim) t

end Signature

/-- A derivation as a closed derivation with holes. -/
def Derivation.toFree {S : Signature.{u}} {j : S.Judgment} (d : Derivation S j) :
    S.Free (Signature.NoHoles _) j :=
  (S.axioms (Signature.NoHoles _)).original d

theorem Derivation.toDerivation_toFree {S : Signature.{u}} {j : S.Judgment}
    (d : Derivation S j) : d.toFree.toDerivation = d :=
  (Extension.interpret_original (S.axioms (Signature.NoHoles _)) (generated S)
    (fun h _ => h.elim) d).trans (interpret_generated d)

namespace Signature

variable {S : Signature.{u}}

theorem Free.toFree_toDerivation {j : S.Judgment} (t : S.Free (NoHoles _) j) :
    t.toDerivation.toFree = t := by
  induction t using Free.induction with
  | hole h => exact h.elim
  | node r premises ih => exact congrArg (Free.node r) (funext ih)

variable (S) in
/-- **Closed derivations with holes are the derivations.** -/
def freeEquiv (j : S.Judgment) : S.Free (NoHoles _) j ≃ Derivation S j where
  toFun := Free.toDerivation
  invFun := Derivation.toFree
  left_inv := Free.toFree_toDerivation
  right_inv := Derivation.toDerivation_toFree

variable (S) in
/-- The inclusion of a signature in its extension by no axioms is adequate. -/
theorem noHoles_adequate : (S.axioms (NoHoles _)).inclusion.Adequate where
  rules _ := ⟨Sum.inl_injective, fun
    | .inl r => ⟨r, rfl⟩
    | .inr e => e.elim⟩
  positions _ := Function.bijective_id

variable (S) in
/-- **The equivalence of closed derivations is the one the adequate inclusion gives.** -/
theorem freeEquiv_symm (j : S.Judgment) :
    (S.freeEquiv j).symm = (S.axioms (NoHoles _)).inclusion.equiv S.noHoles_adequate :=
  Equiv.ext fun _ => rfl

/-- A cast of the judgment index commutes with reading a closed derivation with holes. -/
theorem cast_toDerivation {k k' : S.Judgment} (h : k = k') (t : S.Free (NoHoles _) k) :
    (cast (congrArg (S.Free (NoHoles _)) h) t).toDerivation =
      cast (congrArg (Derivation S) h) t.toDerivation := by
  subst h
  rfl

/-! ## Derived-rule morphisms -/

/-- The holes of a rule along an encoding of judgments: its premise positions, at the encoded
premises. -/
abbrev Holes (S : Signature.{u}) {K : Type u} (e : S.Judgment → K) {j : S.Judgment}
    (r : S.Rule j) : K → Type u :=
  fun k => {p : S.Premise r // e (S.hypothesis r p) = k}

/-- A **derived-rule morphism** from `S` to `T` along an encoding `e` of judgments: each rule of
`S` becomes a derivation in `T` of the encoded conclusion, with holes at the encoded premises. -/
structure DerivedMorphism (S T : Signature.{u}) (e : S.Judgment → T.Judgment) where
  /-- The derived rule of each rule. -/
  derive : ∀ {j : S.Judgment} (r : S.Rule j), T.Free (Holes S e r) (e j)

namespace DerivedMorphism

variable {T : Signature.{u}} {e : S.Judgment → T.Judgment} (φ : DerivedMorphism S T e)

/-- **The pullback of an algebra** of `T`: a rule of `S` interprets its derived rule, with each
hole valued by the theorem of its premise. -/
def pullback (B : Algebra.{u, v} T) : Algebra.{u, v} S where
  Carrier j := B.Carrier (e j)
  conclude r args := interpret ((T.axioms (Holes S e r)).extendAlgebra B fun h _ =>
    cast (congrArg B.Carrier h.2) (args h.1)) (φ.derive r)

/-- **The derivation-level map**: interpretation in the pullback of the generated algebra, which
fills each derived rule's holes with the images of the subderivations. -/
def map {j : S.Judgment} (d : Derivation S j) : Derivation T (e j) :=
  interpret (φ.pullback (generated T)) d

theorem map_node {j : S.Judgment} (r : S.Rule j)
    (premises : (p : S.Premise r) → Derivation S (S.hypothesis r p)) :
    φ.map (.node r premises) =
      interpret ((T.axioms (Holes S e r)).extendAlgebra (generated T) fun h _ =>
        cast (congrArg (Derivation T) h.2) (φ.map (premises h.1))) (φ.derive r) :=
  rfl

/-- **Interpreting after the map is interpreting in the pullback.** -/
theorem interpret_map {B : Algebra.{u, v} T} {j : S.Judgment} (d : Derivation S j) :
    interpret B (φ.map d) = interpret (φ.pullback B) d := by
  induction d with
  | node r premises ih =>
      refine (Free.map_interpret (interpretation B) (fun h =>
        cast (congrArg (Derivation T) h.2) (φ.map (premises h.1))) (φ.derive r)).trans ?_
      refine Free.interpret_congr_holes (fun h => ?_) (φ.derive r)
      obtain ⟨p, rfl⟩ := h
      exact ih p

/-- **Derived rules preserve provability.** -/
theorem provable (φ : DerivedMorphism S T e) {j : S.Judgment} (h : S.Provable j) :
    T.Provable (e j) :=
  h.elim fun d => ⟨φ.map d⟩

/-- **The provability-level shadow**: a derived-rule morphism is an interpretation. -/
theorem toInterpretation (φ : DerivedMorphism S T e) : Interpretation S T e where
  derived r := ⟨(φ.derive r).bind fun h => Free.hole ⟨⟨⟨h.1, h.2.symm⟩⟩⟩⟩

end DerivedMorphism

end Signature

/-- **Every translation of signatures is a derived-rule morphism** whose derived rules are single
rules. -/
def SignatureMap.toDerived {S T : Signature.{u}} (F : SignatureMap S T) :
    Signature.DerivedMorphism S T F.judgment where
  derive r := Signature.Free.node (F.rule r) fun p =>
    Signature.Free.hole ⟨F.position r p, F.hypothesis r p⟩

/-- **The two maps agree.** -/
theorem SignatureMap.toDerived_map {S T : Signature.{u}} (F : SignatureMap S T)
    {j : S.Judgment} (d : Derivation S j) : F.toDerived.map d = F.translate d := by
  induction d with
  | node r premises ih =>
      change Derivation.node (F.rule r) (fun p => cast (congrArg (Derivation T)
        (F.hypothesis r p)) (F.toDerived.map (premises (F.position r p)))) = _
      rw [SignatureMap.translate_node]
      exact congrArg (Derivation.node (F.rule r)) (funext fun p => by rw [ih])

/-! ## Composition: derived rules compose, and so do their maps -/

namespace Signature

variable {S T U : Signature.{u}} {e : S.Judgment → T.Judgment} {e' : T.Judgment → U.Judgment}

/-- Holes pushed along an encoding, remembering where they came from. -/
abbrev Push {K L : Type u} (e' : K → L) (H : K → Type u) : L → Type u :=
  fun l => {x : Σ k, H k // e' x.1 = l}

/-- A cast of the judgment index commutes with filling holes. -/
theorem Free.cast_bind {H H' : S.Judgment → Type u} {j j' : S.Judgment} (h : j = j')
    (t : S.Free H j) (f : ∀ {k}, H k → S.Free H' k) :
    (cast (congrArg (S.Free H) h) t).bind f = cast (congrArg (S.Free H') h) (t.bind f) := by
  subst h
  rfl

namespace DerivedMorphism

/-- **Translate a derivation with holes** along a derived-rule morphism: each rule becomes its
derived rule, each hole is kept. -/
def lift (ψ : DerivedMorphism T U e') {H : T.Judgment → Type u} {k : T.Judgment}
    (t : T.Free H k) : U.Free (Push e' H) (e' k) :=
  interpret ((T.axioms H).extendAlgebra
    (ψ.pullback ((U.axioms (Push e' H)).inclusion.pullback (generated _))) fun h _ =>
      (Free.hole ⟨⟨_, h⟩, rfl⟩ : U.Free (Push e' H) (e' _))) t

theorem lift_node (ψ : DerivedMorphism T U e') {H : T.Judgment → Type u} {k : T.Judgment}
    (r : T.Rule k) (premises : (p : T.Premise r) → T.Free H (T.hypothesis r p)) :
    ψ.lift (Free.node r premises) = (ψ.derive r).bind fun hs =>
      cast (congrArg (U.Free (Push e' H)) hs.2) (ψ.lift (premises hs.1)) :=
  rfl

/-- A cast of the judgment index commutes with translation. -/
theorem lift_cast (ψ : DerivedMorphism T U e') {H : T.Judgment → Type u} {k k' : T.Judgment}
    (h : k = k') (t : T.Free H k) :
    ψ.lift (cast (congrArg (T.Free H) h) t) =
      cast (congrArg (U.Free (Push e' H)) (congrArg e' h)) (ψ.lift t) := by
  subst h
  rfl

/-- **Interpreting after translation** is interpreting in the pullback. -/
theorem interpret_lift (ψ : DerivedMorphism T U e') {H : T.Judgment → Type u}
    {B : Algebra.{u, v} U} (value : ∀ {l}, Push e' H l → B.Carrier l) {k : T.Judgment}
    (t : T.Free H k) :
    interpret ((U.axioms (Push e' H)).extendAlgebra B fun h _ => value h) (ψ.lift t) =
      interpret ((T.axioms H).extendAlgebra (ψ.pullback B) fun h _ => value ⟨⟨_, h⟩, rfl⟩)
        t := by
  refine Free.map_interpret
    (A := ψ.pullback ((U.axioms (Push e' H)).inclusion.pullback (generated _)))
    (B := ψ.pullback B)
    ⟨fun t => interpret ((U.axioms (Push e' H)).extendAlgebra B fun h _ => value h) t, ?_⟩
    (fun h => Free.hole ⟨⟨_, h⟩, rfl⟩) t
  intro l r args
  refine (Free.interpret_bind (fun h => value h) (ψ.derive r) fun hs =>
    cast (congrArg (U.Free (Push e' H)) hs.2) (args hs.1)).trans ?_
  refine Free.interpret_congr_holes (fun hs => ?_) (ψ.derive r)
  obtain ⟨p, rfl⟩ := hs
  rfl

/-- **Translation commutes with filling holes.** -/
theorem lift_bind (ψ : DerivedMorphism T U e') {H H₂ : T.Judgment → Type u} {k : T.Judgment}
    (t : T.Free H k) (g : ∀ {k}, H k → T.Free H₂ k) :
    ψ.lift (t.bind g) = (ψ.lift t).bind fun h =>
      cast (congrArg (U.Free (Push e' H₂)) h.2) (ψ.lift (g h.1.2)) :=
  (Free.interpret_bind
    (B := ψ.pullback ((U.axioms (Push e' H₂)).inclusion.pullback (generated _)))
    (fun h => Free.hole ⟨⟨_, h⟩, rfl⟩) t g).trans
    (ψ.interpret_lift (B := (U.axioms (Push e' H₂)).inclusion.pullback (generated _))
      (fun h => cast (congrArg (U.Free (Push e' H₂)) h.2) (ψ.lift (g h.1.2))) t).symm

/-- Close a translated closed derivation: it has no holes. -/
def closeHoles {l : U.Judgment} (t : U.Free (Push e' (NoHoles T.Judgment)) l) :
    U.Free (NoHoles _) l :=
  t.bind fun h => h.1.2.elim

/-- **The composite of derived-rule morphisms**: translate each derived rule. -/
def comp (ψ : DerivedMorphism T U e') (φ : DerivedMorphism S T e) :
    DerivedMorphism S U (fun j => e' (e j)) where
  derive r := (ψ.lift (φ.derive r)).bind fun h =>
    Free.hole ⟨h.1.2.1, (congrArg e' h.1.2.2).trans h.2⟩

/-- **Pullbacks compose**: interpreting in the pullback along a composite is interpreting in the
pullback of the pullback. -/
theorem interpret_comp (ψ : DerivedMorphism T U e') (φ : DerivedMorphism S T e)
    {B : Algebra.{u, v} U} {j : S.Judgment} (d : Derivation S j) :
    interpret ((ψ.comp φ).pullback B) d = interpret (φ.pullback (ψ.pullback B)) d := by
  induction d with
  | node r premises ih =>
      show interpret ((U.axioms (Holes S (fun j => e' (e j)) r)).extendAlgebra B fun h _ =>
          cast (congrArg B.Carrier h.2) (interpret ((ψ.comp φ).pullback B) (premises h.1)))
          ((ψ.lift (φ.derive r)).bind fun h =>
            Free.hole ⟨h.1.2.1, (congrArg e' h.1.2.2).trans h.2⟩) =
        interpret ((T.axioms (Holes S e r)).extendAlgebra (ψ.pullback B) fun h _ =>
          cast (congrArg (ψ.pullback B).Carrier h.2)
            (interpret (φ.pullback (ψ.pullback B)) (premises h.1))) (φ.derive r)
      refine (Free.interpret_bind _ (ψ.lift (φ.derive r)) _).trans ?_
      refine (ψ.interpret_lift _ (φ.derive r)).trans ?_
      refine Free.interpret_congr_holes (fun h => ?_) (φ.derive r)
      obtain ⟨p, rfl⟩ := h
      exact ih p

/-- **Functoriality**: the map of a composite is the composite of the maps. Encodings by derived
rules compose, and their maps on derivations commute. -/
theorem comp_map (ψ : DerivedMorphism T U e') (φ : DerivedMorphism S T e) {j : S.Judgment}
    (d : Derivation S j) : (ψ.comp φ).map d = ψ.map (φ.map d) :=
  (interpret_comp ψ φ d).trans (φ.interpret_map d).symm

/-- On closed derivations, the map of a derived-rule morphism is translation. -/
theorem map_toDerivation (ψ : DerivedMorphism T U e') {k : T.Judgment}
    (t : T.Free (NoHoles _) k) : ψ.map t.toDerivation = (closeHoles (ψ.lift t)).toDerivation := by
  refine (Free.map_interpret (H := NoHoles _) (interpretation (ψ.pullback (generated U)))
    (fun h => h.elim) t).trans ?_
  refine Eq.trans ?_ ((Free.interpret_bind (B := generated U) (H' := NoHoles _)
    (fun h => h.elim) (ψ.lift t) fun h => h.1.2.elim).trans
    (ψ.interpret_lift (B := generated U) _ t)).symm
  exact Free.interpret_congr_holes (fun h => h.elim) t

/-- On derivations, the composite acts as translation after the first map. -/
theorem comp_map_lift (ψ : DerivedMorphism T U e') (φ : DerivedMorphism S T e)
    {j : S.Judgment} (d : Derivation S j) :
    (ψ.comp φ).map d = (closeHoles (ψ.lift (φ.map d).toFree)).toDerivation := by
  rw [← map_toDerivation, Derivation.toDerivation_toFree, comp_map]

end DerivedMorphism

/-! ## Elaborating derivable axioms -/

section Elaboration

variable {A : S.Judgment → Type u}

/-- **Elaboration**: when every added axiom has a derivation, keeping each rule and replacing each
axiom by its derivation is a derived-rule morphism from the extension back to the signature. -/
def elaborate (proofOf : ∀ {j : S.Judgment}, A j → Derivation S j) :
    DerivedMorphism (S.axioms A).signature S id where
  derive r := match r with
    | .inl r => Free.node r fun p => Free.hole ⟨p, rfl⟩
    | .inr x => (S.axioms _).original (proofOf x)

/-- **Elaboration retracts the inclusion**: a derivation that uses no added axiom elaborates to
itself. -/
theorem elaborate_inclusion (proofOf : ∀ {j : S.Judgment}, A j → Derivation S j)
    {j : S.Judgment} (d : Derivation S j) :
    (elaborate proofOf).map ((S.axioms A).original d) = d := by
  induction d with
  | node r premises ih =>
      change Derivation.node r (fun p =>
        (elaborate proofOf).map ((S.axioms A).original (premises p))) = .node r premises
      exact congrArg (Derivation.node r) (funext ih)

end Elaboration

end Signature

end Mettapedia.TypeTheory.JudgmentDerivation

/-! ## Controls -/

namespace Mettapedia.Logic.TierZero.Certification.Controls

open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation
open JudgmentDerivation.Controls (oneRule twoRules)

/-- Both rules of `twoRules` become the one rule of `oneRule`. -/
def merge : Signature.DerivedMorphism twoRules oneRule id where
  derive _ := Signature.Free.node () fun e => e.elim

/-- **A derived-rule morphism need not be injective on derivations.** -/
theorem derived_not_injective :
    merge.map (.node (S := twoRules) (judgment := ()) true fun e => e.elim) =
        merge.map (.node (S := twoRules) (judgment := ()) false fun e => e.elim) ∧
      JudgmentDerivation.Derivation.node (S := twoRules) (judgment := ()) true (fun e => e.elim) ≠
        .node (S := twoRules) (judgment := ()) false fun e => e.elim :=
  ⟨rfl, fun h => Bool.noConfusion (JudgmentDerivation.Derivation.node.inj h).1⟩

/-- A logic with a premise-free rule and a binary rule at its one judgment. -/
def pair : Signature.{0} where
  Judgment := Unit
  Rule _ := Unit ⊕ Unit
  Premise r := match r with
    | .inl _ => Empty
    | .inr _ => Bool
  hypothesis _ _ := ()

/-- `oneRule`'s rule becomes a derivation of two steps: the binary rule of `pair` applied to two
uses of its premise-free rule. -/
def intoPair : Signature.DerivedMorphism oneRule pair id where
  derive _ := Signature.Free.node (.inr ()) fun _ =>
    Signature.Free.node (.inl ()) fun e => e.elim

/-- **A derived rule of two steps transfers provability.** -/
theorem intoPair_provable : pair.Provable () :=
  intoPair.provable (Signature.Provable.rule oneRule (j := ()) () fun e => e.elim)

end Mettapedia.Logic.TierZero.Certification.Controls
