module

public import Mettapedia.GSLT.LanguageDef.ParametricSignature

/-!
# Transport into a larger sort signature

An extension retains each declared head at its old arity. Weakening into
the larger signature therefore keeps the original sort trees, including
the indices of their parameters. A constructor use is transported to the
corresponding declaration with exactly the same arguments. This gives
a strict morphism of binding signatures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Parametric

open Mettapedia.OSLF.Binding

def Extends (H K : Sorts) : Prop := ∀ c n, H c = some n → K c = some n

variable {H K L : Sorts} {U V W : Type}

theorem Extends.trans (h : Extends H K) (k : Extends K L) : Extends H L :=
  fun c n old => k c n (h c n old)

theorem SortExpr.formed_mono (h : Extends H K) {s : SortExpr V} {names : V → Bool}
    (ok : s.formed H names) : s.formed K names := by
  induction s using SortExpr.structuralCases with
  | constructorCase c as ih =>
    simp only [formed, formedArgs_all, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok ⊢
    exact ⟨h _ _ ok.1,fun a ha => ih a ha (ok.2 a ha)⟩
  | _ => simp_all [formed]

namespace Ty

def weaken (h : Extends H K) (a : Ty H V) : Ty K V :=
  ⟨a.expr,a.expr.formed_mono h a.valid⟩

theorem weaken_injective (h : Extends H K) : Function.Injective (weaken (V := V) h) :=
  fun _ _ e => ext (congrArg (Ty.expr (H := K)) e)

theorem weaken_subst (h : Extends H K) (σ : V → Ty H W) (s : Ty H V) :
    (s.subst σ).weaken h = (s.weaken h).subst (weaken h ∘ σ) := by
  ext
  simp [weaken, subst]

@[simp] theorem weaken_arrow (h : Extends H K) (a b : Ty H V) :
    (a.arrow b).weaken h = (a.weaken h).arrow (b.weaken h) := rfl
@[simp] theorem weaken_multi (h : Extends H K) (a : Ty H V) :
    a.multiBinder.weaken h = (a.weaken h).multiBinder := rfl
@[simp] theorem weaken_collection (h : Extends H K)
    (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) (a : Ty H V) :
    (collection k a).weaken h = collection k (a.weaken h) := rfl

end Ty

def Constructor.map (f : V → W) (c : Constructor V) : Constructor W :=
  ⟨c.label,c.fields.map (Field.map f),f c.result,c.syntaxPattern⟩

def Relation.map (f : V → W) (c : Relation V) : Relation W :=
  ⟨c.label,c.inputs.map (Field.map f),c.outputs.map (Field.map f)⟩

def Scheme.weaken {F : Type → Type} (h : Extends H K)
    (move : ∀ {V W}, (V → W) → F V → F W) (s : Scheme H F) : Scheme K F :=
  ⟨s.names,s.distinct,move (Ty.weaken h) s.body⟩

/-- An inclusion specifies the destination site of every source
constructor. Labels, fields, result sorts and notation must all agree. -/
structure Inclusion (h : Extends H K) (cs : Schemes H Constructor)
    (ds : Schemes K Constructor) where
  site : cs.Site → ds.Site
  injective : Function.Injective site
  entry : ∀ i, ds.entry (site i) = (cs.entry i).weaken h Constructor.map

namespace Inclusion

variable {h : Extends H K} {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  (f : Inclusion h cs ds)

/-- In an ordered sum the declarations of the embedded signature occupy
a contiguous interval, independent of the number of their instances. -/
def interval (h : Extends H K) (cs : List (Scheme H Constructor))
    (before after : List (Scheme K Constructor)) :
    Inclusion h (.ofList cs)
      (.ofList (before ++ cs.map (Scheme.weaken h Constructor.map) ++ after)) where
  site := fun i => ⟨before.length + i.val, by
    have hi : i.val < cs.length := i.isLt
    simp
    omega⟩
  injective := by
    intro i j e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  entry := by
    intro i
    have hi : i.val < cs.length := i.isLt
    simp only [Schemes.ofList, List.get_eq_getElem]
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
    simp
    rfl

def arguments {a : Scheme H Constructor} {b : Scheme K Constructor}
    (eq : b = a.weaken h Constructor.map) (σ : Parameter a.names → Ty H V) :
    Parameter b.names → Ty K V := by
  subst b
  exact Ty.weaken h ∘ σ

def occurrence (o : Occurrence cs V) : Occurrence ds V :=
  ⟨f.site o.index, arguments (f.entry _) o.arguments⟩

private theorem moved {a : Scheme H Constructor} {b : Scheme K Constructor}
    (eq : b = a.weaken h Constructor.map) (σ : Parameter a.names → Ty H V) :
    b.body.fields.map (Field.map (Ty.subst (arguments eq σ))) =
      (a.body.fields.map (Field.map (Ty.subst σ))).map (Field.map (Ty.weaken h)) ∧
    b.body.result.subst (arguments eq σ) = (a.body.result.subst σ).weaken h := by
  subst b
  simp [arguments, Scheme.weaken, Constructor.map, List.map_map,
    Field.map_comp, Function.comp_def, Ty.weaken_subst]

theorem occurrence_fields (o : Occurrence cs V) :
    (f.occurrence o).fields Constructor.fields =
      (o.fields Constructor.fields).map (Field.map (Ty.weaken h)) :=
  (moved (f.entry _) o.arguments).1

theorem occurrence_result (o : Occurrence cs V) :
    Constructor.resultAt (f.occurrence o) = (Constructor.resultAt o).weaken h :=
  (moved (f.entry _) o.arguments).2

def operator : Constructor.Operator cs V → Constructor.Operator ds V
  | .declared o => .declared (f.occurrence o)
  | .lambda a b => .lambda (a.weaken h) (b.weaken h)
  | .multiLambda a b n => .multiLambda (a.weaken h) (b.weaken h) n
  | .substitute a b => .substitute (a.weaken h) (b.weaken h)
  | .collection k a n => .collection k (a.weaken h) n

theorem result_operator (o : Constructor.Operator cs V) :
    (f.operator o).result = o.result.weaken h := by
  cases o <;> simp [operator, Constructor.Operator.result, occurrence_result]

theorem arity_operator (o : Constructor.Operator cs V) :
    (f.operator o).arity = mapArities (Ty.weaken h) o.arity := by
  cases o with
  | declared o =>
    simp [operator, Constructor.Operator.arity, Occurrence.arity, occurrence_fields,
      Field.arity_map, mapArities, Function.comp_def]
  | _ => simp [operator, Constructor.Operator.arity, mapArities, mapArity]

/-- Import into a larger theory preserves terms and binding arities. -/
def morphism (V : Type) :
    SigMor (Constructor.signature cs V) (Constructor.signature ds V) where
  sortMap := Ty.weaken h
  opMap o := ⟨f.operator o.val, (f.result_operator o.val).trans (congrArg (Ty.weaken h) o.property)⟩
  carriesArity o := f.arity_operator o.val

private theorem arguments_subst {a : Scheme H Constructor} {b : Scheme K Constructor}
    (eq : b = a.weaken h Constructor.map) (σ : Parameter a.names → Ty H V)
    (τ : V → Ty H W) :
    arguments eq (Ty.subst τ ∘ σ) = Ty.subst (Ty.weaken h ∘ τ) ∘ arguments eq σ := by
  subst b
  exact funext fun _ => Ty.weaken_subst _ _ _

/-- Instantiating before or after an import preserves the exact
declaration site and the chosen arity-checked sort arguments. -/
theorem occurrence_subst (o : Occurrence cs V) (τ : V → Ty H W) :
    f.occurrence (o.subst τ) = (f.occurrence o).subst (Ty.weaken h ∘ τ) := by
  exact congrArg (Occurrence.mk (f.site o.index)) (arguments_subst (f.entry _) o.arguments τ)

end Inclusion

end Mettapedia.GSLT.LanguageDef.Parametric
