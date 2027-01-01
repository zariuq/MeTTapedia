module

public import Mettapedia.GSLT.LanguageDef.ExtensionComposition

/-!
# Authoring a language with any finite collection of layers

`LanguageDef layer` pairs a base with a document over that base.
While parsing, the five unissued fields are `LanguageDef.Source`.
Execution can instead use a layer indexed by a checked `CoreLanguageDef`.

```
let base := LanguageDef.Source.empty "Example"
languageDef! (base)
  with layer (logic) { rules }
  and layer (observer) { queries }
```

Without a block, `languageDef! (base)` gives a language with no layers.
The product is formed over one base. A second payload indexed by another
presentation cannot enter the product. Concatenation is the one given by
the compositional elaboration of each layer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.Syntax

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ExtensionComposition

universe b u v

/-- A language definition carries the declarations of an authored
layer at the base for which they were elaborated. -/
structure LanguageDef {B : Type b} (layer : CompositionalLayer.{b,u} B) where
  base : B
  extension : layer.Fiber base

namespace LanguageDef

section Payload

variable {B : Type b} {layer : CompositionalLayer.{b,u} B}

/-- The two projections are exactly those of the layer's total space. -/
def total (L : CompositionalLayer.{b,u} B) :
    LanguageDef L ≃ L.toCoGSLTLayer.toExtensionLayer.Total where
  toFun d := ⟨d.base,d.extension⟩
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def authoredGSLT (d : LanguageDef layer) : GSLT :=
  (layer.system d.base).authoring.theory

def authoredSource (d : LanguageDef layer) : d.authoredGSLT.Term :=
  layer.quote d.base d.extension

@[simp] theorem elaborate_authoredSource (d : LanguageDef layer) :
    layer.elaborate d.base d.authoredSource = some d.extension :=
  layer.elaborate_quote d.base d.extension

/-- Add one independently authored payload at this same base. -/
def addLayer (d : LanguageDef layer) (right : CompositionalLayer.{b,v} B)
    (payload : right.Fiber d.base) : LanguageDef (layer.product right) :=
  ⟨d.base,d.extension,payload⟩

@[simp] theorem addLayer_base (d : LanguageDef layer) (right : CompositionalLayer.{b,v} B)
    (payload : right.Fiber d.base) : (d.addLayer right payload).base = d.base := rfl

@[simp] theorem addLayer_left (d : LanguageDef layer) (right : CompositionalLayer.{b,v} B)
    (payload : right.Fiber d.base) : (d.addLayer right payload).extension.1 = d.extension := rfl

@[simp] theorem addLayer_right (d : LanguageDef layer) (right : CompositionalLayer.{b,v} B)
    (payload : right.Fiber d.base) : (d.addLayer right payload).extension.2 = payload := rfl

end Payload

variable {B : Type b}

abbrev attach (base : B) (layer : CompositionalLayer.{b,u} B) (payload : layer.Fiber base) :
    LanguageDef layer :=
  ⟨base, payload⟩

@[simp] theorem erase_attach (base : B) (layer : CompositionalLayer.{b,u} B)
    (payload : layer.Fiber base) : (attach base layer payload).base = base :=
  rfl

/-- Build a definition with two independent layers in one step. -/
def ofProduct (base : B)
    (left : CompositionalLayer.{b,u} B) (right : CompositionalLayer.{b,v} B)
    (a : left.Fiber base) (c : right.Fiber base) : LanguageDef (left.product right) :=
  (attach base left a).addLayer right c

@[simp] theorem ofProduct_base (base : B)
    (left : CompositionalLayer.{b,u} B) (right : CompositionalLayer.{b,v} B)
    (a : left.Fiber base) (c : right.Fiber base) :
    (ofProduct base left right a c).base = base := rfl

@[simp] theorem ofProduct_extension (base : B)
    (left : CompositionalLayer.{b,u} B) (right : CompositionalLayer.{b,v} B)
    (a : left.Fiber base) (c : right.Fiber base) :
    (ofProduct base left right a c).extension = (a,c) := rfl

/-- With no layers there are no declaration letters. The free document
algebra therefore contains exactly the empty document. -/
def noLayers (B : Type b) : CompositionalLayer B :=
  (FreeDocumentLayer.constant B (GSLT.FreeDocumentElaboration.orderedList Empty)).toCompositionalLayer

private theorem empty_document (xs : List Empty) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x _ => exact x.elim

/-- The zero-layer case stores only its base. This works for the bare
source syntax and for a checked core. -/
def bare (B : Type b) : B ≃ LanguageDef (noLayers B) where
  toFun x := ⟨x,[]⟩
  invFun d := d.base
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x,p⟩
    change (⟨x,[]⟩ : LanguageDef (noLayers B)) = ⟨x,p⟩
    rw [empty_document p]

/-- Adding the first layer to a bare language introduces only the
chosen declarations. -/
def leftUnit (L : CompositionalLayer.{b,u} B) :
    LanguageDef ((noLayers B).product L) ≃ LanguageDef L where
  toFun d := ⟨d.base,d.extension.2⟩
  invFun d := (bare B d.base).addLayer L d.extension
  left_inv := by
    rintro ⟨x,p,y⟩
    change (⟨x,[],y⟩ : LanguageDef ((noLayers B).product L)) = ⟨x,p,y⟩
    rw [empty_document p]
  right_inv _ := rfl

def rightUnit (L : CompositionalLayer.{b,u} B) :
    LanguageDef (L.product (noLayers B)) ≃ LanguageDef L where
  toFun d := ⟨d.base,d.extension.1⟩
  invFun d := d.addLayer (noLayers B) []
  left_inv := by
    rintro ⟨x,y,p⟩
    change (⟨x,y,[]⟩ : LanguageDef (L.product (noLayers B))) = ⟨x,y,p⟩
    rw [empty_document p]
  right_inv _ := rfl

@[simp] theorem leftUnit_add (L : CompositionalLayer.{b,u} B) (x : B) (p : L.Fiber x) :
    leftUnit L ((bare B x).addLayer L p) = attach x L p := rfl

syntax (name := layeredLanguageDefTerm)
  "languageDef!" "(" term ")"
    (atomic("with" &"layer") "(" term ")" "{" term "}"
      (&"and" &"layer" "(" term ")" "{" term "}")*)? : term

macro_rules
  | `(languageDef! ($base)
        with layer ($firstLayer) { $firstExtension }
        $[and layer ($layers) { $extensions }]*) => do
      let mut result ← `(Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.attach
        $base $firstLayer $firstExtension)
      for nextLayer in layers, extension in extensions do
        result ← `($result |>.addLayer $nextLayer $extension)
      pure result
  | `(languageDef! ($base)) => `(Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.bare _ $base)

end LanguageDef
end Mettapedia.OSLF.MeTTaIL.Syntax
