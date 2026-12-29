module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedFixpoint

/-!
# Translating a coupled system through a change of truth values

The square is checked for atoms, pointwise gates, modal operations
and register writes separately. Every output of a target write must
be representable, including outputs produced on incoherent raw data.
This ensures that simultaneous recursion on the target side has no
extraneous fixed points. The resulting equality applies inside an
arbitrary number of nested least and greatest blocks.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

universe c

variable {X : Type z} {V : Type a} {W : Type b}
    {Atom : Type u} {Label : Type v} {Gate : ℕ → Type w} {n k : ℕ}

variable {Other : ℕ → Type c}

def translate (convert : ∀ k, Gate k → Other k) :
    {n : ℕ} → Program Atom Label Gate n → Program Atom Label Other n
  | _,.atom a => .atom a
  | _,.var i => .var i
  | _,.gate g ps => .gate (convert _ g) (fun i => translate convert (ps i))
  | _,.modal m l p => .modal m l (translate convert p)
  | _,.block m j ps => .block m j (fun i => translate convert (ps i))

variable [CompleteLattice V] [CompleteLattice W]

structure Translation (M : Model Atom Label Gate X V) (N : Model Atom Label Other X W)
    (encode : V → W) (convert : ∀ k, Gate k → Other k) : Prop where
  order : ∀ x y, encode x ≤ encode y ↔ x ≤ y
  atom : ∀ name x, N.atom name x = encode (M.atom name x)
  gate : ∀ k (g : Gate k) (v : Fin k → V), N.gate (convert k g) (encode ∘ v) = encode (M.gate g v)
  modal : ∀ mode label (v : X → V),
    N.modal mode label (encode ∘ v) = encode ∘ M.modal mode label v
  store : ∀ v, N.store (encode v) = encode (M.store v)
  represented : ∀ w, ∃ v, encode v = N.store w

namespace Translation

variable {M : Model Atom Label Gate X V} {N : Model Atom Label Other X W}
    {encode : V → W} {convert : ∀ k, Gate k → Other k}
    (T : Translation M N encode convert)

include T

theorem reflects (x y : Env X V k) : change encode x ≤ change encode y ↔ x ≤ y :=
  ⟨fun h i s => (T.order _ _).mp (h i s),fun h i s => (T.order _ _).mpr (h i s)⟩

theorem block (mode : Fixpoint) (out : Fin k) (env : Env X V n)
    (F : Fin k → Env X V (n+k) →o (X → V))
    (G : Fin k → Env X W (n+k) →o (X → W))
    (agree : ∀ i e, G i (change encode e) = encode ∘ F i e) :
    Model.block mode out N.store G (change encode env) = encode ∘ Model.block mode out M.store F env := by
  let A := Model.equations M.store F env
  let B := Model.equations N.store G (change encode env)
  have commute (inside : Env X V k) : B (change encode inside) = change encode (A inside) := by
    funext i x
    change N.store (G i (join (change encode env) (change encode inside)) x) =
      encode (M.store (F i (join env inside) x))
    rw [← change_join,agree,Function.comp_apply,T.store]
  have range (z : Env X W k) (fixed : B z = z) : ∃ v, change encode v = z := by
    choose value encoded using T.represented
    refine ⟨fun i x => value (G i (join (change encode env) z) x),?_⟩
    exact Eq.trans (show change encode _ = B z from funext fun _ => funext fun _ => encoded _) fixed
  exact congrFun (mode.transfer T.reflects commute range) out

theorem eval (p : Program Atom Label Gate n) (env : Env X V n) :
    N.eval (translate convert p) (change encode env) = encode ∘ M.eval p env := by
  induction p with
  | atom a => exact funext (T.atom a)
  | var i => rfl
  | gate g ps ih =>
    rw [translate,Model.eval,Model.eval]
    funext x
    change N.gate (convert _ g)
      (fun i => N.eval (translate convert (ps i)) (change encode env) x) =
      encode (M.gate g (fun i => M.eval (ps i) env x))
    simp only [ih,Function.comp_apply]
    exact T.gate _ g _
  | modal m l p ih =>
    rw [translate,Model.eval,Model.eval]
    change N.modal m l (N.eval (translate convert p) (change encode env)) =
      encode ∘ M.modal m l (M.eval p env)
    rw [ih]
    exact T.modal _ _ _
  | block m j ps ih =>
    rw [translate,Model.eval,Model.eval]
    exact T.block m j env _ _ ih

end Translation
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
