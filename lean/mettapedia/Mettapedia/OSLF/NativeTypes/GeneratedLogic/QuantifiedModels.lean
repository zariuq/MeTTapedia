module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedSelectors

/-!
# Complete finite models and extra representations

Pull a finite model back to an arbitrary representation type. A finite
list of representatives decides every law if it covers the model,
even if there are infinitely many representations. With an open list
the same construction gives only sound evidence.

A contrasting construction remembers a hidden coordinate across every
step. Its projection is an exact modal morphism. A quantified edge can
still distinguish the two readings by naming incompatible coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v w

variable {X : Type u} {K : Type v} {S : Reading K} {n : ℕ}

theorem restrict_compatible (S : Reading K) (f : X → K) :
    Compatible (S.restrict f) (Setoid.ker f) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h t
    change f x = f y at h
    simp only [Reading.restrict,h]
  · intro x y h p
    change f x = f y at h
    simp only [Reading.restrict,h]
  · intro x y a b h k l
    change f x = f y at h
    change f a = f b at k
    simp only [Reading.restrict,h,k]
  · intro x y a b h k
    change f x = f y at h
    change f a = f b at k
    simp only [Reading.restrict,h,k]

theorem restrict_interpretation (S : Reading K) {f : X → K}
    (onto : ∀ t y, S.eligible t y → ∃ x, f x = y) :
    Interpretation (S.restrict f) S unrestricted (fun x y => f x = y) where
  test := by rintro x _ rfl _ _; rfl
  edge := by rintro x _ y _ rfl rfl _ _; rfl
  same := by rintro x _ y _ rfl rfl; rfl
  forward := fun _ x yes => ⟨_,rfl,yes⟩
  backward := by
    intro t y yes
    obtain ⟨x,rfl⟩ := onto t y yes
    exact ⟨x,rfl,yes⟩

namespace Survey

variable (F : FiniteStructure K) (key : X → K) (rows : List X) (sealed : Bool)

def fromModel : Survey X K where
  key := key
  members t := rows.filter fun x => F.typed (key x) t
  sealed _ := sealed
  test p x := some (F.check p (key x))
  step x l y := some (F.step (key x) l (key y))

theorem fromModel_completion
    (separates : ∀ x y, F.same x y = true ↔ x = y)
    (covers : sealed = true → ∀ t y, F.typed y t = true → ∃ x ∈ rows, key x = y) :
    (fromModel F key rows sealed).Completion ((native F.native).restrict key) where
  exactKey := fun _ _ => separates _ _
  compatible := restrict_compatible _ _
  present := fun _ _ m => (List.mem_filter.mp m).2
  cover := by
    intro t closed x yes
    obtain ⟨y,mem,eq⟩ := covers closed t (key x) yes
    exact ⟨y,List.mem_filter.mpr ⟨mem,by rw [eq]; exact yes⟩,eq.symm⟩
  tests := fun p _ => Sound.decide (F.check_iff p _)
  edges := fun _ _ _ => Sound.decide Iff.rfl

theorem fromModel_sealed : (fromModel F key rows true).Sealed :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem fromModel_correct [DecidableEq K]
    (separates : ∀ x y, F.same x y = true ↔ x = y)
    (covers : ∀ t y, F.typed y t = true → ∃ x ∈ rows, key x = y)
    (q : Law n) (a : Tuple X n) :
    (fromModel F key rows true).evaluate q a = some (check F q (key ∘ a)) := by
  have complete := fromModel_sealed F key rows
  have model := fromModel_completion F key rows true separates (fun _ => covers)
  have link := restrict_interpretation (native F.native) (f := key)
    (fun t y h => (covers t y h).imp (fun _ p => p.2))
  obtain ⟨v,result⟩ := Option.isSome_iff_exists.mp (complete.decided q a)
  have eq := ((model.sound q a).settled result).symm.trans
    ((link.holds (uses_all q) (a := a) (b := key ∘ a) (fun _ => rfl)).trans (check_iff F q _).symm)
  exact result.trans (congrArg some (Bool.eq_iff_iff.mpr eq))

end Survey

/-- Two copies indexed by an arbitrary inhabited type. A transition
stays in its own copy. All structural operations read the base object. -/
def copies (S : NativeStructure X) (K : Type v) : NativeStructure (X × K) where
  step a l b := S.step a.1 l b.1 ∧ a.2 = b.2
  built a c ps := S.built a.1 c (ps.map Prod.fst)
  split a k p q := S.split a.1 k p.1 q.1
  empty a k := S.empty a.1 k
  single a k p := S.single a.1 k p.1
  body a p := S.body a.1 p.1
  multiBody a n p := S.multiBody a.1 n p.1
  bound a j := S.bound a.1 j
  typed a t := S.typed a.1 t
  named a x := S.named a.1 x
  same a b := S.same a.1 b.1
  apply a p := (S.apply a.1 p.1,a.2)
  inRelation a r := S.inRelation a.1 r

def projection (S : NativeStructure X) (initial : K) : ExactMorphism (copies S K) S where
  map := Prod.fst
  step := fun _ h => h.1
  built := fun h => h
  split := fun h => h
  empty := fun h => h
  single := fun h => h
  body := fun h => h
  multiBody := fun h => h
  bound := fun h => h
  typed := fun h => h
  named := fun h => h
  inRelation := fun h => h
  stepBack := fun {a _ b} _ h => ⟨(b,a.2),⟨h,rfl⟩,rfl⟩
  builtBack := fun {a _ ps} h =>
    ⟨ps.map (fun x => (x,a.2)),by simpa [copies,Function.comp_def],by simp [Function.comp_def]⟩
  splitBack := fun {a _ p q} h => ⟨(p,a.2),(q,a.2),h,rfl,rfl⟩
  emptyBack := fun h => h
  singleBack := fun {a _ p} h => ⟨(p,a.2),h,rfl⟩
  bodyBack := fun {a p} h => ⟨(p,a.2),h,rfl⟩
  multiBodyBack := fun {a _ p} h => ⟨(p,a.2),h,rfl⟩
  boundBack := fun h => h
  typedBack := fun h => h
  namedBack := fun h => h
  inRelationBack := fun h => h
  sameIff := fun _ _ => Iff.rfl
  surjective := fun x => ⟨(x,initial),rfl⟩
  previousBack := fun {x _ b} _ h => ⟨(x,b.2),⟨h,rfl⟩,rfl⟩
  applyMap := fun _ _ => rfl

theorem modal_agreement (S : NativeStructure X) (f : Formula 0) (own : f.contextFree)
    (x : X) (k : K) :
    (copies S K).sat Env.closed f (x,k) ↔ S.sat Env.closed f x :=
  (projection S k).sat_iff f own (projection S k).toBoundedMorphism.envPreimage_closed _

/-- Every context-free native modality agrees along the projection,
but a law requesting a transition between fixed arguments can fail. -/
theorem incompatible_copies {T : NativeStructure X} {A B : TypeExpr} {x y : X}
    (source : T.typed x A) (target : T.typed y B) (l : StepLabel) :
    ¬ (native (copies T Bool)).valid (Law.allOf A (Law.allOf B (.edge 1 l 0))) := by
  intro valid
  have step := Reading.holds_all.mp (Reading.holds_all.mp valid (x,false) source) (y,true) target
  exact Bool.false_ne_true step.2

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified
