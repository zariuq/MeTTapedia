/-! The seven binder proofs as Lean checks them. Conversions the checker computes are marked. -/
namespace BinderProofs
variable {D : Type}

-- 1. beta at a compound argument (computed by the checker)
theorem p1 (f : D → D → D) (g : D → D) (a : D) : (fun x => f x x) (g a) = f (g a) (g a) := rfl
-- 2. a substitution that would capture (computed, under the binder)
theorem p2 (f : D → D → D) : (fun y => (fun x => fun y' => f x y') y) = (fun y => fun y' => f y y') := rfl
-- 2, the inner binder named as the argument: the same term
theorem p2r (f : D → D → D) : (fun z => (fun x => fun z => f x z) z) = (fun z => fun y => f z y) := rfl
-- 3. generalization and instantiation
theorem p3g (inv : D → D) (ax : ∀ x, inv (inv x) = x) : ∀ y, inv (inv (inv y)) = inv y := fun y => ax (inv y)
theorem p3 (inv : D → D) (ax : ∀ x, inv (inv x) = x) (a : D) : inv (inv (inv a)) = inv a := p3g inv ax a
-- 4. congruence under a binder (computed)
theorem p4 (f g : D → D) : (fun x => (fun y => g y) (f x)) = (fun x => g (f x)) := rfl
-- 5. eta (a conversion of this theory)
theorem p5 (h : D → D → D) (a : D) : (fun x => h a x) = h a := rfl
-- 6. rewriting under a binder; the motive mentions the bound variable
theorem p6 (f g : D → D → D) (a b : D) (hyp : a = b) : (fun x => f a (g x a)) = (fun x => f a (g x b)) :=
  Eq.rec (motive := fun z _ => (fun x => f a (g x a)) = (fun x => f a (g x z))) rfl hyp
-- 7. one lemma cited twice
theorem lemK (t c : D) : (fun _ : D => t) c = t := rfl
theorem p7a (a b : D) : (fun _ : D => a) b = a := lemK a b
theorem p7b (g k : D → D) : ∀ y, (fun _ : D => g y) (k y) = g y := fun y => lemK (g y) (k y)
-- congruence under a binder from a pointwise equation: a theorem here, by quotients
theorem p4b (f g : D → D) (hp : ∀ x, f x = g x) : (fun x => f x) = (fun x => g x) := funext hp
-- 10. transport along a family with a binder inside it; the second states the result with the binder renamed
def p10 (A : Type) (B : A → Type) (C : (w : A) → B w → Type) (x y : A) (hh : x = y)
    (u : (v : B x) → C x v) : (v : B y) → C y v :=
  Eq.rec (motive := fun w _ => (v : B w) → C w v) u hh
def p10r (A : Type) (B : A → Type) (C : (w : A) → B w → Type) (x y : A) (hh : x = y)
    (u : (v : B x) → C x v) : (z : B y) → C y z :=
  Eq.rec (motive := fun w _ => (v : B w) → C w v) u hh
end BinderProofs
#print axioms BinderProofs.p4b
