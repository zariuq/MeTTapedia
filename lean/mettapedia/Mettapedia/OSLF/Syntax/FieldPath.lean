module

public import Mettapedia.OSLF.Syntax.FieldFootprint
public import Mettapedia.OSLF.Syntax.BindingCompatiblePaths

/-!
# When the scopes of the endpoints suffice

A guest step is not presumed to respect a receiver's reset policy.
The footprint of a finite path includes all intermediate terms.
The root criterion below concerns all policies and ambient permissions,
not all scopes reachable in any particular surrounding language.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes.Footprint

open CompatibleDerivations

universe u

variable {S : Signature} {Γ : Ctx S} {s : S.Srt} {R : RootFamily.{u} S}
  {t w v : Term S Γ s}

/-- A use is observable if the receiver may refuse that variable or
reset that field. Multiplicity is not observable in this judgment. -/
def Within (x y : Needs S Γ) := x.reads ⊆ y.reads ∧ x.ports ⊆ y.ports

theorem accepts (x : Needs S Γ) (P : Policy S) (p : Access Γ) :
    allows P p x = true ↔
      (∀ r ∈ x.reads, readAt p r = true) ∧ (∀ k ∈ x.ports, cut P k = false) := by
  simp [allows, List.all_eq_true]

theorem smaller_iff (x y : Needs S Γ) :
    Within x y ↔ ∀ (P : Policy S) (p : Access Γ), allows P p y = true → allows P p x = true := by
  classical
  constructor
  · intro sub P p good
    have h := (accepts y P p).mp good
    exact (accepts x P p).mpr ⟨fun r mem => h.1 r (sub.1 mem), fun k mem => h.2 k (sub.2 mem)⟩
  · intro h
    let P : Policy S := fun {a} o i => decide ((⟨a, o, i⟩ : Port S) ∉ y.ports)
    let p : Access Γ := fun a v => decide ((⟨a, v⟩ : Read Γ) ∈ y.reads)
    have good : allows P p y = true := by simp [accepts, readAt, cut, P, p]
    obtain ⟨inputs, keys⟩ := (accepts x P p).mp (h P p good)
    exact ⟨fun r hr => by simpa [readAt, p] using inputs r hr,
           fun k hk => by simpa [cut, P] using keys k hk⟩

def along : {t v : Term S Γ s} → Path R t v → Needs S Γ
  | t, _, .refl _ => collect t
  | t, _, .cons _ rest => combine (collect t) (along rest)

def admitted (P : Policy S) (p : Access Γ) : {t v : Term S Γ s} → Path R t v → Prop
  | t, _, .refl _ => check P p t = true
  | t, _, .cons _ rest => check P p t = true ∧ admitted P p rest

theorem along_iff (P : Policy S) (p : Access Γ) (d : Path R t v) :
    allows P p (along d) = true ↔ admitted P p d := by
  induction d with
  | refl => simp [along, admitted, correct]
  | cons _ _ ih => rw [along, allows_combine, Bool.and_eq_true, correct, ih, admitted]

theorem endpoints_iff (d : Path R t v) :
    (∀ (P : Policy S) (p : Access Γ), check P p t = true → check P p v = true →
      admitted P p d) ↔ Within (along d) (combine (collect t) (collect v)) := by
  simp only [smaller_iff, allows_combine, Bool.and_eq_true, correct, along_iff, and_imp]

/-- A contract on instances of the guest's root rules, before any
closure under contexts. -/
def Nonexpanding (R : RootFamily.{u} S) :=
  ∀ {Γ : Ctx S} {s : S.Srt} {a b : Term S Γ s},
    R a b → Within (collect b) (collect a)

variable (h : Nonexpanding R) (P : Policy S)

mutual
theorem compatible (h : Nonexpanding R) : ∀ {Γ s} {a b : Term S Γ s}, CompatibleDerivations.Step R a b →
    ∀ p : Access Γ, check P p a = true → check P p b = true
  | _, _, a, b, .root e, p, ht => by
    have keep := (smaller_iff _ _).mp (h e) P p
    rw [correct, correct] at keep
    exact keep ht
  | _, _, _, _, .congr op args, p, ht =>
    compatibleArgs h args p (P op) ht

theorem compatibleArgs (h : Nonexpanding R) : ∀ {Γ as} {xs ys : Args S as Γ}, ArgsStep R xs ys →
    ∀ (p : Access Γ) (c : Fin as.length → Bool),
      checkArgs P p c xs = true → checkArgs P p c ys = true
  | _, _, _, _, .head _ d, p, c, ok => by
    rw [checkArgs, Bool.and_eq_true] at ok ⊢
    exact ⟨compatible h d _ ok.1, ok.2⟩
  | _, _, _, _, .tail _ d, p, c, ok => by
    rw [checkArgs, Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1, compatibleArgs h d p _ ok.2⟩
end

include h in
theorem from_start (p : Access Γ) (d : Path R t v) :
    check P p t = true → admitted P p d := by
  induction d with
  | refl => exact fun ht => ht
  | cons step _ ih => exact fun ht => ⟨ht, ih (compatible P h step p ht)⟩

theorem roots_iff (R : RootFamily.{u} S) :
    Nonexpanding R ↔
      ∀ {Γ s} {a b : Term S Γ s} (d : Path R a b) (Q : Policy S) (p : Access Γ),
        check Q p a = true → admitted Q p d := by
  constructor
  · intro h Γ s a b d Q p
    exact from_start h Q p d
  · intro works Γ s a b e
    apply (smaller_iff _ _).mpr
    intro Q p
    rw [correct, correct]
    exact fun ht => (works (Path.single (.root e)) Q p ht).2

end Mettapedia.OSLF.Binding.FieldScopes.Footprint
