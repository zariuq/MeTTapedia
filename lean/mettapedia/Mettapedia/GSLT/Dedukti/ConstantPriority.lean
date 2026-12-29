module

public import Mettapedia.GSLT.Dedukti.Confluence
public import Mettapedia.GSLT.Dedukti.Typing

/-!
# Ordered computation at a bare constant

A definition takes priority. Otherwise the first unconditional equation
at a constant without arguments wins. The input sequence contains
checked equations only. Selection happens after admission. Neither
priority nor shadowing makes a later body well typed.

This is a restriction on the equations available for computation.
The ambient theory can contain arbitrary other rules. Selection
preserves positive typing. It reflects conversion exactly when the
discarded equations can already be justified in the selected theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.ConstantPriority

open Mettapedia.GSLT.LanguageDef LF
open Mettapedia.Logic.Relation (IsNormal Confluent)

abbrev Entries := List (String × Term)

def first (c : String) : Entries → Option Term
  | [] => none
  | (a,v) :: xs => if c = a then some v else first c xs

/-- Only the names already published have to be remembered. -/
def publish (used : String → Bool) : Entries → Entries
  | [] => []
  | (a,v) :: xs =>
    if used a then publish used xs
    else (a,v) :: publish (fun c => c == a || used c) xs

variable {xs ys : Entries} {c : String} {u v s t : Term} {θ : Theory}

theorem published (used : String → Bool) :
    (c,v) ∈ publish used xs ↔ used c = false ∧ first c xs = some v := by
  induction xs generalizing used with
  | nil => simp [publish,first]
  | cons pair xs ih =>
    obtain ⟨a,w⟩ := pair
    by_cases same : c = a
    · subst a
      cases occupied : used c <;> simp [publish,first,occupied,ih,eq_comm]
    · cases occupied : used a <;> simp [publish,first,same,occupied,ih]

theorem present (hit : first c xs = some v) : (c,v) ∈ xs := by
  induction xs with
  | nil => cases hit
  | cons pair xs ih =>
    obtain ⟨a,w⟩ := pair
    rw [first] at hit
    split at hit
    · next eq => cases hit; exact List.mem_cons.mpr (.inl (by rw [eq]))
    · exact List.mem_cons_of_mem _ (ih hit)

theorem unique {used : String → Bool} (one : (c,u) ∈ publish used xs)
    (two : (c,v) ∈ publish used xs) : u = v :=
  Option.some.inj (((published _).mp one).2.symm.trans ((published _).mp two).2)

theorem append (xs ys : Entries) :
    first c (xs ++ ys) = (first c xs).or (first c ys) := by
  induction xs with
  | nil => simp [first]
  | cons pair xs ih =>
    obtain ⟨a,w⟩ := pair
    by_cases h : c = a <;> simp [first,h,ih]

/-- Add just these equations to the ambient theory. -/
def add (θ : Theory) (xs : Entries) : Theory :=
  { θ with rule := fun r => θ.rule r ∨ ∃ a w, (a,w) ∈ xs ∧ r = ⟨.con a,w⟩ }

def ordered (θ : Theory) (xs : Entries) :=
  add θ (publish (fun name => (θ.body name).isSome) xs)

theorem choice :
    (c,v) ∈ publish (fun name => (θ.body name).isSome) xs ↔
      θ.body c = none ∧ first c xs = some v := by
  rw [published]
  simp

theorem included : (ordered θ xs).Extends (add θ xs) := by
  refine ⟨fun _ _ h => h,fun _ _ h => h,?_⟩
  rintro r (old | ⟨a,w,mem,rfl⟩)
  · exact .inl old
  · exact .inr ⟨a,w,present (choice.mp mem).2,rfl⟩

theorem after_append (ys : Entries) : (ordered θ xs).Extends (ordered θ (xs ++ ys)) := by
  refine ⟨fun _ _ h => h,fun _ _ h => h,?_⟩
  rintro r (old | ⟨a,w,mem,rfl⟩)
  · exact .inl old
  · obtain ⟨free,hit⟩ := choice.mp mem
    exact .inr ⟨a,w,choice.mpr ⟨free, by rw [append,hit]; rfl⟩,rfl⟩

theorem typing {p : LFProfile.Profile} {Γ : LFTyping.Ctx}
    (typed : HasType p (ordered θ xs) Γ s t) : HasType p (add θ xs) Γ s t :=
  typed.mono (LFProfile.Subsumed.refl _) included


/-- Every equation given by the user, including shadowed ones,
is recognized at all its instances. This is precisely the converse
to soundness for conversion. -/
theorem conversion_iff :
    (∀ a b, Conv (add θ xs) a b ↔ Conv (ordered θ xs) a b) ↔
      ∀ a w, (a,w) ∈ xs → ∀ σ, Conv (ordered θ xs) (.con a) (inst σ w) := by
  constructor
  · intro equiv a w mem σ
    exact (equiv _ _).mp (.rel _ _ (.root
      (.rule (rule := ⟨.con a,w⟩) σ (Or.inr ⟨a,w,mem,rfl⟩))))
  · intro closed a b
    refine ⟨?_,fun h => h.mono included⟩
    intro h
    induction h with
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
    | rel _ _ step =>
      cases step with
      | inContext ctx root =>
        apply Conv.plug ctx
        cases root with
        | beta _ _ _ => exact .beta _ _ _
        | delta defn => exact .rel _ _ (.root (.delta defn))
        | rule σ member =>
          rcases member with old | ⟨d,w,mem,rfl⟩
          · exact .rel _ _ (.root (.rule σ (Or.inl old)))
          · exact closed d w mem σ

theorem sufficient (closed : ∀ a w, (a,w) ∈ xs → Closed w)
    (compatible : ∀ a w, (a,w) ∈ xs → ∀ b,
      (θ.body a).or (first a xs) = some b → Conv (ordered θ xs) w b) :
    ∀ a b, Conv (add θ xs) a b ↔ Conv (ordered θ xs) a b := by
  apply conversion_iff.mpr
  intro a w mem σ
  have found : ∃ b, first a xs = some b := by
    clear compatible closed
    induction xs with
    | nil => cases mem
    | cons hd tl ih =>
      obtain ⟨d,v⟩ := hd
      by_cases eq : a = d
      · exact ⟨v, by simp [first,eq]⟩
      · have rest := ih (by simpa [eq] using mem)
        simpa [first,eq] using rest
  rw [(closed a w mem).inst σ]
  cases defn : θ.body a with
  | some t =>
    exact .trans _ _ _ (.rel _ _ (.root (.delta defn)))
      (.symm _ _ (compatible a w mem t (by rw [defn]; rfl)))
  | none =>
    obtain ⟨b,hit⟩ := found
    have pub := choice.mpr ⟨defn,hit⟩
    have memb : (ordered θ xs).rule ⟨.con a,b⟩ := Or.inr ⟨a,b,pub,rfl⟩
    have step := Step.root (RootStep.rule σ memb)
    change Step _ (.con a) (inst σ b) at step
    rw [(closed a b (present hit)).inst σ] at step
    exact .trans _ _ _ (.rel _ _ step)
      (.symm _ _ (compatible a w mem b (by rw [defn,hit]; rfl)))

theorem typing_iff {p : LFProfile.Profile} {Γ : LFTyping.Ctx}
    (conv : ∀ a b, Conv (add θ xs) a b ↔ Conv (ordered θ xs) a b) :
    HasType p (add θ xs) Γ s t ↔ HasType p (ordered θ xs) Γ s t := by
  refine ⟨?_,typing⟩
  intro h
  induction h with
  | sort ok => exact .sort ok
  | var ok => exact .var ok
  | con ok => exact .con ok
  | pi _ _ ok d b => exact .pi d b ok
  | lam _ _ ok _ d b u => exact .lam d b ok u
  | app _ _ f x => exact .app f x
  | conv _ eq _ x T => exact .conv x ((conv _ _).mp eq) T


/-- With just definitions and bare constants, selection ensures
orthogonality. This says nothing about overlap with more general
patterns. Termination is not required. -/
theorem orthogonal (definitions : θ.ClosedBodies) (bare : ∀ r, ¬ θ.rule r)
    (closed : ∀ a w, (a,w) ∈ xs → Closed w) : (ordered θ xs).Orthogonal := by
  have shape : ∀ r, (ordered θ xs).rule r →
      ∃ a w, (a,w) ∈ publish (fun n => (θ.body n).isSome) xs ∧
        r = ⟨.con a,w⟩ := fun r h => Or.resolve_left h (bare r)
  constructor
  · exact definitions
  · intro r hr
    obtain ⟨a,w,_,rfl⟩ := shape r hr
    rfl
  · intro r hr
    obtain ⟨a,w,_,rfl⟩ := shape r hr
    exact List.nodup_nil
  · intro r hr σ τ _
    obtain ⟨a,w,mem,rfl⟩ := shape r hr
    have canonical := (closed a w (present (choice.mp mem).2)).inst
    exact (canonical σ).trans (canonical τ).symm
  · intro r hr b eq
    obtain ⟨a,w,mem,rfl⟩ := shape r hr
    cases eq
    exact (choice.mp mem).1
  · intro r s hr hs σ τ eq
    obtain ⟨a,u,ha,rfl⟩ := shape r hr
    obtain ⟨b,v,hb,rfl⟩ := shape s hs
    change Term.con a = .con b at eq
    cases eq
    rw [unique ha hb]
  · intro r hr part inside
    obtain ⟨a,w,_,rfl⟩ := shape r hr
    cases inside

theorem irreducible (bare : ∀ r, ¬ θ.rule r) (undefined : θ.body c = none)
    (absent : first c xs = none) : IsNormal (Step (ordered θ xs)) (.con c) := by
  intro u step
  rcases step.con_inv.con_inv with defn | ⟨r,σ,member,head,_⟩
  · cases undefined.symm.trans defn
  · obtain ⟨a,w,mem,rfl⟩ := Or.resolve_left member (bare r)
    change Term.con a = .con c at head
    cases head
    cases absent.symm.trans (choice.mp mem).2

namespace Example

def signature : Theory where
  constType
    | "A" | "Bool" | "Nat" => some (.srt .type)
    | "false" => some (.con "Bool")
    | _ => none
  body _ := none
  rule _ := False

def alternatives : Entries := [("A",.con "Bool"), ("A",.con "Nat")]

theorem both : LambdaPiModulo (add signature alternatives) [] (.con "false") (.con "Nat") := by
  have bool : RootStep (add signature alternatives) (.con "A") (.con "Bool") :=
    .rule (rule := ⟨.con "A",.con "Bool"⟩) Term.var
      (Or.inr ⟨_,_,List.mem_cons_self,rfl⟩)
  have nat : RootStep (add signature alternatives) (.con "A") (.con "Nat") :=
    .rule (rule := ⟨.con "A",.con "Nat"⟩) Term.var
      (Or.inr ⟨_,_,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩)
  have eq : Conv (add signature alternatives) (.con "Bool") (.con "Nat") :=
    .trans _ _ _ (.symm _ _ (.rel _ _ (.root bool))) (.rel _ _ (.root nat))
  exact .conv (sort := .type) (.con rfl) eq (.con rfl)

theorem selected : LambdaPiModulo (ordered signature alternatives) [] (.con "false") (.con "A") := by
  have bool : RootStep (ordered signature alternatives) (.con "A") (.con "Bool") :=
    .rule (rule := ⟨.con "A",.con "Bool"⟩) Term.var
      (Or.inr ⟨"A",.con "Bool",choice.mpr ⟨rfl,rfl⟩,rfl⟩)
  exact .conv (sort := .type) (.con rfl) (.symm _ _ (.rel _ _ (.root bool))) (.con rfl)

theorem distinct : ¬ LambdaPiModulo (ordered signature alternatives) [] (.con "false") (.con "Nat") := by
  intro bad
  obtain ⟨ty,dec,eq⟩ := bad.con_inv
  change some (Term.con "Bool") = some ty at dec
  cases dec
  have ortho : (ordered signature alternatives).Orthogonal := by
    refine orthogonal (fun n t h => ?_) (fun _ h => h) ?_
    · cases h
    · intro a w mem
      simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact WellScoped.con
  exact not_conv_of_normal (confluent_of_orthogonal ortho)
    (irreducible (c := "Bool") (fun _ h => h) rfl rfl)
    (irreducible (c := "Nat") (fun _ h => h) rfl rfl) (by decide) eq

end Example

end Mettapedia.GSLT.Dedukti.ConstantPriority
