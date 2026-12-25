module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ImageValues

/-!
# A finite test for interpretations that keep values apart

An interpretation carries the proof of an inequality only if the two values
have different images. The test asks for this constant by constant.

A constant can go to a constant. Then it keeps its place in a literal
collection and its law. An operator with another law at the receiver is
refused, since that law could make two values equal. A constant can also go
to a template. Then each of its fields stands at a place of the template
that is reached through constants without laws. A template that drops a field
is refused, since two values could differ only there. The images of two
constants have to differ at such a place too.

If two constants share an image, for example two sorts, then the values
without these constants are still told apart from all others.

Some inequalities ask nothing of the other constants: the images of the two
sides already differ, whatever is put in for the variables.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConversionCoherence (stepStar_implies_conv)
open ConstantExpansion (Bodies constantNames TypedInterpretation)
open ConstructorNames (collOf? collOf?_eq_some collNilName collConsName)
open FormationSensitive (Typing Judgment)
open TypedEquality.StrongNormalization (ReducesStar)
open TemplateInstances

local notation "expand" => ConstantExpansion.expand

variable {T U : Theory} {b : Bodies Tower.Head} {m n : Nat}

private theorem parts {x y : Bool} (h : x && y) : x ∧ y := Bool.and_eq_true_iff.mp h

/-! ### The constants of a language -/

theorem declared_constants {e : Entry} {Γ : Context n} {x t : Term n}
    (typed : Typing (rules e) Γ x t) : ∀ c ∈ constantNames x, c ∈ declaredNames e := by
  intro c inside
  have known := typed.constants_declared c inside
  change (DependentFormation.extend Tower.rules e.registration.profiles).constantType c ≠ none
    at known
  unfold DependentFormation.extend at known
  dsimp only at known
  cases found : e.registration.profiles.lookup c with
  | none => rw [found] at known; contradiction
  | some p =>
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp found
    refine List.mem_map.mpr ⟨(c,p),?_,rfl⟩
    change (c,p) ∈ e.registration.profiles
    rw [eq]
    simp

theorem typed_within {e : Entry} {Γ : Context n} {x t : Term n} (typed : Typing (rules e) Γ x t) :
    Within (· ∈ declaredNames e) x := within_iff.mpr (declared_constants typed)

/-- The declared constants and those with which literal collections are
built. -/
def knownNames (e : Entry) : List DeclName :=
  declaredNames e ++
    [CollType.hashBag,.hashSet,.vec].flatMap fun k => [collNilName k,collConsName k]

theorem known_iff {e : Entry} {c : DeclName} : Known e c ↔ c ∈ knownNames e := by
  have cells : isCell c ↔
      c ∈ [CollType.hashBag,.hashSet,.vec].flatMap fun k => [collNilName k,collConsName k] := by
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h | h <;>
        obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp h <;>
        obtain rfl := collOf?_eq_some found <;> cases k <;> simp
    · intro h
      obtain ⟨k,_,here⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp here with rfl | here
      · exact isCell_nil k
      · obtain rfl := List.mem_singleton.mp here
        exact isCell_cons k
  rw [Known,knownNames,List.mem_append,cells]

/-! ### The test -/

/-- The constant that this term is. -/
def constant? : Term n → Option DeclName
  | .const c => some c
  | _ => none

theorem constant?_some {t : Term n} {c : DeclName} : constant? t = some c ↔ t = .const c := by
  cases t <;> simp [constant?]

theorem constant?_none {t : Term n} (h : constant? t = none) (c : DeclName) : t ≠ .const c := by
  rintro rfl
  cases h

/-- No other constant has the image of this one. -/
def unshared (b : Bodies Tower.Head) (e : Entry) (c : DeclName) : Bool :=
  (knownNames e).all fun d => decide (b d = b c → d = c)

/-- The image of the constant has a constant of its kind or shows all fields.
In the second case the declared type ends in a constant, so that there are no
more arguments than fields. -/
def keepsFields (b : Bodies Tower.Head) (T U : Theory) (c : DeclName) : Bool :=
  match constant? (b c) with
  | some d =>
    decide (collOf? collNilName d = collOf? collNilName c) &&
    decide (collOf? collConsName d = collOf? collConsName c) &&
    decide (lawAt (laws U) d = (lawAt (laws T) c).map (.mapConst (sentTo b)))
  | none =>
    ((rules T.entry).constantType c).any (fun A =>
      match final A with | some (.constant _) => true | _ => false) &&
    (opened (needs T.entry c) (b c)).any fun p =>
      firm (laws U) p && (List.finRange (needs T.entry c)).all (visible (laws U) p)

/-- The template of the first constant differs from the image of the second,
at a place that no computation changes. -/
def distinctImages (b : Bodies Tower.Head) (T U : Theory) (c d : DeclName) : Bool :=
  (constant? (b c)).isSome || decide (c = d) || (opened (needs T.entry c) (b c)).all fun p =>
    match constant? (b d) with
    | some e => decide (headName? p ≠ some e)
    | none => (opened (needs T.entry d) (b d)).all (clash (laws U) p)

/-- What a constant asks for: its arguments, and a collection as the rest
behind a member. -/
def asked (need : DeclName → Nat) (c : DeclName) : List Bool :=
  (List.range (need c)).map fun i => i == 2 && (collOf? collConsName c).isSome

/-- A complete term goes to a complete term, and a term that can be written to
one that can be written. -/
def keepsArguments (b : Bodies Tower.Head) (T U : Theory) : Bool :=
  (declaredNames T.entry).all fun c =>
    filled (needs U.entry) (fun _ => false) (asked (needs T.entry) c) (b c)

/-- An inequality has a proof at the receiver as soon as the images do not
display each other. -/
def keepsProofs (b : Bodies Tower.Head) (T U : Theory) : Bool :=
  hasValues U && typedLaws U && lawsSent b T U && keepsArguments b T U

/-- A value is told apart by its image from all others, unless it contains a
constant that shares its image with another one. -/
def keepsMost (b : Bodies Tower.Head) (T U : Theory) : Bool :=
  let known := knownNames T.entry
  keepsProofs b T U && typedLaws T &&
    (laws T).all (fun o =>
      (o.carrier :: (constantNames o.element ++ o.unit.toList)).all (fun c =>
        decide (c ∈ known) && (constant? (b c)).isSome && unshared b T.entry c) &&
      (!(o.flatten && decide (o.kind = .hashSet)) || known.all (unshared b T.entry))) &&
    known.all fun c => keepsFields b T U c && known.all (distinctImages b T U c)

/-- Different values have different images. -/
def valuesSent (b : Bodies Tower.Head) (T U : Theory) : Bool :=
  keepsMost b T U && (knownNames T.entry).all (unshared b T.entry)

/-! ### What the test says -/

theorem keepsProofs.read (ok : keepsProofs b T U) :
    hasValues U ∧ typedLaws U ∧ lawsSent b T U ∧ keepsArguments b T U := by
  obtain ⟨ok,full⟩ := parts ok
  obtain ⟨ok,sent⟩ := parts ok
  exact ⟨(parts ok).1,(parts ok).2,sent,full⟩

theorem keepsMost.proofs (ok : keepsMost b T U) : keepsProofs b T U :=
  (parts (parts (parts ok).1).1).1

theorem unshared.own {c d : DeclName} (ok : unshared b T.entry d) (known : Known T.entry c)
    (same : b c = b d) : c = d :=
  of_decide_eq_true (List.all_eq_true.mp ok c (known_iff.mp known)) same

/-- The test decides the conditions under which images tell values apart. -/
theorem keepsMost.read (ok : keepsMost b T U) (values : hasValues T) (fixed : FixedHeads b) :
    KeepsValues (fun c => unshared b T.entry c) b T U := by
  obtain ⟨target,types,sent,_⟩ := keepsProofs.read (keepsMost.proofs ok)
  obtain ⟨front,each⟩ := parts ok
  obtain ⟨front,own⟩ := parts front
  have at_ {c : DeclName} (known : Known T.entry c) :=
    parts (List.all_eq_true.mp each c (known_iff.mp known))
  have law {o : CollectionLaw} (mem : o ∈ laws T) := parts (List.all_eq_true.mp own o mem)
  have image {c d : DeclName} (h : Renamed b T c d) : constant? (b c) = some d :=
    constant?_some.mpr h.2
  have template {c : DeclName} {p : Term (needs T.entry c)} (h : Templated b T c p) :
      constant? (b c) = none := by
    cases found : constant? (b c) with
    | none => rfl
    | some d => exact absurd (constant?_some.mp found) (h.2.1 d)
  have fields {c : DeclName} {p : Term (needs T.entry c)} (h : Templated b T c p) := by
    have here := (at_ h.1).1
    unfold keepsFields at here
    rw [template h] at here
    dsimp only at here
    rw [h.2.2,Option.any_some] at here
    exact parts here
  refine ⟨hasValues.parts values,hasValues.parts target,⟨(parts front).2,types⟩,sent,fixed,
    fun c known => ?_,fun o mem c inside => ?_,fun o mem flat set c known => ?_,
    fun c d h => ?_,fun c c' d own one two => ?_,fun c p h => ?_,fun c p h => ?_,
    fun c p c' d h other named => ?_,fun c p c' p' h h' other => ?_⟩
  · have here := (at_ known).1
    unfold keepsFields at here
    cases found : constant? (b c) with
    | some d => exact .inl ⟨d,constant?_some.mp found⟩
    | none =>
      rw [found] at here
      obtain ⟨p,form,_⟩ := (Option.any_eq_true _ _).mp (parts here).2
      exact .inr ⟨p,known,constant?_none found,form⟩
  · obtain ⟨front,single⟩ := parts (List.all_eq_true.mp (law mem).1 c inside)
    obtain ⟨known,some⟩ := parts front
    obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp some
    exact ⟨single,d,known_iff.mpr (of_decide_eq_true known),constant?_some.mp found⟩
  · rcases Bool.or_eq_true_iff.mp (law mem).2 with none | all
    · rw [flat,decide_eq_true set] at none
      cases none
    · exact List.all_eq_true.mp all c (known_iff.mp known)
  · have here := (at_ h.1).1
    unfold keepsFields at here
    rw [image h] at here
    obtain ⟨front,law⟩ := parts here
    exact ⟨of_decide_eq_true (parts front).1,of_decide_eq_true (parts front).2,
      of_decide_eq_true law⟩
  · exact unshared.own own one.1 (one.2.trans two.2.symm)
  · obtain ⟨A,declared,last⟩ := (Option.any_eq_true _ _).mp (fields h).1
    split at last
    · exact ⟨A,_,declared,‹_›⟩
    · cases last
  · obtain ⟨hard,all⟩ := parts (fields h).2
    exact ⟨hard,fun i => List.all_eq_true.mp all i (List.mem_finRange i)⟩
  · have here := List.all_eq_true.mp (at_ h.1).2 c' (known_iff.mp other.1)
    simp only [distinctImages,template h,Option.isSome_none,Bool.false_or,h.2.2,Option.all_some,
      image other,Bool.or_eq_true,decide_eq_true_eq] at here
    rcases here with rfl | here
    · exact h.2.1 d other.2
    · exact here named
  · have here := List.all_eq_true.mp (at_ h.1).2 c' (known_iff.mp h'.1)
    simp only [distinctImages,template h,template h',Option.isSome_none,Bool.false_or,h.2.2,h'.2.2,
      Option.all_some,Bool.or_eq_true,decide_eq_true_eq] at here
    exact here.resolve_left other

/-! ### Equal images come from equal values -/

/-- Two terms with a common image display each other if no constant of one of
them shares its image. Both terms can end their collections in variables. -/
theorem keepsMost.related (ok : keepsMost b T U) (values : hasValues T) (fixed : FixedHeads b)
    (action : TypedInterpretation (rules T.entry) (rules U.entry) b)
    {Γ Δ : Context n} {x y A B : Term n} (hx : Judgment (rules T.entry) Γ x A)
    (hy : Judgment (rules T.entry) Δ y B) (fx : written T x) (fy : written T y)
    (own : ∀ c ∈ constantNames y, unshared b T.entry c)
    (same : Related U (expand b x) (expand b y)) : Related T x y :=
  related_of_images (keepsMost.read ok values fixed) action hx hy fx fy (within_iff.mpr own) same

/-- Two terms with a common image display each other. -/
theorem valuesSent.related (ok : valuesSent b T U) (values : hasValues T) (fixed : FixedHeads b)
    (action : TypedInterpretation (rules T.entry) (rules U.entry) b)
    {Γ Δ : Context n} {x y A B : Term n} (hx : Judgment (rules T.entry) Γ x A)
    (hy : Judgment (rules T.entry) Δ y B) (fx : written T x) (fy : written T y)
    (same : Related U (expand b x) (expand b y)) : Related T x y :=
  keepsMost.related (parts ok).1 values fixed action hx hy fx fy (fun c inside =>
    List.all_eq_true.mp (parts ok).2 c
      (known_iff.mp (.inl (declared_constants hy.typing c inside)))) same

private theorem third_eq : ∀ k : List Bool, third k = k[2]?.getD false
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ => rfl

/-- A constant is given what it asks for. -/
theorem covers_asked {need : DeclName → Nat} {W : Fin n → Bool} {c : DeclName} {k : List Bool}
    (h : filled need W k (.const c)) : Covers (asked need c) k := by
  obtain ⟨size,rest⟩ := parts h
  have size := of_decide_eq_true size
  have go : ∀ (i : Nat) {m : Nat} {k : List Bool}, m ≤ k.length →
      (∀ j, i + j = 2 → (collOf? collConsName c).isSome → k[j]?.getD false) →
      Covers ((List.range' i m).map fun i => i == 2 && (collOf? collConsName c).isSome) k := by
    intro i m
    induction m generalizing i with
    | zero => exact fun _ _ => trivial
    | succ m ih =>
      intro k le each
      cases k with
      | nil => cases le
      | cons b k =>
        refine ⟨fun here => ?_,ih (i+1) (Nat.le_of_succ_le_succ le) fun j at_ =>
          each (j+1) (by omega)⟩
        obtain ⟨at_,cell⟩ := parts here
        exact each 0 (eq_of_beq at_) cell
  rw [asked,List.range_eq_range']
  refine go 0 size fun j at_ cell => ?_
  obtain rfl : j = 2 := by omega
  rcases Bool.or_eq_true_iff.mp rest with none | marked
  · rw [Option.isNone_iff_eq_none.mp none] at cell
    cases cell
  · rwa [third_eq] at marked

theorem missing_expand (fixed : FixedHeads b) {W : Fin n → Bool} {t : Term n} {k : Nat}
    (h : missing W t = some k) : missing W (expand b t) = some k := by
  induction t generalizing k with
  | var => exact h
  | const c =>
    change missing W (liftClosed (b c)) = some k
    rcases Bool.or_eq_true_iff.mp (missing_const h) with here | here <;>
      obtain ⟨i,found⟩ := Option.isSome_iff_exists.mp here <;>
      obtain rfl := collOf?_eq_some found
    · rw [(fixed i).1]
      exact h
    · rw [(fixed i).2]
      exact h
  | app f x hf _ => exact supplied_some.mpr (hf (supplied_some.mp h))
  | _ => cases h

/-- The image of a complete term is complete. The image of a term whose
collections end in variables of a set has the same property. -/
theorem keepsArguments.image (ok : keepsArguments b T U) (fixed : FixedHeads b) {x : Term n} :
    ∀ {W : Fin n → Bool} {k : List Bool},
    Within (· ∈ declaredNames T.entry) x → filled (needs T.entry) W k x →
      filled (needs U.entry) W k (expand b x) := by
  induction x with
  | var | head => exact fun _ _ => rfl
  | const c =>
    intro W k known full
    change filled (needs U.entry) W k (liftClosed (b c)) = true
    rw [liftClosed,filled_rename,show (fun i => W (Fin.elim0 i)) = fun _ => false from
      funext fun i => i.elim0]
    exact filled_more (covers_asked full) (List.all_eq_true.mp ok c known)
  | app f x hf hx =>
    exact fun known full => Bool.and_eq_true_iff.mpr
      ⟨filled_argument (missing_expand fixed) (hf known.1 (parts full).1),
        hx known.2 (parts full).2⟩
  | pi f x hf hx | sigma f x hf hx | pair f x hf hx =>
    exact fun known full => Bool.and_eq_true_iff.mpr
      ⟨hf known.1 (parts full).1,hx known.2 (parts full).2⟩
  | id A x y hA hx hy =>
    exact fun known full => Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨hA known.1 (parts (parts full).1).1,hx known.2.1 (parts (parts full).1).2⟩,
        hy known.2.2 (parts full).2⟩
  | lam x ih | fst x ih | snd x ih | refl x ih => exact fun known full => ih known full

/-! ### Computing in the image of a term -/

/-- An abstraction applied to these arguments is computed. -/
def applied : Term n → List (Term n) → Term n
  | f, [] => f
  | .lam p, x :: xs => applied (inst0 x p) xs
  | f, x :: xs => applied (.app f x) xs

private theorem spread (xs : List (Term n)) : ∀ {f g : Term n}, ReducesStar Tower.rules f g →
    ReducesStar Tower.rules (xs.foldl .app f) (xs.foldl .app g) := by
  induction xs with
  | nil => exact fun go => go
  | cons x xs ih => exact fun go => ih (.app go .refl)

theorem applied_steps (xs : List (Term n)) : ∀ f : Term n,
    ReducesStar Tower.rules (xs.foldl .app f) (applied f xs) := by
  induction xs with
  | nil => exact fun _ => .refl
  | cons x xs ih =>
    intro f
    cases f with
    | lam p => exact (spread xs (.single (.betaPi p x))).trans (ih _)
    | _ => exact ih _

/-- The image of a term in which each constant has been applied to its
arguments. -/
def pressed (b : Bodies Tower.Head) : {n : Nat} → Term n → List (Term n) → Term n
  | _, .app f x, xs => pressed b f (pressed b x [] :: xs)
  | _, .const c, xs => applied (liftClosed (b c)) xs
  | _, .lam p, xs => applied (.lam (pressed b p [])) xs
  | _, .var i, xs => applied (.var i) xs
  | _, .head u, xs => applied (.head u) xs
  | _, .pi A B, xs => applied (.pi (pressed b A []) (pressed b B [])) xs
  | _, .sigma A B, xs => applied (.sigma (pressed b A []) (pressed b B [])) xs
  | _, .id A x y, xs => applied (.id (pressed b A []) (pressed b x []) (pressed b y [])) xs
  | _, .pair x y, xs => applied (.pair (pressed b x []) (pressed b y [])) xs
  | _, .fst x, xs => applied (.fst (pressed b x [])) xs
  | _, .snd x, xs => applied (.snd (pressed b x [])) xs
  | _, .refl x, xs => applied (.refl (pressed b x [])) xs

theorem pressed_steps : ∀ {n : Nat} (t : Term n) (xs : List (Term n)),
    ReducesStar Tower.rules (xs.foldl .app (expand b t)) (pressed b t xs)
  | _, .app f x, xs =>
    (spread xs (.app .refl (pressed_steps x []))).trans (pressed_steps f (pressed b x [] :: xs))
  | _, .const _, xs => applied_steps xs _
  | _, .lam p, xs => (spread xs (.lam (pressed_steps p []))).trans (applied_steps xs _)
  | _, .var _, xs => applied_steps xs _
  | _, .head _, xs => applied_steps xs _
  | _, .pi A B, xs =>
    (spread xs (.pi (pressed_steps A []) (pressed_steps B []))).trans (applied_steps xs _)
  | _, .sigma A B, xs =>
    (spread xs (.sigma (pressed_steps A []) (pressed_steps B []))).trans (applied_steps xs _)
  | _, .id A x y, xs =>
    (spread xs (.id (pressed_steps A []) (pressed_steps x []) (pressed_steps y []))).trans
      (applied_steps xs _)
  | _, .pair x y, xs =>
    (spread xs (.pair (pressed_steps x []) (pressed_steps y []))).trans (applied_steps xs _)
  | _, .fst x, xs => (spread xs (.fst (pressed_steps x []))).trans (applied_steps xs _)
  | _, .snd x, xs => (spread xs (.snd (pressed_steps x []))).trans (applied_steps xs _)
  | _, .refl x, xs => (spread xs (.refl' (pressed_steps x []))).trans (applied_steps xs _)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
