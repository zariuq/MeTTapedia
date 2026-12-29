module

import all Init.Prelude

public import Mettapedia.Languages.MeTTa.Relay.InterfaceAbstraction

/-!
# Transporting a client from a selected interface into its library

Look only at the declared types, treating each selected definition as
a parameter. The library can include intervening rows and unselected
constructors. No equality of implementations follows from this map.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InterfaceProjection

open SignatureFormation InterfaceAbstraction
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open ExecutableWrittenChecking (SourceContext)

variable {n m k : Nat} {left : Names n} {right : Names m}

private theorem of_resolved {x : DeclName} {u : Tm Tower.Head n}
    (read : resolve left x = some u) (ρ : Ren n m) :
    ATm.ofTm (rename ρ u) = ATm.rename ρ (ATm.ofTm u) := by
  unfold resolve at read
  split at read
  · cases read; rfl
  · obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp read
    rfl

theorem annotated_rename {ρ : Ren n m} (h : Keeps left right ρ)
    (ι : Ren k n) (t : ATm Nat k) {a : ATm Tower.Head n}
    (found : annotateNames left ι t = some a) :
    annotateNames right (fun i => ρ (ι i)) t = some (ATm.rename ρ a) := by
  have under {a b c : Nat} (σ : Ren b c) (τ : Ren a b) :
      liftRen (fun i => σ (τ i)) = fun i => liftRen σ (liftRen τ i) := by
    funext i; cases i using Fin.cases <;> rfl
  induction t generalizing m n with
  | var | head => simp [annotateNames] at found; subst a; rfl
  | const x =>
    simp [annotateNames, Option.bind_eq_some_iff] at found
    obtain ⟨_, hx, rfl⟩ := found
    simp [annotateNames, h x _ hx, of_resolved hx]
  | pi _ _ l r | sigma _ _ l r | lamTyped _ _ l r =>
    simp [annotateNames, Option.bind_eq_some_iff] at found
    obtain ⟨_, hl, _, hr, rfl⟩ := found
    rw [annotateNames, ATm.rename, under ρ ι, l h _ hl, r h.upward _ hr]
    rfl
  | app _ _ l r | pair _ _ l r =>
    simp [annotateNames, Option.bind_eq_some_iff] at found
    obtain ⟨_, hl, _, hr, rfl⟩ := found
    simp [annotateNames, ATm.rename, l h _ hl, r h _ hr]
  | id _ _ _ l r u =>
    simp [annotateNames, Option.bind_eq_some_iff] at found
    obtain ⟨_, hl, _, hr, _, hu, rfl⟩ := found
    simp [annotateNames, ATm.rename, l h _ hl, r h _ hr, u h _ hu]
  | lamBare _ ih =>
    simp [annotateNames, Option.bind_eq_some_iff] at found
    obtain ⟨_, hx, rfl⟩ := found
    rw [annotateNames, ATm.rename, under ρ ι, ih h.upward _ hx]
    rfl
  | fst _ ih | snd _ ih | refl _ ih =>
    simp [annotateNames, Option.bind_eq_some_iff] at found
    obtain ⟨_, hx, rfl⟩ := found
    simp [annotateNames, ATm.rename, ih h _ hx]

variable {s t : Frame} {Q : Rules Tower.Head}

theorem keep_client {claim : Claim} (incl : Extension s t) (checked : Supported Q s claim) :
    Supported Q t claim := by
  obtain ⟨ρ, ctx, holds⟩ := incl
  have same : (fun i : Fin 0 => ρ (Fin.elim0 i)) = Fin.elim0 := by funext i; exact i.elim0
  obtain ⟨A, a, u, rA, ra, dom, hu, body⟩ := checked
  have reads {b : ATm Nat 0} {y} (h : readSource s b = some y) :
      readSource t b = some (ATm.rename ρ y) := by
    have e := annotated_rename holds Fin.elim0 b h
    rwa [same] at e
  refine ⟨_, _, u, reads rA, reads ra, dom.rename ctx, hu, ?_⟩
  rw [ATm.erase_rename]
  exact body.rename ctx

/-- Bind one more name at any available position of the receiving
frame. This part of the construction uses no typing assumptions. -/
theorem keep_name {x : DeclName} {ρ : Ren n m} {i : Fin m}
    (holds : Keeps left right ρ) (fresh : resolve left x = none)
    (name : resolve right x = some (.var i)) :
    Keeps (push left x) right (Fin.cases i ρ) := by
  intro y u defined
  by_cases same : y = x
  · subst y
    have free : builtin x = none := by
      unfold resolve at fresh
      split at fresh <;> first | assumption | contradiction
    rw [newest _ _ free] at defined
    cases defined
    exact name
  · rw [older _ same] at defined
    obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp defined
    rw [rename_comp]
    exact holds y v h

/-- The selected slot need not be last in the recipient. -/
theorem include_slot {x : DeclName} {A : Tm Nat 0} {T : Tm Tower.Head s.size}
    (prior : Extension s t) (fresh : resolve s.names x = none)
    (readT : read s.names A = some T) (atTarget : Declared t x A) :
    Extension (s.add x T) t := by
  obtain ⟨ρ, ctx, holds⟩ := prior
  obtain ⟨i, name, ty⟩ := atTarget
  have matchTy := Option.some.inj (ty.symm.trans (read_rename holds A readT))
  let θ : Ren (s.size + 1) t.size := Fin.cases i ρ
  have reduce (u : Tm Tower.Head s.size) : rename θ (rename wk u) = rename ρ u := by
    rw [rename_comp]
    rfl
  refine ⟨θ, ?_, keep_name holds fresh name⟩
  · intro j
    refine Fin.cases ?_ (fun u => ?_) j
    · change t.context.lookup i = rename θ (rename wk T)
      rwa [reduce]
    · change t.context.lookup (ρ u) = rename θ (rename wk (s.context.lookup u))
      rw [reduce, ctx]

structure Slot where
  name : DeclName
  type : ATm Nat 0

def entries : Item → List Slot
  | .definition d => [⟨d.name, d.type⟩]
  | .family d => ⟨d.name, .ofTm d.kind⟩ ::
      d.constructors.map (fun e => ⟨e.label, .ofTm e.body⟩)

theorem issued {items : List Item} (lib : Library Q s items t)
    {d : Slot} (mem : d ∈ items.flatMap entries) :
    Declared t d.name d.type.erase := by
  obtain ⟨a, ha, e⟩ := List.mem_flatMap.mp mem
  obtain ⟨origin, next, ok, later⟩ := lib.atEntry ha
  apply Declared.kept _ later
  cases a with
  | definition b =>
    simp [entries] at e
    subst d
    exact Issued.declared ok
  | family f =>
    rcases List.mem_cons.mp e with rfl | row
    · simpa only [ATm.erase_ofTm] using Family.declared ok
    · obtain ⟨c, member, rfl⟩ := List.mem_map.mp row
      change Family Q origin f next at ok
      cases ok with
      | intro _ _ _ _ _ _ rows =>
        simp only [ATm.erase_ofTm]
        exact (rows.entry member).1

structure View where
  frame : Frame
  context : SourceContext Tower.Head frame.size
  fits : context.erase = frame.context

def View.extend (v : View) (x : DeclName) (A : ATm Tower.Head v.frame.size) : View :=
  ⟨v.frame.add x A.erase, .snoc v.context A, congrArg (fun Γ => Ctx.snoc Γ A.erase) v.fits⟩

/-- Input is newest first. Domains are read in the smaller view itself.
Missing dependencies or repeated names prevent a view from being built. -/
def build : List Slot → Option View
  | [] => some ⟨Frame.empty, .nil, rfl⟩
  | d :: ds =>
    match build ds with
    | none => none
    | some v =>
      match resolve v.frame.names d.name with
      | some _ => none
      | none => (readSource v.frame d.type).map (v.extend d.name)

theorem includes {ds : List Slot} {v : View} (done : build ds = some v)
    (has : ∀ d ∈ ds, Declared t d.name d.type.erase) : Extension v.frame t := by
  induction ds generalizing v with
  | nil =>
    cases done
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    intro x u found
    change resolve Frame.empty.names x = some u at found
    unfold resolve at found ⊢
    split at found
    · cases found
      rfl
    · contradiction
  | cons d ds ih =>
    rw [build] at done
    split at done <;> try contradiction
    rename_i prev prior
    split at done <;> try contradiction
    rename_i free
    obtain ⟨A, readA, rfl⟩ := Option.map_eq_some_iff.mp done
    exact include_slot (ih prior (fun e h => has e (List.mem_cons_of_mem _ h)))
      free (erase_resolution _ _ _ readA) (has _ List.mem_cons_self)

/-- Local variables are already scoped. Constants appearing only in
lambda domains still contribute to the interface. -/
def names : {n : Nat} → ATm Nat n → List DeclName
  | _, .var _ | _, .head _ => []
  | _, .const x => [x]
  | _, .pi a b | _, .sigma a b | _, .lamTyped a b => names a ++ names b
  | _, .id a x y => names a ++ names x ++ names y
  | _, .app f a | _, .pair f a => names f ++ names a
  | _, .lamBare x | _, .fst x | _, .snd x | _, .refl x => names x

def pick : List Slot → List DeclName → List Slot
  | [], _ => []
  | d :: ds, needs =>
    if d.name ∈ needs then d :: pick ds (names d.type ++ needs) else pick ds needs

theorem pick_subset (ds : List Slot) (needs : List DeclName) : pick ds needs ⊆ ds := by
  induction ds generalizing needs with
  | nil => exact List.Subset.refl _
  | cons d ds ih =>
    rw [pick]
    split
    · exact List.cons_subset_cons _ (ih _)
    · exact List.Subset.trans (ih _) (List.subset_cons_of_subset _ (List.Subset.refl _))

/-- No slot is chosen gratuitously. Any collection containing the roots
and closed under type dependencies in the given signature contains
every selected declaration. This is a syntactic demand, not a claim
about which names the program evaluates. -/
theorem required {ds : List Slot} {needs : List DeclName} {keep : DeclName → Prop}
    (root : ∀ x ∈ needs, keep x)
    (closed : ∀ d ∈ ds, keep d.name → ∀ x ∈ names d.type, keep x) :
    ∀ d ∈ pick ds needs, keep d.name := by
  induction ds generalizing needs with
  | nil => simp [pick]
  | cons d ds ih =>
    have tail := fun a ha => closed a (List.mem_cons_of_mem d ha)
    rw [pick]
    split
    next needed =>
      have here := root d.name needed
      refine List.forall_mem_cons.mpr ⟨here, ih ?_ tail⟩
      intro x hx
      rcases List.mem_append.mp hx with dep | other
      · exact closed _ List.mem_cons_self here x dep
      · exact root _ other
    next => exact ih root tail

def demand (items : List Item) (claim : Claim) : List Slot :=
  pick (items.flatMap entries).reverse (names claim.term ++ names claim.type)

def project (items : List Item) (claim : Claim) : Option View :=
  build (demand items claim)

theorem transferred {items target : List Item} {v : View} {claim : Claim}
    (lib : Library Q s target t) (built : project items claim = some v)
    (survive : demand items claim ⊆ target.flatMap entries) : Extension v.frame t :=
  includes built (fun _ h => issued lib (survive h))

theorem project_extension {items : List Item} {v : View} {claim : Claim}
    (lib : Library Q s items t) (built : project items claim = some v) : Extension v.frame t := by
  apply includes built
  intro d h
  exact issued lib (List.mem_reverse.mp (pick_subset _ _ h))

open NumbersWithIdentity

def check (l : Levels) (fuel : Nat) (items : List Item) (claim : Claim) : Bool :=
  match project items claim with
  | none => false
  | some v => accepts l fuel v.frame v.context claim

/-- A typing result survives even across changes of body, order and
unused declarations, if the new library was formed independently and
contains the selected names with their written types. -/
theorem check_after_edit {l : Levels} {fuel : Nat} {items target : List Item} {claim : Claim}
    (lib : Library (rules l) s target t) (yes : check l fuel items claim = true)
    (survive : demand items claim ⊆ target.flatMap entries) :
    Supported (rules l) t claim := by
  unfold check at yes
  split at yes
  · contradiction
  next v built =>
    exact keep_client (transferred lib built survive) (accepts_sound v.fits yes).2

theorem check_sound {l : Levels} {fuel : Nat} {items : List Item} {claim : Claim}
    (lib : Library (rules l) s items t) (yes : check l fuel items claim = true) :
    Supported (rules l) t claim :=
  check_after_edit lib yes (fun _ h => List.mem_reverse.mp (pick_subset _ _ h))

/-- Establish the library premise constructively for a sequence of
definitions. Both transparent and opaque names must supply a body. -/
def definitions (l : Levels) (fuel : Nat) : View → List Binding → Option View
  | v, [] => some v
  | v, d :: ds =>
    match resolve v.frame.names d.name with
    | some _ => none
    | none =>
      match readSource v.frame d.type with
      | none => none
      | some A =>
        if accepts l fuel v.frame v.context ⟨d.type, d.value⟩ then
          definitions l fuel (v.extend d.name A) ds
        else none

theorem definitions_sound {l : Levels} {fuel : Nat} {v u : View} {ds : List Binding}
    (ok : definitions l fuel v ds = some u) :
    Library (rules l) v.frame (ds.map Item.definition) u.frame := by
  induction ds generalizing v with
  | nil => cases ok; exact .nil
  | cons d ds ih =>
    rw [definitions] at ok
    split at ok <;> try contradiction
    rename_i fresh
    split at ok <;> try contradiction
    rename_i A readA
    split at ok <;> try contradiction
    rename_i yes
    obtain ⟨_, value, level, found, written, dom, hu, body⟩ := (accepts_sound v.fits yes).2
    obtain rfl := Option.some.inj (readA.symm.trans found)
    exact .cons (Issued.intro fresh readA written dom hu body) (ih ok)

namespace Controls

def levels : Levels := ⟨.const 0, .const 1, .const 2⟩
def nat : ATm Nat 0 := .const `Nat
def endpoint : Binding := ⟨`endpoint, nat, .const `zero, false⟩
def spare : Binding := ⟨`spare, nat, .const `zero, false⟩
def atPoint : ATm Nat 0 := .id nat (.const `endpoint) (.const `endpoint)
def witness : Binding := ⟨`witness, atPoint, .refl (.const `endpoint), true⟩
def use : Binding := ⟨`use, .pi atPoint (.const `Nat), .lamBare (.const `zero), false⟩
def first := [endpoint, spare, witness, use]
def book := first.map Item.definition
def edited := [endpoint, {use with value := .lamBare (.app (.const `succ) (.const `zero))}, witness]
def base : View := ⟨Frame.empty, .nil, rfl⟩
def client : Claim := ⟨nat, .app (.const `use) (.const `witness)⟩

theorem projection :
    (demand book client).map Slot.name = [`use, `witness, `endpoint] ∧
    check levels 96 book client = true ∧
    (project ([spare, witness, use].map Item.definition) client).isNone = true ∧
    (project ([witness, endpoint, use].map Item.definition) client).isNone = true := by
  decide +kernel

theorem libraries :
    (definitions levels 96 base first).isSome = true ∧
    (definitions levels 96 base edited).isSome = true ∧
    (definitions levels 96 base [endpoint, endpoint]).isNone = true ∧
    (definitions levels 96 base [endpoint, {witness with value := .const `zero}]).isNone = true := by
  decide +kernel

/-- Drop a spare name, move a function before the witness and change its
return value. The original interface check still serves the named client. -/
theorem surviving :
    ∃ src dst, Library (rules levels) Frame.empty book src ∧
      Library (rules levels) Frame.empty (edited.map Item.definition) dst ∧
      Supported (rules levels) src client ∧ Supported (rules levels) dst client := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp libraries.1
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp libraries.2.1
  have original := definitions_sound hv
  have later := definitions_sound hu
  refine ⟨_, _, original, later, check_sound original projection.2.1,
    check_after_edit later projection.2.1 ?_⟩
  change ([⟨`use, use.type⟩, ⟨`witness, witness.type⟩, ⟨`endpoint, nat⟩] : List Slot) ⊆
    ([⟨`endpoint, nat⟩, ⟨`use, use.type⟩, ⟨`witness, witness.type⟩] : List Slot)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl h

end Controls

end Mettapedia.Languages.MeTTa.Relay.InterfaceProjection
