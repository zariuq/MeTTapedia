module

public import Mettapedia.GSLT.Compilation.Correctness.LocalCompletion

/-!
# Structural rules for the unassigned parameters of a firing

A witness for an unused parameter lives in its own telescope. An
interpretation may omit, repeat or reorder these witnesses. It must
account for each receiving slot, even if the endpoints do not mention
that slot. Distinct slots of the same sort can carry different terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences.Fillers

open Mettapedia.OSLF.MeTTaIL Syntax Match

/-- A position in the declaration still open after the calls. -/
inductive Slot (bs : Bindings) : Context → Type
  | here {x Δ a ctx} (absent : bs.lookup x = none) : Slot bs ((x,Δ,a) :: ctx)
  | next {h ctx} (i : Slot bs ctx) : Slot bs (h :: ctx)

variable {bs cs ds : Bindings} {xs ys zs : Context}
  {J K L : Typing} {Γ : List TypeExpr}

abbrev Domain := List TypeExpr × TypeExpr

def Slot.domain : {ctx : Context} → Slot bs ctx → Domain
  | _ :: _, .here (Δ := Δ) (a := a) _ => (Δ,a)
  | _ :: _, .next i => i.domain

abbrev Values (J : Typing) (Γ : List TypeExpr) (bs : Bindings) (xs : Context) :=
  (i : Slot bs xs) → { v : Pattern // J (i.domain.1 ++ Γ) v i.domain.2 }

/-- All missing values, indexed by position including repetitions. -/
def values : {xs : Context} → Fillers J Γ bs xs → Values J Γ bs xs
  | _, .nil, i => nomatch i
  | _, .supplied found _, .here absent => False.elim (found absent)
  | _, .supplied _ rest, .next i => values rest i
  | _, .missing _ v h _, .here _ => ⟨v,h⟩
  | _, .missing _ _ _ rest, .next i => values rest i

def assemble : {ctx : Context} → Values J Γ bs ctx → Fillers J Γ bs ctx
  | [], _ => .nil
  | (x,_,_) :: _, v =>
    let tail := assemble (fun i => v (.next i))
    if h : bs.lookup x = none then
      .missing h (v (.here h)).val (v (.here h)).property tail
    else .supplied h tail

@[simp] theorem assemble_values (w : Fillers J Γ bs xs) : assemble (values w) = w := by
  induction w with
  | nil => rfl
  | supplied found w ih =>
    rw [assemble, dite_eq_right found]
    exact congrArg (Fillers.supplied found) ih
  | missing absent v h w ih =>
    rw [assemble, dite_eq_left absent]
    exact congrArg (Fillers.missing absent v h) ih

@[simp] theorem values_assemble (v : Values J Γ bs xs) : values (assemble v) = v := by
  funext i
  induction i with
  | here absent => rw [assemble,dite_eq_left absent]; rfl
  | @next row ctx i ih =>
    obtain ⟨x,Δ,a⟩ := row
    by_cases h : bs.lookup x = none
    · rw [assemble,dite_eq_left h]
      exact ih (fun i => v (.next i))
    · rw [assemble,dite_eq_right h]
      exact ih (fun i => v (.next i))

/-- The order map goes from the receiving obligations to their sources. -/
structure Selection (σ : TypeExpr → TypeExpr) (bs : Bindings) (xs : Context)
    (cs : Bindings) (ys : Context) where
  port : Slot cs ys → Slot bs xs
  typed : ∀ i, i.domain = (((port i).domain.1.map σ), σ (port i).domain.2)

variable {σ τ : TypeExpr → TypeExpr}

def Selection.identity (bs : Bindings) (xs : Context) : Selection id bs xs bs xs where
  port := id
  typed i := by simp

def Selection.comp (g : Selection τ cs ys ds zs) (f : Selection σ bs xs cs ys) :
    Selection (τ ∘ σ) bs xs ds zs where
  port i := f.port (g.port i)
  typed i := by rw [g.typed, f.typed]; simp

variable {Ω Ξ : List TypeExpr} {F G : List TypeExpr → Pattern → Pattern}

abbrev Preserves (J K : Typing) (σ : TypeExpr → TypeExpr) (F : List TypeExpr → Pattern → Pattern) :=
  ∀ Δ p a, J Δ p a → K (Δ.map σ) (F Δ p) (σ a)

def Selection.transfer (f : Selection σ bs xs cs ys)
    (base : Γ.map σ = Ω) (step : Preserves J K σ F)
    (w : Fillers J Γ bs xs) : Fillers K Ω cs ys :=
  assemble fun i =>
    let j := f.port i
    let v := w.values j
    Subtype.mk (F (j.domain.1 ++ Γ) v.val) (by
      have typed := step _ _ _ v.property
      rw [List.map_append, base] at typed
      rw [f.typed]
      exact typed)

@[simp] theorem Selection.value (f : Selection σ bs xs cs ys)
    (base : Γ.map σ = Ω) (step : Preserves J K σ F)
    (w : Fillers J Γ bs xs) (i : Slot cs ys) :
    ((f.transfer base step w).values i).val =
      F ((f.port i).domain.1 ++ Γ) (w.values (f.port i)).val := by
  unfold transfer
  rw [values_assemble]

private theorem ext_values {w u : Fillers J Γ bs xs}
    (h : ∀ i, (w.values i).val = (u.values i).val) : w = u := by
  have eq : w.values = u.values := funext fun i => Subtype.ext (h i)
  simpa only [assemble_values] using congrArg assemble eq

theorem transfer_identity (w : Fillers J Γ bs xs) :
    (Selection.identity bs xs).transfer (List.map_id Γ)
      (K := J) (F := fun _ p => p) (fun Δ p a h => by simpa using h) w = w := by
  apply ext_values
  intro i
  rw [Selection.value]
  rfl

theorem transfer_comp (f : Selection σ bs xs cs ys) (g : Selection τ cs ys ds zs)
    (a : Γ.map σ = Ω) (b : Ω.map τ = Ξ) (h : Preserves J K σ F) (k : Preserves K L τ G)
    (w : Fillers J Γ bs xs) :
    g.transfer b k (f.transfer a h w) =
      (g.comp f).transfer (F := fun Δ p => G (Δ.map σ) (F Δ p))
        (by rw [← List.map_map,a,b])
        (fun Δ p t typed => by rw [← List.map_map]; exact k _ _ _ (h _ _ _ typed)) w := by
  apply ext_values
  intro i
  rw [Selection.value,Selection.value,Selection.value]
  have dom := congrArg Prod.fst (f.typed (g.port i))
  rw [List.map_append,a,dom]
  rfl

/-- Two routes agree on a receipt precisely when their selected terms
agree at all the observed positions. In particular a later arrow can
forget their only point of disagreement. -/
theorem transfer_eq_iff (f g : Selection σ bs xs cs ys)
    (base : Γ.map σ = Ω) (step : Preserves J K σ F)
    (w : Fillers J Γ bs xs) :
    f.transfer base step w = g.transfer base step w ↔
      ∀ i, F ((f.port i).domain.1 ++ Γ) (w.values (f.port i)).val =
           F ((g.port i).domain.1 ++ Γ) (w.values (g.port i)).val := by
  constructor
  · intro eq i
    rw [← f.value base step, ← g.value base step, eq]
  · intro h
    apply ext_values
    simpa only [Selection.value] using h

/-- A common later observation equalizes all evidence if its slots
read the same earlier positions on both routes. -/
theorem equalize (f g : Selection σ bs xs cs ys) (e : Selection τ cs ys ds zs)
    (same : ∀ i, f.port (e.port i) = g.port (e.port i))
    (base : Γ.map (τ ∘ σ) = Ξ) (step : Preserves J L (τ ∘ σ) F)
    (w : Fillers J Γ bs xs) :
    (e.comp f).transfer base step w = (e.comp g).transfer base step w := by
  apply (transfer_eq_iff ..).mpr
  intro i
  exact congrArg (fun j : Slot bs xs => F (j.domain.1 ++ Γ) (w.values j).val) (same i)

theorem Selection.residual (f : Selection σ bs xs cs ys)
    (base : Γ.map σ = Ω) (step : Preserves J K σ F)
    (supply : Residual J Γ xs bs) : Residual K Ω ys cs := by
  obtain ⟨w⟩ := fillers_iff.mpr supply
  exact fillers_iff.mp ⟨f.transfer base step w⟩

def slots (bs : Bindings) : (xs : Context) → List (Slot bs xs)
  | [] => []
  | (x,_,_) :: xs =>
    let tail := (slots bs xs).map Slot.next
    if h : bs.lookup x = none then .here h :: tail else tail

theorem mem_slots (i : Slot bs xs) : i ∈ slots bs xs := by
  induction i with
  | here h => simp [slots,h]
  | @next row ctx i ih =>
    obtain ⟨x,Δ,a⟩ := row
    rw [slots]
    split
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ih)
    · exact List.mem_map_of_mem ih

/-- Position among earlier still-open declarations of the same domain. -/
def Slot.rank : {ctx : Context} → Slot bs ctx → Nat
  | _, .here _ => 0
  | (x,Δ,a) :: _, .next i =>
    if bs.lookup x = none ∧ (Δ,a) = i.domain then i.rank + 1 else i.rank

def candidates (σ : TypeExpr → TypeExpr) (bs : Bindings) (xs : Context) (d : Domain) :=
  (slots bs xs).filter fun j => decide (d = (j.domain.1.map σ, σ j.domain.2))

theorem Slot.self (i : Slot bs xs) : (candidates id bs xs i.domain)[i.rank]? = some i := by
  induction i with
  | here h => simp [candidates,slots,h,Slot.rank,Slot.domain]
  | @next row ctx i ih =>
    obtain ⟨x,Δ,a⟩ := row
    unfold candidates at *
    by_cases h : bs.lookup x = none
    · by_cases same : (Δ,a) = i.domain
      · simpa [slots,h,Slot.rank,Slot.domain,List.filter_map,same,Function.comp_def] using ih
      · simpa [slots,h,Slot.rank,Slot.domain,List.filter_map,same,Ne.symm same,Function.comp_def] using ih
    · simpa [slots,h,Slot.rank,Slot.domain,List.filter_map,Function.comp_def] using ih

/-- Match occurrences in declaration order. Reuse an earlier value only
after the distinct occurrences of that domain have been exhausted. -/
def sourceSlot? (σ : TypeExpr → TypeExpr) (bs : Bindings) (xs : Context) (i : Slot cs ys) :=
  let fits := candidates σ bs xs i.domain
  fits[i.rank]?.or fits.head?

theorem sourceSlot?_mem {i : Slot cs ys} {j : Slot bs xs}
    (found : sourceSlot? σ bs xs i = some j) : j ∈ candidates σ bs xs i.domain := by
  unfold sourceSlot? at found
  dsimp only at found
  cases h : (candidates σ bs xs i.domain)[i.rank]? with
  | some a =>
    simp [h] at found
    subst a
    exact List.mem_of_getElem? h
  | none =>
    simp [h] at found
    exact List.mem_of_mem_head? found

def covers (σ : TypeExpr → TypeExpr) (bs : Bindings) (xs : Context) (cs : Bindings)
    (ys : Context) : Bool :=
  (slots cs ys).all fun i => (sourceSlot? σ bs xs i).isSome

def select (h : covers σ bs xs cs ys = true) : Selection σ bs xs cs ys :=
  let ok (i : Slot cs ys) := List.all_eq_true.mp h i (mem_slots i)
  { port := fun i => (sourceSlot? σ bs xs i).get (ok i)
    typed := fun i =>
      of_decide_eq_true (List.mem_filter.mp (sourceSlot?_mem (Option.some_get (ok i)).symm)).2 }

theorem covers_iff : covers σ bs xs cs ys = true ↔ Nonempty (Selection σ bs xs cs ys) := by
  refine ⟨fun h => ⟨select h⟩,?_⟩
  rintro ⟨f⟩
  refine List.all_eq_true.mpr fun i _ => ?_
  have mem : f.port i ∈ candidates σ bs xs i.domain :=
    List.mem_filter.mpr ⟨mem_slots _, decide_eq_true (f.typed i)⟩
  unfold sourceSlot?
  cases h : candidates σ bs xs i.domain with
  | nil => simp [h] at mem
  | cons a rest => simp

theorem select_identity (h : covers id bs xs bs xs = true) (i : Slot bs xs) :
    (select h).port i = i := by
  simp [select,sourceSlot?,Slot.self]

/-- Exact for uniform structural maps. A particular target theory may
provide additional constructors. Those already discharged obligations
should be removed before applying this criterion. -/
theorem selection_iff :
    Nonempty (Selection σ bs xs cs ys) ↔
    ∀ (J K : Typing) (F : List TypeExpr → Pattern → Pattern) (Γ : List TypeExpr),
      Preserves J K σ F → Residual J Γ xs bs → Residual K (Γ.map σ) ys cs := by
  constructor
  · rintro ⟨f⟩ J K F Γ step
    exact f.residual rfl step
  · intro h
    -- Give precisely the domains of the supplying context a value.
    let A : Typing := fun Δ _ a => ∃ j : Slot bs xs, (Δ,a) = j.domain
    let B : Typing := fun Δ _ a => ∃ j : Slot bs xs,
      (Δ,a) = (j.domain.1.map σ, σ j.domain.2)
    have supply : Residual A [] xs bs := by
      apply fillers_iff.mp
      exact ⟨assemble fun j => ⟨.apply "unit" [],j,by simp⟩⟩
    have step : Preserves A B σ (fun _ p => p) := by
      rintro Δ p a ⟨j,hj⟩
      exact ⟨j,by rw [← hj]⟩
    obtain ⟨v⟩ := fillers_iff.mpr (h A B _ [] step supply)
    have found : ∀ i : Slot cs ys, ∃ j : Slot bs xs,
        i.domain = (j.domain.1.map σ, σ j.domain.2) := by
      intro i
      simpa only [B,List.map_nil,List.append_nil,Prod.mk.eta] using (v.values i).property
    exact ⟨⟨fun i => Classical.choose (found i), fun i => Classical.choose_spec (found i)⟩⟩

#print axioms select_identity
#print axioms selection_iff
#print axioms covers_iff
#print axioms transfer_comp
#print axioms equalize
#print axioms transfer_eq_iff

end Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences.Fillers
