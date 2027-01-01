module

public import Mettapedia.GSLT.Compilation.Correctness.MemberPresentations

/-!
# Transport of membership and universal evidence through identification

Use the key of the receiving member, including its binding structure,
to select a set slot. Several source occurrences can select that same
slot. For a universal premise keep the evidence attached to the final
representative of each receiving class. A bag or vector retains every
occurrence. A subsequent change of presentation can reorder the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.MemberPresentations

open Mettapedia.OSLF.MeTTaIL Syntax
open PremiseValues (Classes)

variable {E F G : Type} {k : CollType} {xs ys : List Pattern}

/-- The target position of a selected source member is unique even
if the map on members is many-to-one. -/
theorem View.slot {f : Pattern → Pattern} (target : View .hashSet (xs.map f) ys)
    (i : Fin xs.length) :
    ∃! j : Fin ys.length, key (f (xs.get i)) = key (ys.get j) := by
  have atTarget : key (f (xs.get i)) ∈ ys.map key :=
    (target.contents _).mp (List.mem_map_of_mem (List.mem_map_of_mem (List.get_mem xs i)))
  obtain ⟨y,mem,same⟩ := List.mem_map.mp atTarget
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  refine ⟨j,same.symm,?_⟩
  intro l hl
  have unique := List.nodup_iff_injective_get.mp (target.irredundant rfl)
  let lift (a : Fin ys.length) : Fin (ys.map key).length := ⟨a.val,by simp⟩
  have ij : lift l = lift j := unique (by simpa [lift] using hl.symm.trans same.symm)
  have sameVal := congrArg Fin.val ij
  exact Fin.ext sameVal

namespace Image

/-- Only the member controls the choice of representative. The proof
remains data, so different proofs of the same fact need not coincide. -/
def entries (E : Type) : Classes (Pattern × E) :=
  ⟨Setoid.ker (key ∘ Prod.fst), fun a b => classes.same a.1 b.1,
    fun a b => classes.compares a.1 b.1⟩

def issue (f : Pattern → Pattern) (g : Pattern → E → F) (x : Pattern × E) : Pattern × F :=
  (f x.1,g x.1 x.2)

def select (k : CollType) (f : Pattern → Pattern) (g : Pattern → E → F)
    (data : List (Pattern × E)) :=
  (entries F).visits k (data.map (issue f g))

theorem contents (f : Pattern → Pattern) (g : Pattern → E → F) (data : List (Pattern × E)) :
    (select k f g data).map Prod.fst = members k ((data.map Prod.fst).map f) := by
  rw [select, ← (entries F).visits_map classes Prod.fst (fun _ _ => Iff.rfl)]
  simp only [members,List.map_map]
  rfl

theorem origin (f : Pattern → Pattern) (g : Pattern → E → F) (data : List (Pattern × E)) :
    (select k f g data).Sublist (data.map (issue f g)) := by
  cases k with
  | hashSet => exact (entries F).sublist _
  | _ => exact List.Sublist.refl _

/-- The selected list, with its original order, commutes with
composition when the second map respects the first target's equality. -/
theorem compose (f h : Pattern → Pattern) (g : Pattern → E → F) (j : Pattern → F → G)
    (pres : ∀ a b, key a = key b → key (h a) = key (h b)) (data : List (Pattern × E)) :
    select k h j (select k f g data) =
      select k (h ∘ f) (fun x e => j (f x) (g x e)) data := by
  have stable : ∀ x y, (entries F).relation.r x y →
      (entries G).relation.r (issue h j x) (issue h j y) :=
    fun x y e => pres _ _ e
  cases k with
  | hashSet =>
    simp only [select, Classes.visits, beq_self_eq_true, ↓reduceIte,
      (entries F).image_iff_preserves (entries G) (issue h j) |>.mpr stable, List.map_map]
    rfl
  | _ => simp only [select,Classes.vector,Classes.bag,List.map_map]; rfl

private theorem valid {R : Pattern → F → Prop} {data : List (Pattern × F)}
    (ok : ∀ pair ∈ data, R pair.1 pair.2) : List.Forall₂ R (data.map Prod.fst) (data.map Prod.snd) := by
  induction data with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (ok _ List.mem_cons_self) (ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)))

/-- The receiver may present a set or bag in a different order.
Each proof is an image of a supplied premise proof. -/
theorem universal {P : Pattern → E → Prop} {Q : Pattern → F → Prop}
    (f : Pattern → Pattern) (g : Pattern → E → F) (data : List (Pattern × E))
    (move : ∀ x e, P x e → Q (f x) (g x e))
    (respects : ∀ {p q e}, key p = key q → Q p e → Q q e)
    (proofs : ∀ pair ∈ data, P pair.1 pair.2)
    (target : View k ((data.map Prod.fst).map f) ys) :
    ∃ out, out.Perm ((select k f g data).map Prod.snd) ∧
      (k = .vec → out = (data.map (issue f g)).map Prod.snd) ∧ List.Forall₂ Q ys out := by
  have licensed : ∀ pair ∈ select k f g data, Q pair.1 pair.2 := by
    intro pair h
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ((origin f g data).subset h)
    exact move _ _ (proofs x mem)
  have read := valid licensed
  rw [contents] at read
  obtain ⟨out,perm,vec,ok⟩ := (computed _ _).transport (R := Q) target respects read
  refine ⟨out,perm,?_,ok⟩
  rintro rfl
  exact vec rfl

open ReferenceStep Match Engine

/-- An ordered traversal keeps a witness for each element. The local
binding returned by its body does not enter the next element. -/
theorem witnesses {input : Inputs} {env : RelationEnv} {l : LanguageDef.Source} {sites : Frame}
    {bs : Bindings} {x : String} {body : Premise} {mode : InternalBoundaryPolicy}
    {ws : List Witness} :
    Inputs.ForAllValid input env l sites bs x body xs ws mode ↔
      List.Forall₂ (fun p w => ∃ out,
        Inputs.PremiseValid input env l sites (bindParameter bs x p) body w out mode) xs ws := by
  induction xs generalizing ws with
  | nil =>
    cases ws with
    | nil =>
      constructor
      · exact fun _ => .nil
      · intro _
        cases mode
        · exact .nil
        · exact .equationalNil
        · exact .presentedNil
    | cons => constructor <;> intro hyp <;> cases hyp
  | cons p ps ih =>
    cases ws with
    | nil => constructor <;> intro hyp <;> cases hyp
    | cons w rest =>
      constructor
      · intro all
        cases all with
        | cons a b | equationalCons a b | presentedCons a b =>
          exact .cons ⟨_,a⟩ (ih.mp b)
      · intro ok
        obtain ⟨⟨out,a⟩,b⟩ := List.forall₂_cons.mp ok
        cases mode
        · exact .cons a (ih.mpr b)
        · exact .equationalCons a (ih.mpr b)
        · exact .presentedCons a (ih.mpr b)

private theorem pairs {R : Pattern → E → Prop} {ws : List E} (h : List.Forall₂ R xs ws) :
    (xs.zip ws).map Prod.fst = xs ∧ ∀ pair ∈ xs.zip ws, R pair.1 pair.2 := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    simp [ih.1,head]
    exact fun a b => ih.2 (a,b)

/-- A proof of each mapped premise suffices for the actual universal
premise. The map can fuse two set slots. Only the chosen image witnesses
occur in the new proof. -/
theorem forAll {i j : Inputs} {u v : RelationEnv} {l m : LanguageDef.Source} {a b : Frame}
    {bs cs : Bindings} {x y : String} {p q : Premise} {s t : InternalBoundaryPolicy}
    {ws : List Witness} (f : Pattern → Pattern) (g : Pattern → Witness → Witness)
    (source : Inputs.ForAllValid i u l a bs x p xs ws s)
    (move : ∀ z w out, Inputs.PremiseValid i u l a (bindParameter bs x z) p w out s →
      ∃ next, Inputs.PremiseValid j v m b (bindParameter cs y (f z)) q (g z w) next t)
    (respects : ∀ z z' w out, key z = key z' →
      Inputs.PremiseValid j v m b (bindParameter cs y z) q w out t →
      ∃ next, Inputs.PremiseValid j v m b (bindParameter cs y z') q w next t)
    (target : View k (xs.map f) ys) :
    ∃ vs, vs.Perm ((select k f g (xs.zip ws)).map Prod.snd) ∧
      Inputs.ForAllValid j v m b cs y q ys vs t := by
  obtain ⟨eq,h⟩ := pairs (witnesses.mp source)
  have read : View k (((xs.zip ws).map Prod.fst).map f) ys := by rw [eq]; exact target
  let P := fun z w => ∃ out, Inputs.PremiseValid i u l a (bindParameter bs x z) p w out s
  let Q := fun z w => ∃ next, Inputs.PremiseValid j v m b (bindParameter cs y z) q w next t
  obtain ⟨vs,per,_,valid⟩ := universal (P := P) (Q := Q) f g (xs.zip ws)
    (fun z w e => e.elim (move z w))
    (fun {z z' w} law e => e.elim fun out hz => respects z z' w out law hz)
    h read
  exact ⟨vs,per,witnesses.mpr valid⟩

#print axioms witnesses
#print axioms forAll

/-- Keep each selected proof paired with the key of the member
it proves. The observer `g` may retain the whole proof or project
only the information required by a particular question. -/
def reports (f : Pattern → Pattern) (g : Pattern → E → F) (data : List (Pattern × E)) :=
  (select .hashSet f g data).map (fun x => (key x.1,x.2))

variable {f : Pattern → Pattern} {g : Pattern → E → F} {data : List (Pattern × E)}

theorem one_per_key (f : Pattern → Pattern) (g : Pattern → E → F) (data : List (Pattern × E)) :
    ((reports f g data).map Prod.fst).Nodup := by
  simp only [reports,List.map_map]
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (entries F).unique _

/-- Selection keeps every reported association exactly when
identified members agree on the evidence seen by this observer. -/
theorem retains_iff :
    (∀ x ∈ data, (key (f x.1),g x.1 x.2) ∈ reports f g data) ↔
    ∀ x ∈ data, ∀ y ∈ data, key (f x.1) = key (f y.1) → g x.1 x.2 = g y.1 y.2 := by
  constructor
  · intro keeps x hx y hy same
    have e := List.inj_on_of_nodup_map (one_per_key f g data) (keeps x hx) (keeps y hy) same
    exact congrArg Prod.snd e
  · intro agrees x hx
    obtain ⟨z,hz,same⟩ := (entries F).classes _ _ (List.mem_map_of_mem (f := issue f g) hx)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ((origin (k := .hashSet) f g data).subset hz)
    exact List.mem_map.mpr ⟨_,hz,Prod.ext (Eq.symm same) (agrees x hx y hy same).symm⟩

private theorem last_selected (z : Pattern × F) (xs : List (Pattern × F)) :
    z ∈ (entries F).distinct (xs ++ [z]) := by
  induction xs with
  | nil => simp [Classes.distinct]
  | cons a xs ih =>
    rw [List.cons_append,Classes.distinct]
    split
    · exact ih
    · exact List.mem_cons_of_mem _ ih

/-- Vary the order of this particular input. Every member can
supply the representative of its class in some order. -/
theorem possible_iff (z : Pattern × F) :
    (∃ other, data.Perm other ∧ z ∈ reports f g other) ↔
    ∃ x ∈ data, (key (f x.1),g x.1 x.2) = z := by
  constructor
  · rintro ⟨other,perm,seen⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp seen
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((origin f g other).subset hy)
    exact ⟨x,perm.mem_iff.mpr hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨s,t,rfl⟩ := List.append_of_mem hx
    refine ⟨(s ++ t) ++ [x],List.perm_middle.trans (List.perm_append_singleton _ _).symm,?_⟩
    refine List.mem_map.mpr ⟨issue f g x,?_,rfl⟩
    simpa [select,Classes.visits] using last_selected (issue f g x) ((s ++ t).map (issue f g))

/-- The selected set of member-proof pairs is independent of
presentation precisely when all proofs identified by this map give
the same report. No equality between unrelated proofs is needed. -/
theorem permutation_iff :
    (∀ other, data.Perm other → (reports f g data).Perm (reports f g other)) ↔
    ∀ x ∈ data, ∀ y ∈ data, key (f x.1) = key (f y.1) → g x.1 x.2 = g y.1 y.2 := by
  rw [← retains_iff]
  constructor
  · intro independent x hx
    obtain ⟨other,perm,seen⟩ := (possible_iff (data := data) (f := f) (g := g)
      (key (f x.1),g x.1 x.2)).mpr ⟨x,hx,rfl⟩
    exact (independent other perm).mem_iff.mpr seen
  · intro retains other perm
    have agrees := retains_iff.mp retains
    have also := (retains_iff (data := other) (f := f) (g := g)).mpr
      (fun x hx y hy => agrees x (perm.mem_iff.mpr hx) y (perm.mem_iff.mpr hy))
    apply (List.perm_ext_iff_of_nodup (one_per_key f g data).of_map (one_per_key f g other).of_map).mpr
    intro z
    constructor
    · intro seen
      obtain ⟨x,hx,rfl⟩ := (possible_iff z).mp ⟨data,perm.symm,seen⟩
      exact also _ hx
    · intro seen
      obtain ⟨x,hx,rfl⟩ := (possible_iff z).mp ⟨other,perm,seen⟩
      exact retains _ hx

/-- A single presentation suffices to decide the question. A caller
that only needs a proof of each member need not perform this test. -/
def keepsAll [DecidableEq F] (f : Pattern → Pattern) (g : Pattern → E → F)
    (data : List (Pattern × E)) : Bool :=
  let chosen := reports f g data
  data.all fun x => decide ((key (f x.1),g x.1 x.2) ∈ chosen)

theorem keepsAll_iff [DecidableEq F] :
    keepsAll f g data ↔
      ∀ other, data.Perm other → (reports f g data).Perm (reports f g other) := by
  rw [permutation_iff,← retains_iff]
  simp [keepsAll]

#print axioms keepsAll_iff
#print axioms retains_iff
#print axioms permutation_iff

namespace Examples

def a : Pattern := .apply "A" []
def b : Pattern := .apply "B" []

def coalesce (x : Pattern) : Pattern := if x = a then b else x

/-- After A and B have been identified either original witness points
at the same member, but the set no longer needs two citations. -/
theorem one_citation :
    select .hashSet coalesce (fun _ n => n) [(a,7),(b,11)] = [(b,11)] ∧
    select .hashBag coalesce (fun _ n => n) [(a,7),(b,11)] = [(b,7),(b,11)] ∧
    select .vec coalesce (fun _ n => n) [(a,7),(b,11)] = [(b,7),(b,11)] := by
  decide +kernel

/-- An unrelated variable stays free. Only the two bound uses coincide. -/
theorem under_binders :
    (select .hashSet id (fun _ n => n)
      [(.lambda (some "x") (.bvar 0),7), (.lambda (some "y") (.bvar 0),11),
       (.lambda (some "x") (.fvar "y"),13)]).map Prod.snd = [11,13] := by
  decide +kernel

/-- Reordering a set before a later identification can change the
chosen proof. A map on truth values alone cannot determine its identity. -/
theorem order_matters :
    (select .hashSet coalesce (fun _ n => n) [(a,7),(b,11)]).map Prod.snd ≠
    (select .hashSet coalesce (fun _ n => n) [(b,11),(a,7)]).map Prod.snd := by
  decide +kernel

/-- Two answers carry the same result and different occurrence
addresses. Reordering cannot affect the result. It can affect the
answer with its proof. A third, unrelated answer stays distinct. -/
theorem answer_and_address :
    let data : List (Pattern × (ℕ × List ℕ)) :=
      [(a,7,[0]),(b,7,[1]),(.apply "C" [],8,[0])]
    let answer := reports coalesce (fun _ x => x.1) data
    let proof := reports coalesce (fun _ x => x) data
    (∀ other, data.Perm other → answer.Perm (reports coalesce (fun _ x => x.1) other)) ∧
    ¬ (∀ other, data.Perm other → proof.Perm (reports coalesce (fun _ x => x) other)) := by
  dsimp only
  rw [← keepsAll_iff,← keepsAll_iff]
  decide +kernel

#print axioms answer_and_address

#print axioms one_citation
#print axioms under_binders
#print axioms order_matters

end Examples

#print axioms View.slot
#print axioms contents
#print axioms compose
#print axioms universal

end Image
end Mettapedia.GSLT.Compilation.Correctness.MemberPresentations
