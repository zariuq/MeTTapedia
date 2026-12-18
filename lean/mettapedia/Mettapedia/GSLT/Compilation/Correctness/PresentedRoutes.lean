module

public import Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.Logic.Equiv.List

/-!
# Equality of arrows in a presented index category

A diagram may send parallel arrows to identical operations. A proof that the
arrows agree uses the relations of the index category itself. In a presentation
by paths, each proof is a finite list of replacements inside paths. Only
equality of objects, indices and words is used by the verifier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Control.ListedStageRoutes

universe u v

/-- A declared pair of parallel words, including their common endpoints. -/
structure Equation (J : Type u) where
  source : J
  target : J
  left : List Nat
  right : List Nat

/-- The arrows generate the path category before equations are imposed. -/
structure Presentation (J : Type u) [SmallCategory J] where
  arrows : Nat → Option (StageArrow J)
  equations : Nat → Option (Equation J)

abbrev Edit := Nat × List Nat × List Nat

namespace Presentation

variable {J : Type u} [SmallCategory J] [DecidableEq J] (P : Presentation J)

abbrev read (i : J) := readRoute P.arrows i

/-- An ill-typed declaration cannot identify any arrows. -/
def relation : HomRel J :=
  fun i j f g => ∃ n l r, P.equations n = some ⟨i, j, l, r⟩ ∧
    P.read i l = some ⟨j, f⟩ ∧ P.read i r = some ⟨j, g⟩

abbrev project := _root_.CategoryTheory.Quotient.functor P.relation

def pair (i : J) (e : Edit) : Option (List Nat × List Nat) :=
  match P.equations e.1 with
  | none => none
  | some d =>
    let pre := e.2.1
    let post := e.2.2
    if (P.read i pre).map Sigma.fst = some d.source ∧
        (P.read d.source d.left).map Sigma.fst = some d.target ∧
        (P.read d.source d.right).map Sigma.fst = some d.target ∧
        (P.read d.target post).isSome then
      some (pre ++ (d.left ++ post), pre ++ (d.right ++ post))
    else none

def change (i : J) (e : Edit) (w : List Nat) : Option (List Nat) := do
  let (l, r) ← P.pair i e
  if w = l then some r else if w = r then some l else none

def applyEdits (i : J) : List Edit → List Nat → Option (List Nat)
  | [], w => some w
  | e :: es, w => (P.change i e w).bind (applyEdits i es)

theorem change_iff {i : J} {e : Edit} {x y : List Nat} :
    P.change i e x = some y ↔ P.pair i e = some (x, y) ∨ P.pair i e = some (y, x) := by
  unfold change
  cases h : P.pair i e with
  | none => simp
  | some lr =>
    rcases lr with ⟨l,r⟩
    by_cases xl : x = l
    · subst x
      simp only [Option.some.injEq, Prod.mk.injEq]
      grind
    · by_cases xr : x = r
      · subst x
        simp [xl]
        grind
      · simp [xl, xr, Ne.symm xl, Ne.symm xr]

theorem edits_append {i : J} {x y z : List Nat} {s t : List Edit}
    (h : P.applyEdits i s x = some y) (k : P.applyEdits i t y = some z) :
    P.applyEdits i (s ++ t) x = some z := by
  induction s generalizing x with
  | nil => simp only [applyEdits, Option.some.injEq] at h; simpa [h]
  | cons e es ih =>
    obtain ⟨m,hm,hy⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨m,hm,ih hy⟩

theorem edits_reverse {i : J} {x y : List Nat} {s : List Edit}
    (h : P.applyEdits i s x = some y) :
    P.applyEdits i s.reverse y = some x := by
  induction s generalizing x with
  | nil =>
    simp only [applyEdits, Option.some.injEq] at h
    simp [applyEdits, h]
  | cons e es ih =>
    obtain ⟨m,hm,hy⟩ := Option.bind_eq_some_iff.mp h
    rw [List.reverse_cons]
    apply P.edits_append (ih hy)
    exact Option.bind_eq_some_iff.mpr ⟨x, (P.change_iff.mpr (P.change_iff.mp hm).symm), rfl⟩

private theorem decoded {i j : J} {w : List Nat}
    (h : (P.read i w).map Sigma.fst = some j) :
    ∃ f : i ⟶ j, P.read i w = some ⟨j, f⟩ := by
  obtain ⟨⟨k, f⟩,hf,(rfl : k = j)⟩ := Option.map_eq_some_iff.mp h
  exact ⟨f,hf⟩

theorem pair_sound {i : J} {e : Edit} {x y : List Nat} (h : P.pair i e = some (x, y)) :
    ∃ j, ∃ f g : i ⟶ j, P.read i x = some ⟨j, f⟩ ∧ P.read i y = some ⟨j, g⟩ ∧
      HomRel.CompClosure P.relation f g := by
  rcases e with ⟨n,pre,post⟩
  cases decl : P.equations n with
  | none => simp [pair, decl] at h
  | some d =>
    rcases d with ⟨u,v,l,r⟩
    simp only [pair, decl] at h
    split at h
    · rename_i all
      obtain ⟨hp,hl,hr,hs⟩ := all
      obtain ⟨p,hp⟩ := P.decoded hp
      obtain ⟨a,hl⟩ := P.decoded hl
      obtain ⟨b,hr⟩ := P.decoded hr
      obtain ⟨⟨j,s⟩,hs⟩ := Option.isSome_iff_exists.mp hs
      cases h
      exact ⟨j,_,_,readRoute_append hp (readRoute_append hl hs),
        readRoute_append hp (readRoute_append hr hs),
        .intro u v p a b s ⟨n,l,r,decl,hl,hr⟩⟩
    · contradiction


private theorem join_pair {i : J} {e : Edit} {x y : List Nat}
    (h : P.change i e x = some y) :
    ∃ j, ∃ f g : i ⟶ j, P.read i x = some ⟨j, f⟩ ∧ P.read i y = some ⟨j, g⟩ ∧
      P.project.map f = P.project.map g := by
  rcases P.change_iff.mp h with h | h
  · obtain ⟨j,f,g,hf,hg,step⟩ := P.pair_sound h
    exact ⟨j,f,g,hf,hg,(Quotient.functor_homRel_eq_compClosure_eqvGen _ _ _).mpr
      (.rel f g step)⟩
  · obtain ⟨j,g,f,hg,hf,step⟩ := P.pair_sound h
    exact ⟨j,f,g,hf,hg,Eq.symm ((Quotient.functor_homRel_eq_compClosure_eqvGen _ _ _).mpr
      (.rel g f step))⟩

theorem sound {i j : J} {x y : List Nat} {s : List Edit} {f : i ⟶ j}
    (hx : P.read i x = some ⟨j,f⟩) (h : P.applyEdits i s x = some y) :
    ∃ g : i ⟶ j, P.read i y = some ⟨j,g⟩ ∧ P.project.map f = P.project.map g := by
  induction s generalizing x f with
  | nil =>
    simp only [applyEdits, Option.some.injEq] at h
    exact ⟨f,h ▸ hx,rfl⟩
  | cons e es ih =>
    obtain ⟨m,hm,hy⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,a,b,ha,hb,equal⟩ := P.join_pair hm
    cases (Option.some.inj (hx.symm.trans ha))
    obtain ⟨g,hg,h'⟩ := ih hb hy
    exact ⟨g,hg,equal.trans h'⟩

/-- An edge listing presents paths freely if it supplies a unique word
for each arrow before the declared equations are imposed. -/
structure Free : Prop where
  generated : ∀ {i j : J} (f : i ⟶ j), (listed P.arrows).multiplicativeClosure f
  unique : ∀ {i j : J} {f : i ⟶ j} {x y}, P.read i x = some ⟨j,f⟩ →
    P.read i y = some ⟨j,f⟩ → x = y

theorem complete (free : P.Free) {i j : J} {f g : i ⟶ j}
    (h : P.project.map f = P.project.map g) {x y : List Nat}
    (hx : P.read i x = some ⟨j,f⟩) (hy : P.read i y = some ⟨j,g⟩) :
    ∃ s, P.applyEdits i s x = some y := by
  have eq := (Quotient.functor_homRel_eq_compClosure_eqvGen P.relation f g).mp h
  clear h
  induction eq generalizing x y with
  | rel f g step =>
    rcases step with ⟨a,b,p,u,v,q,r⟩
    obtain ⟨n,l,r,d,hl,hr⟩ := r
    obtain ⟨pre,hp⟩ := generated_reads (free.generated p)
    obtain ⟨post,hq⟩ := generated_reads (free.generated q)
    have ex := free.unique hx (readRoute_append hp (readRoute_append hl hq))
    have ey := free.unique hy (readRoute_append hp (readRoute_append hr hq))
    subst x y
    have hs : P.pair i (n,pre,post) = some (pre ++ (l ++ post), pre ++ (r ++ post)) := by
      change P.read _ _ = _ at hp hq
      simp [pair, d, hp, hl, hr, hq]
    refine ⟨[(n,pre,post)], ?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,P.change_iff.mpr (Or.inl hs),rfl⟩
  | refl f =>
    exact ⟨[], by simp [applyEdits,free.unique hx hy]⟩
  | symm _ _ _ ih =>
    obtain ⟨s,h⟩ := ih hy hx
    exact ⟨s.reverse, P.edits_reverse h⟩
  | trans _ m _ _ _ ih ih' =>
    obtain ⟨w,hw⟩ := generated_reads (free.generated m)
    obtain ⟨s,hs⟩ := ih hx hw
    obtain ⟨t,ht⟩ := ih' hw hy
    exact ⟨s ++ t,P.edits_append hs ht⟩

def tryRank (i : J) (x : List Nat) (rank : Nat) : Option (List Nat) :=
  (Encodable.decode rank : Option (List Edit)).bind fun s => P.applyEdits i s x

/-- Positive search at increasing finite ranks is exact. -/
theorem found_iff (free : P.Free) {i j : J} {x y : List Nat} {f g : i ⟶ j}
    (hx : P.read i x = some ⟨j,f⟩) (hy : P.read i y = some ⟨j,g⟩) :
    (∃ n, P.tryRank i x n = some y) ↔ P.project.map f = P.project.map g := by
  constructor
  · rintro ⟨n,hs⟩
    obtain ⟨s,_,hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨a,ha,eq⟩ := P.sound hx hs
    cases (Option.some.inj (hy.symm.trans ha))
    exact eq
  · intro eq
    obtain ⟨s,h⟩ := P.complete free eq hx hy
    exact ⟨Encodable.encode s,by simp [tryRank,h]⟩


end Presentation

/-- Each named generator of a free graph has a single code. -/
abbrev Edge (V : Type u) [Quiver.{u} V] := Σ i j : V, i ⟶ j

namespace Edge

variable {V : Type u} [Quiver.{u} V] [Encodable (Edge V)]

def lift (e : Edge V) : StageArrow (Paths V) :=
  ⟨(Paths.of V).obj e.1,(Paths.of V).obj e.2.1,(Paths.of V).map e.2.2⟩

def listing (V : Type u) [Quiver.{u} V] [Encodable (Edge V)] (n : Nat) :
    Option (StageArrow (Paths V)) :=
  (Encodable.decode₂ (Edge V) n).map lift

def spell {i : V} : {j : V} → Quiver.Path i j → List Nat
  | _, .nil => []
  | _, @Quiver.Path.cons _ _ _ a b p f => spell p ++ [Encodable.encode (⟨a,b,f⟩ : Edge V)]

lemma spell_comp {i j : V} (p : Quiver.Path i j) :
    ∀ {k : V} (q : Quiver.Path j k), spell (p.comp q) = spell p ++ spell q
  | _, .nil => by simp [spell]
  | _, .cons q f => by rw [Quiver.Path.comp_cons,spell,spell_comp p q,spell,List.append_assoc]

lemma spell_lift {i j : V} (f : i ⟶ j) :
    spell f.toPath = [Encodable.encode (⟨i,j,f⟩ : Edge V)] := rfl

variable [DecidableEq (Paths V)]

private theorem spell_read {i j : Paths V} {f : i ⟶ j} {w : List Nat}
    (h : readRoute (listing V) i w = some ⟨j,f⟩) :
    spell (V := V) (i := i) (j := j) f = w := by
  induction w generalizing i with
  | nil =>
    cases (Option.some.inj (show some (⟨i,𝟙 i⟩ : Σ j, i ⟶ j) = some ⟨j,f⟩ from h))
    rfl
  | cons n rest ih =>
    cases dec : Encodable.decode₂ (Edge V) n with
    | none => simp [readRoute,listing,dec] at h
    | some e =>
      obtain ⟨a,b,g⟩ := e
      have en := Encodable.mem_decode₂.mp dec
      by_cases hi : i = (Paths.of V).obj a
      · subst i
        cases tail : readRoute (listing V) ((Paths.of V).obj b) rest with
        | none => simp [readRoute,listing,dec,lift,tail] at h
        | some edge =>
          obtain ⟨j',q⟩ := edge
          have same : (⟨j',(Paths.of V).map g ≫ q⟩ :
                Σ k, (Paths.of V).obj a ⟶ k) = ⟨j,f⟩ :=
            Option.some.inj (by simpa only [readRoute,listing,dec, Option.map_some,lift,
              tail, ↓reduceDIte, eqToHom_refl, Category.id_comp] using h)
          cases same
          change spell (V := V) (i := a) (j := j) (g.toPath.comp q) = _
          have left : spell g.toPath = [n] := by rw [spell_lift,en]
          exact (spell_comp (k := j) g.toPath q).trans (congrArg₂ List.append left (ih tail))
      · simp only [readRoute,listing,dec,Option.map_some,lift,hi,↓reduceDIte] at h
        contradiction

theorem free (equations : Nat → Option (Equation (Paths V))) :
    (Presentation.mk (listing V) equations).Free where
  generated := by
    intro i j f
    apply Paths.induction (fun {a b} h => (listed (listing V)).multiplicativeClosure h) _ _ f
    · exact .id _
    · intro a b c p q ih
      apply MorphismProperty.multiplicativeClosure.comp_of p ((Paths.of V).map q) ih
      exact ⟨Encodable.encode (⟨b,c,q⟩ : Edge V), by simp [listing, lift]⟩
  unique hx hy := (spell_read hx).symm.trans (spell_read hy)

end Edge

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
