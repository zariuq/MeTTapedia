module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionReindexing

/-!
# Descent of matches through changes of collection shape

A supplied collection value can occur again as a pattern. Its match
pairs each occurrence of that pattern with a subject occurrence and
a proof of the match below it. A member can contribute no positions,
one position or many. After flattening, a set can identify contributions.

The question is whether one receiving match keeps all the given
pairings and their descendant proofs. When an interpretation offers
several images of a child proof, all uses at a shared slot must
have a common choice. Offers at different slots are independent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Descent

/-- Each pattern slot selects one subject slot and supplies the
matching evidence below it. The evidence can be a whole subtree. -/
@[ext] structure Matching (A B E : Type) where
  position : A ≃ B
  child : A → E

variable {A B C D I J E : Type} {p : A → I} {q : B → J} {a : Matching A B E}
  {b : Matching I J E} {c : Matching C D E}

namespace Matching

def report (a : Matching A B E) (q : B → J) (i : A) := (q (a.position i), a.child i)

/-- An interpretation can offer several images of each child proof.
The target stores a single proof at each of its slots. -/
def Transfers {F : Type} (a : Matching A B E) (p : A → I) (q : B → J)
    (f : A → E → F → Prop) (mid : Matching I J F) : Prop :=
  ∀ x, mid.position (p x) = q (a.position x) ∧ f x (a.child x) (mid.child (p x))

/-- Both the address and its evidence must descend. -/
def Carries (a : Matching A B E) (p : A → I) (q : B → J) (b : Matching I J E) : Prop :=
  a.Transfers p q (fun _ x y => y = x) b

/-- Equal pattern slots must agree on their reports. Distinct slots
must not compete for one position of the receiving subject. -/
structure Compatible (a : Matching A B E) (p : A → I) (q : B → J) : Prop where
  slots : ∀ i j, p i = p j ↔ q (a.position i) = q (a.position j)
  children : ∀ i j, p i = p j → a.child i = a.child j

theorem Carries.compatible (sent : a.Carries p q b) : a.Compatible p q := by
  constructor
  · intro i j
    rw [← (sent i).1,← (sent j).1,b.position.injective.eq_iff]
  · intro i j h
    rw [← (sent i).2,← (sent j).2,h]

theorem Carries.unique {d : Matching I J E} (s : Function.Surjective p)
    (left : a.Carries p q b) (right : a.Carries p q d) : b = d := by
  apply Matching.ext
  · ext i
    obtain ⟨j,rfl⟩ := s i
    exact (left j).1.trans (right j).1.symm
  · funext i
    obtain ⟨j,rfl⟩ := s i
    exact (left j).2.trans (right j).2.symm

theorem Carries.comp {u : I → C} {v : J → D}
    (first : a.Carries p q b) (second : b.Carries u v c) :
    a.Carries (u ∘ p) (v ∘ q) c :=
  fun i => ⟨(second (p i)).1.trans (congrArg v (first i).1),
            (second (p i)).2.trans (first i).2⟩

/-- The projections cover precisely the surviving contributions.
No choice of representatives remains observable when the two conditions hold. -/
theorem descent_iff (left : Function.Surjective p) (right : Function.Surjective q) :
    (∃! b, a.Carries p q b) ↔ a.Compatible p q := by
  constructor
  · rintro ⟨_,h,_⟩
    exact h.compatible
  · intro ok
    obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp left
    let dest := fun i => q (a.position (s i))
    have value (i : A) : dest (p i) = q (a.position i) :=
      (ok.slots _ _).mp (hs (p i))
    have bij : Function.Bijective dest := by
      constructor
      · intro i j same
        exact (hs i).symm.trans (((ok.slots _ _).mpr same).trans (hs j))
      · intro j
        obtain ⟨y,rfl⟩ := right j
        obtain ⟨x,rfl⟩ := a.position.surjective y
        exact ⟨p x,value x⟩
    let out : Matching I J E := ⟨Equiv.ofBijective dest bij, a.child ∘ s⟩
    have sent : a.Carries p q out :=
      fun i => ⟨value i,ok.children _ _ (hs (p i))⟩
    exact ⟨out,sent,fun _ other => other.unique left sent⟩

#print axioms descent_iff

/-- Splice a child alignment into the parent. An empty fibre
removes its member. A singleton fibre carries a whole member. A
larger fibre reindexes the selected children by their own matching. -/
def splice {P : A → Type} {Q : B → Type} (parent : A ≃ B)
    (parts : (i : A) → Matching (P i) (Q (parent i)) E) :
    Matching (Sigma P) (Sigma Q) E where
  position := Equiv.sigmaCongr parent (fun i => (parts i).position)
  child i := (parts i.1).child i.2

theorem splice_iff {P : A → Type} {Q : B → Type} (parent : A ≃ B)
    (parts : (i : A) → Matching (P i) (Q (parent i)) E)
    (u : Sigma P → I) (v : Sigma Q → J) :
    (splice parent parts).Carries u v b ↔
      ∀ i k, b.position (u ⟨i,k⟩) = v ⟨parent i,(parts i).position k⟩ ∧
        b.child (u ⟨i,k⟩) = (parts i).child k := by
  constructor
  · exact fun h i k => h ⟨i,k⟩
  · rintro h ⟨i,k⟩
    exact h i k

variable {F G : Type} {mid : Matching I J F} {last : Matching C D G}
  {u : I → C} {v : J → D} {f : A → E → F → Prop} {g : I → F → G → Prop}

theorem Transfers.comp (first : a.Transfers p q f mid) (second : mid.Transfers u v g last) :
    a.Transfers (u ∘ p) (v ∘ q)
      (fun x e z => ∃ y, f x e y ∧ g (p x) y z) last :=
  fun x => ⟨(second (p x)).1.trans (congrArg v (first x).1),
            mid.child (p x), (first x).2, (second (p x)).2⟩

/-- Per-source relational composition can select inconsistent intermediate
proofs. Factorization requires a simultaneous choice per intermediate slot.
No uniqueness of the child interpretations is assumed. -/
theorem factor_iff (hp : Function.Surjective p) (hq : Function.Surjective q) :
    (∃ mid, a.Transfers p q f mid ∧ mid.Transfers u v g last) ↔
    (∀ x y, p x = p y ↔ q (a.position x) = q (a.position y)) ∧
    (∀ x, last.position (u (p x)) = v (q (a.position x))) ∧
    (∀ i, ∃ t, g i t (last.child (u i)) ∧ ∀ x, p x = i → f x (a.child x) t) := by
  constructor
  · rintro ⟨m,left,right⟩
    refine ⟨?_,fun x => (left.comp right x).1,fun i => ⟨m.child i,(right i).2,?_⟩⟩
    · intro x y
      rw [← (left x).1,← (left y).1,m.position.injective.eq_iff]
    · rintro x rfl
      exact (left x).2
  · rintro ⟨slots,arrive,joint⟩
    choose t good choices using joint
    let decorated : Matching A B F := ⟨a.position, t ∘ p⟩
    have fits : decorated.Compatible p q :=
      ⟨slots,fun x y eq => congrArg t eq⟩
    obtain ⟨m,sent,_⟩ := (descent_iff hp hq).mpr fits
    refine ⟨m,fun x => ⟨(sent x).1,?_⟩,?_⟩
    · rw [(sent x).2]
      exact choices _ x rfl
    · intro i
      obtain ⟨x,rfl⟩ := hp i
      rw [(sent x).1,(sent x).2]
      exact ⟨arrive x,good (p x)⟩

#print axioms factor_iff

section Finite

variable [DecidableEq I] [DecidableEq F] {xs : List A} {offers : A → E → List F}
  {accept : I → F → G → Bool}

/-- Start with one incoming list and intersect with the constraints.
Only members of one list need to be tried. -/
def choices (xs : List A) (p : A → I) (offer : A → List F) (i : I) (ok : F → Bool) : List F :=
  match xs.find? (fun x => decide (p x = i)) with
  | none => []
  | some first => (offer first).filter fun t =>
      ok t && xs.all (fun x => decide (p x = i → t ∈ offer x))

theorem mem_choices {i : I} {t : F} {ok : F → Bool} {offer : A → List F}
    (all : ∀ x, x ∈ xs) (hp : Function.Surjective p) :
    t ∈ choices xs p offer i ok ↔ ok t ∧ ∀ x, p x = i → t ∈ offer x := by
  obtain ⟨x,eq⟩ := hp i
  have found : (xs.find? (fun z => decide (p z = i))).isSome = true :=
    List.find?_isSome.mpr ⟨x,all x,decide_eq_true eq⟩
  obtain ⟨y,h⟩ := Option.isSome_iff_exists.mp found
  have chosen := List.find?_some h
  have hy : p y = i := of_decide_eq_true chosen
  simp only [choices,h,List.mem_filter,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨_,a,b⟩ => ⟨a,fun z => b z (all z)⟩,
         fun ⟨a,b⟩ => ⟨b y hy,a,fun z _ => b z⟩⟩

variable [DecidableEq J] [DecidableEq D]

/-- Decide whether the given target proof can travel through a sharing
stage. This checks each intermediate slot independently, without
enumerating all combinations of its children's possible images. -/
def factors (xs : List A) (a : Matching A B E) (p : A → I) (q : B → J)
    (offers : A → E → List F) (u : I → C) (v : J → D)
    (accept : I → F → G → Bool) (last : Matching C D G) : Bool :=
  xs.all (fun x => xs.all fun y => decide (p x = p y ↔ q (a.position x) = q (a.position y))) &&
  xs.all (fun x => decide (last.position (u (p x)) = v (q (a.position x)))) &&
  (xs.map p).eraseDups.all fun i =>
    !(choices xs p (fun x => offers x (a.child x)) i (fun t => accept i t (last.child (u i)))).isEmpty

theorem factors_iff (all : ∀ x, x ∈ xs) (hp : Function.Surjective p) (hq : Function.Surjective q) :
    factors xs a p q offers u v accept last ↔
      ∃ mid, a.Transfers p q (fun x e t => t ∈ offers x e) mid ∧
        mid.Transfers u v (fun i t z => accept i t z) last := by
  rw [factor_iff hp hq]
  simp only [factors,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_eraseDups,
    Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,mem_choices all hp]
  constructor
  · rintro ⟨⟨shape,goal⟩,joint⟩
    refine ⟨fun x y => shape x (all x) y (all y),fun x => goal x (all x),fun i => joint i ?_⟩
    obtain ⟨x,rfl⟩ := hp i
    exact List.mem_map_of_mem (all x)
  · rintro ⟨shape,goal,joint⟩
    exact ⟨⟨fun x _ y _ => shape x y,fun x _ => goal x⟩,fun i _ => joint i⟩

#print axioms factors_iff

end Finite

end Matching

namespace Intermediate

def source : Matching (Fin 3) (Fin 3) (Fin 3) := ⟨Equiv.refl _,id⟩
def collapse (_ : Fin 3) : Fin 1 := 0
def target : Matching (Fin 1) (Fin 1) Word := ⟨Equiv.refl _,fun _ => []⟩

/-- Each child permits two of three point selections. The final
observation forgets the selection when the selected field disappears. -/
def allow (relax : Bool) (_ : Fin 3) (x : Fin 3) : List Word :=
  [[0],[1],[2]].filter fun w => w != [x.val] || (relax && w == [2])

def erase (_ : Fin 1) (t z : Word) : Bool := t.length == 1 && z == []

theorem overlap :
    let common := fun xs => Matching.choices xs collapse (fun i => allow false i i)
      0 (fun t => erase 0 t [])
    common [0,1] = [[2]] ∧ common [0,2] = [[1]] ∧ common [1,2] = [[0]] ∧
    common [0,1,2] = [] ∧
    Matching.factors [0,1,2] source collapse collapse (allow true) id id erase target = true := by
  decide +kernel

/-- Combining the relations separately for each source admits an
image that cannot pass through any shared intermediate match. -/
theorem obstruction :
    let R := fun x e t => t ∈ allow false x e
    let S := fun i t z => erase i t z = true
    source.Transfers collapse collapse
      (fun x e z => ∃ t, R x e t ∧ S (collapse x) t z) target ∧
    ¬ ∃ m, source.Transfers collapse collapse R m ∧ m.Transfers id id S target := by
  dsimp only
  constructor
  · intro x
    refine ⟨rfl, if x = 0 then [1] else [0], ?_⟩
    revert x
    decide +kernel
  · have full : ∀ i : Fin 3, i ∈ ([0,1,2] : List (Fin 3)) := by decide +kernel
    have onto : Function.Surjective collapse := fun i => ⟨0,Subsingleton.elim _ _⟩
    rw [← Matching.factors_iff full onto onto]
    decide +kernel

#print axioms overlap
#print axioms obstruction

end Intermediate

namespace Rows

abbrev Row (X : Type) := ℕ × X

variable {X : Type} {xs ys : List (Row X)}

/-- Read sorted contributions from the right. A repeated rank owes
exactly the same receiving slot and the same descendant evidence. -/
def add [DecidableEq X] (entry : Row X) : List (Row X) → Option (List (Row X))
  | [] => some [entry]
  | y :: ys =>
    if entry.1 = y.1 then
      if entry.2 = y.2 then some (y :: ys) else none
    else some (entry :: y :: ys)

def merge [DecidableEq X] : List (Row X) → Option (List (Row X))
  | [] => some []
  | x :: tail => (merge tail).bind (add x)

theorem contents [DecidableEq X] (ok : merge xs = some ys) (z : Row X) :
    z ∈ ys ↔ z ∈ xs := by
  induction xs generalizing ys with
  | nil => simp [merge] at ok; simp [ok]
  | cons x xs ih =>
    rw [merge,Option.bind_eq_some_iff] at ok
    obtain ⟨mid,hm,addFirst⟩ := ok
    rw [List.mem_cons,← ih hm]
    cases mid with
    | nil => simp [add] at addFirst; simp [← addFirst]
    | cons h t =>
      by_cases same : x.1 = h.1
      · have val : x.2 = h.2 := by
          by_contra ne
          simp [add,same,ne] at addFirst
        have eq := Prod.ext same val
        simp [add,same,val] at addFirst
        simp [← addFirst,eq]
      · simp [add,same] at addFirst
        simp [← addFirst]

theorem increasing [DecidableEq X] (order : (xs.map Prod.fst).Pairwise (· ≤ ·))
    (ok : merge xs = some ys) : (ys.map Prod.fst).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => simp [merge] at ok; simp [ok]
  | cons x xs ih =>
    rw [merge,Option.bind_eq_some_iff] at ok
    obtain ⟨mid,hm,addFirst⟩ := ok
    obtain ⟨earlier,rest⟩ := List.pairwise_cons.mp order
    have sorted := ih rest hm
    cases mid with
    | nil => simp [add] at addFirst; simp [← addFirst]
    | cons y ys =>
      by_cases same : x.1 = y.1
      · simp [add,same] at addFirst
        exact addFirst.2 ▸ sorted
      · have lt := lt_of_le_of_ne (earlier y.1
          (List.mem_map_of_mem ((contents hm y).mp List.mem_cons_self))) same
        simp [add,same] at addFirst
        rw [← addFirst,List.map_cons]
        refine List.pairwise_cons.mpr ⟨?_,sorted⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · exact lt
        · exact lt.trans ((List.pairwise_cons.mp sorted).1 _ h)

theorem defined [DecidableEq X]
    (agrees : ∀ a ∈ xs, ∀ b ∈ xs, a.1 = b.1 → a.2 = b.2) : ∃ ys, merge xs = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,hy⟩ := ih (fun a ha b hb =>
      agrees a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    rw [merge,hy,Option.bind_some]
    cases ys with
    | nil => exact ⟨[x],rfl⟩
    | cons y ys =>
      by_cases e : x.1 = y.1
      · have same := agrees _ List.mem_cons_self _
          (List.mem_cons_of_mem _ ((contents hy y).mp List.mem_cons_self)) e
        exact ⟨y :: ys,by simp [add,e,same]⟩
      · exact ⟨x :: y :: ys,by simp [add,e]⟩

variable {n m : ℕ}

theorem ranks [DecidableEq X] (order : (xs.map Prod.fst).Pairwise (· ≤ ·))
    (dense : ∀ i, i ∈ xs.map Prod.fst ↔ i < n) (ok : merge xs = some ys) :
    ys.map Prod.fst = List.range n := by
  have asc := increasing order ok
  have keys : (ys.map Prod.fst).toFinset = Finset.range n := by
    ext i
    rw [List.mem_toFinset, Finset.mem_range,← dense]
    simp only [List.mem_map,contents ok]
  rw [← Finset.sort_range n,← keys]
  exact ((List.toFinset_sort _ (asc.imp fun h => ne_of_lt h)).mpr (asc.imp le_of_lt)).symm

theorem member_iff (keys : ys.map Prod.fst = List.range n) (i : ℕ) (v : X) :
    (i,v) ∈ ys ↔ (ys.map Prod.snd)[i]? = some v := by
  have atSlot (j : ℕ) (hj : j < ys.length) : ys[j].1 = j := by
    have pos : j < (ys.map Prod.fst).length := by simpa using hj
    have left := congrArg (fun l : List ℕ => l[j]?) keys
    rw [List.getElem?_eq_getElem pos,List.getElem_map,List.getElem?_eq_getElem
      (show j < (List.range n).length by rw [← keys];exact pos),List.getElem_range] at left
    exact Option.some.inj left
  rw [List.getElem?_map]
  constructor
  · intro mem
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
    have eq : i = j := (congrArg Prod.fst e).symm.trans (atSlot j hj)
    subst i
    rw [List.getElem?_eq_getElem hj,e]
    rfl
  · intro h
    obtain ⟨entry,atIndex,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
    exact List.mem_iff_getElem.mpr ⟨i,hi,Prod.ext (atSlot _ _) rfl⟩

abbrev Link (E : Type) := ℕ × E

/-- After merging, every receiving slot must be selected once. -/
def run [DecidableEq E] (m : ℕ) (input : List (Row (Link E))) : Option (List (Link E)) := do
  let entries ← merge input
  let out := entries.map Prod.snd
  if (out.map Prod.fst).Perm (List.range m) then some out else none

/-- Specification in terms of every unmerged source contribution.
The proof stored with a target position is part of the comparison. -/
structure Realizes (input : List (Row (Link E))) (n m : ℕ) (out : List (Link E)) : Prop where
  size : out.length = n
  uses : (out.map Prod.fst).Perm (List.range m)
  keeps : ∀ entry ∈ input, out[entry.1]? = some entry.2

variable {input : List (Row (Link E))} {out : List (Link E)}

theorem run_iff [DecidableEq E] (order : (input.map Prod.fst).Pairwise (· ≤ ·))
    (dense : ∀ i, i ∈ input.map Prod.fst ↔ i < n) :
    run m input = some out ↔ Realizes input n m out := by
  constructor
  · intro done
    unfold run at done
    obtain ⟨mid,hm,hit⟩ := Option.bind_eq_some_iff.mp done
    dsimp only at hit
    split at hit
    · rename_i valid
      obtain rfl := Option.some.inj hit
      have keys := ranks order dense hm
      refine ⟨by simpa using congrArg List.length keys,valid,?_⟩
      rintro ⟨i,u⟩ h
      exact (member_iff keys i u).mp ((contents hm _).mpr h)
    · contradiction
  · intro valid
    obtain ⟨mid,hm⟩ := defined (xs := input) (by
      intro a ha b hb eq
      have first := valid.keeps a ha
      rw [eq,valid.keeps b hb] at first
      exact (Option.some.inj first).symm)
    have keys := ranks order dense hm
    have same : mid.map Prod.snd = out := by
      apply List.ext_getElem
      · simpa [valid.size] using congrArg List.length keys
      · intro i hi hj
        have atRow := (member_iff keys i _).mpr (List.getElem?_eq_getElem hi)
        have actual := valid.keeps _ ((contents hm _).mp atRow)
        exact (Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans actual)).symm
    simp [run,hm,same,valid.uses,-List.map_map]

#print axioms run_iff

theorem Realizes.same (h : Realizes input n m out) {i j : ℕ} {u v : Link E}
    (l : (i,u) ∈ input) (r : (j,v) ∈ input) :
    (i = j ↔ u.1 = v.1) ∧ (i = j → u.2 = v.2) := by
  have one : out[i]? = some u := h.keeps _ l
  have two : out[j]? = some v := h.keeps _ r
  have eq (e : i = j) : u = v := Option.some.inj (one.symm.trans (e ▸ two))
  refine ⟨⟨fun e => congrArg Prod.fst (eq e),?_⟩,fun e => congrArg Prod.snd (eq e)⟩
  intro same
  have nd := h.uses.nodup_iff.mpr List.nodup_range
  have a : (out.map Prod.fst)[i]? = some u.1 := by rw [List.getElem?_map, one]; rfl
  have b : (out.map Prod.fst)[j]? = some v.1 := by rw [List.getElem?_map, two]; rfl
  obtain ⟨hi,left⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,right⟩ := List.getElem?_eq_some_iff.mp b
  exact nd.getElem_inj_iff.mp (left.trans (same.trans right.symm))

def rows (a : Matching A B E) (p : A → Fin n) (q : B → Fin m) (enum : List A) :
    List (Row (Link E)) :=
  enum.map fun i => ((p i).val,(q (a.position i)).val,a.child i)

def reading (b : Matching (Fin n) (Fin m) E) : List (Link E) :=
  List.ofFn fun i => ((b.position i).val,b.child i)

theorem reading_slots (b : Matching (Fin n) (Fin m) E) :
    ((reading b).map Prod.fst).Perm (List.range m) := by
  let f : Fin n → ℕ := fun i => (b.position i).val
  have inj : Function.Injective f := fun _ _ e => b.position.injective (Fin.ext e)
  rw [reading,List.ofFn_eq_map,List.map_map]
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map inj) List.nodup_range).mpr
  intro i
  rw [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (b.position j).isLt
  · intro hi
    obtain ⟨u,h⟩ := b.position.surjective ⟨i,hi⟩
    exact ⟨u,List.mem_finRange u,congrArg Fin.val h⟩

variable {u : A → Fin n} {v : B → Fin m} {enum : List A}

theorem ranks_cover (all : ∀ i, i ∈ enum) (hp : Function.Surjective u) (k : ℕ) :
    k ∈ (rows a u v enum).map Prod.fst ↔ k < n := by
  simp only [rows,List.map_map,Function.comp_def,List.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (u i).isLt
  · intro h
    obtain ⟨i,e⟩ := hp ⟨k,h⟩
    exact ⟨i,all i,congrArg Fin.val e⟩

theorem declared_iff [DecidableEq E] (all : ∀ i, i ∈ enum) (hp : Function.Surjective u)
    (order : (enum.map fun i => (u i).val).Pairwise (· ≤ ·))
    (target : Matching (Fin n) (Fin m) E) :
    run m (rows a u v enum) = some (reading target) ↔ a.Carries u v target := by
  rw [run_iff (by simpa [rows,Function.comp_def] using order) (ranks_cover all hp)]
  constructor
  · intro spec i
    have e := spec.keeps _ (List.mem_map_of_mem (all i))
    simpa [reading,(u i).isLt,Fin.ext_iff] using e
  · intro maps
    refine ⟨by simp [reading],reading_slots target,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simp [reading,(u i).isLt,(maps i).1,(maps i).2]

theorem succeeds_iff [DecidableEq E] (all : ∀ i, i ∈ enum)
    (hp : Function.Surjective u) (hq : Function.Surjective v)
    (order : (enum.map fun i => (u i).val).Pairwise (· ≤ ·)) :
    (∃ result, run m (rows a u v enum) = some result) ↔ a.Compatible u v := by
  constructor
  · rintro ⟨result,ok⟩
    have spec := (run_iff (by simpa [rows,Function.comp_def] using order)
      (ranks_cover all hp)).mp ok
    have seen (i : A) : ((u i).val,(v (a.position i)).val,a.child i) ∈ rows a u v enum :=
      List.mem_map_of_mem (all i)
    constructor
    · intro i j
      simpa [Fin.ext_iff] using (spec.same (seen i) (seen j)).1
    · intro i j eq
      exact (spec.same (seen i) (seen j)).2 (congrArg Fin.val eq)
  · intro agrees
    obtain ⟨target,kept,_⟩ := (Matching.descent_iff hp hq).mpr agrees
    exact ⟨_,(declared_iff all hp order target).mpr kept⟩

#print axioms declared_iff
#print axioms succeeds_iff

/-- The receiving table names exactly the required position and
descendant at every spliced input. In particular, changing a child
permutation within an absorbed bag can change the outer address. -/
theorem spliced_iff [DecidableEq E] {P : A → Type} {Q : B → Type}
    (parent : A ≃ B) (parts : (i : A) → Matching (P i) (Q (parent i)) E)
    {left : Sigma P → Fin n} {right : Sigma Q → Fin m} {inputs : List (Sigma P)}
    (all : ∀ i, i ∈ inputs) (surj : Function.Surjective left)
    (sorted : (inputs.map fun i => (left i).val).Pairwise (· ≤ ·))
    (target : Matching (Fin n) (Fin m) E) :
    run m (rows (Matching.splice parent parts) left right inputs) = some (reading target) ↔
      ∀ i k, target.position (left ⟨i,k⟩) = right ⟨parent i,(parts i).position k⟩ ∧
        target.child (left ⟨i,k⟩) = (parts i).child k := by
  rw [declared_iff all surj sorted,Matching.splice_iff]

#print axioms spliced_iff

open Reindex

/-- Emit the local word in the modes of the receiving declaration.
A separately reindexed child word belongs to its edge. -/
def word (share : Bool) (fs : List Field) (out : List (Link E)) : Word :=
  let keys := out.map Prod.fst
  write Placement.identity share true (List.range keys.length) fs
    (visits (Finset.range keys.length) keys)

theorem replay [DecidableEq E] (order : (input.map Prod.fst).Pairwise (· ≤ ·))
    (dense : ∀ i, i ∈ input.map Prod.fst ↔ i < n) (ok : run m input = some out)
    (share : Bool) (fs : List Field) (arity : fs.length = n) :
    (align (kind share) true fs (Finset.range m)).finish (word share fs out) =
      some (visits (Finset.range m) (out.map Prod.fst)) := by
  have valid := (run_iff order dense).mp ok
  have size := valid.uses.length_eq
  have len : fs.length = (List.range m).length := by rw [← size,List.length_map,valid.size,arity]
  have ord : Order Placement.identity (List.range m).toFinset (List.range m) := by
    refine ⟨rfl,?_⟩
    simpa [Placement.identity] using
      (List.pairwise_lt_range (n := m)).imp (fun h => le_of_lt h)
  have read := reordered List.nodup_range valid.uses.symm ord rfl
    (fun _ _ _ _ e => e) share len
  have length : (out.map Prod.fst).length = m := by rw [size,List.length_range]
  have domain : (List.range m).toFinset = Finset.range m := by ext; simp
  simpa [word,Placement.pool,Placement.identity,length,domain] using read

#print axioms replay

end Rows

namespace Supplied

open Reindex

/-- Reclassify the value of one supplied field after taking images of
its selected positions. Only a singleton can use the member menu. -/
def mode (role : ℕ → Field) (a : Split) :=
  match positions a.picked with
  | [i] => role i
  | _ => Field.group

theorem admissible {s : Bool} {p : Pool} {a : Split} (role : ℕ → Field) (ok : a.covers s p) :
    (field (kind s) p (mode role a)).admits a := by
  refine (field_iff ..).mpr ⟨by cases s <;> exact ok,?_⟩
  intro single
  unfold mode at single
  split at single
  · rename_i i h
    simpa [positions] using congrArg List.length h
  · contradiction

/-- First move the entire selected group and its remainder. The menu
is determined only after unit removal, duplication and identification. -/
theorem projected {s : Bool} {p w : Pool} {a : Split} {origin : ℕ → ℕ}
    {m : Placement} {xs : List ℕ} (plain : m.extra = ∅)
    (fit : m.Fits (kind s) false (Contributions.over w origin p))
    (order : Order m (Contributions.over w origin p) xs)
    (role : ℕ → Field) (source : a.covers s p) :
    let dst := m.move (Contributions.expand w origin a)
    let slots := xs.map fun i => (m.position i, a.action (origin i))
    let tag := mode role dst
    (field (kind s) (m.pool (Contributions.over w origin p)) tag).finish
      (emit s tag ((merge slots).map Prod.snd)) = some dst := by
  intro dst slots tag
  have expanded := Contributions.covers w origin source
  have old : (allGroups (kind s) (Contributions.over w origin p)).admits
      (Contributions.expand w origin a) := by cases s <;> exact expanded
  have legal := admissible role (cover (fit.groups old))
  have eq : slots = rows m xs (Contributions.expand w origin a) := by
    refine List.map_congr_left ?_
    intro i hi
    have mem : i ∈ Contributions.over w origin p := by
      rw [← order.live]; exact List.mem_toFinset.mpr hi
    simp only [Contributions.action _ (Finset.mem_filter.mp mem).1]
  rw [eq,mask_correct order expanded plain,emit_correct _ _ legal,Search.finish_iff]
  exact ⟨legal,rfl⟩

#print axioms projected

/-- Reusing the source mode can make a different split replay. On a
singleton set, consuming the whole group writes 1. In member mode
that same digit instead retains the selected element. -/
theorem one_slot :
    let take : Split := ⟨{0},∅⟩
    let keep : Split := ⟨{0},{0}⟩
    let group := field .hashSet {0} .group
    let member := field .hashSet {0} .member
    group.path take = [1] ∧ member.path take = [0] ∧
    member.finish (group.path take) = some keep ∧ keep.rest ≠ take.rest := by
  dsimp only
  rw [Search.finish_iff]
  simp [field,allGroups,groups,Search.listed,Search.index,positions,singles,points,Split.action]

#print axioms one_slot

end Supplied

namespace Examples

def pair (x y : Word) : Matching Bool Bool Word where
  position := Equiv.refl Bool
  child b := if b then y else x

/-- Two different source members have the same image. Exactly the
pairs with agreeing inner choices supply one receiving match. -/
theorem agreement_iff (x y : Word) :
    let one : Bool → Fin 1 := fun _ => 0
    (∃ o, Rows.run 1 (Rows.rows (pair x y) one one [false,true]) = some o) ↔ x = y := by
  intro one
  have covers : Function.Surjective one := fun i => ⟨false,Subsingleton.elim _ _⟩
  have all (i : Bool) : i ∈ [false,true] := by cases i <;> simp
  rw [Rows.succeeds_iff all covers covers (by decide)]
  constructor
  · intro ok
    exact ok.children false true rfl
  · rintro rfl
    exact ⟨fun _ _ => Iff.rfl,fun _ _ _ => by simp [pair]⟩

/-- Surplus copies cannot justify an inconsistent report. A
collision of distinct ranks is a second, independent obstruction. -/
theorem controls :
    Rows.run 1 [(0,0,[1,0]),(0,0,[1,0])] = some [(0,[1,0])] ∧
    Rows.run 1 [(0,0,[1,0]),(0,0,[0,0])] = none ∧
    Rows.run 2 [(0,1,[1,0]),(1,1,[1,0])] = none ∧
    Rows.run 2 [(0,1,[1,0]),(1,0,[0,0])] = some [(1,[1,0]),(0,[0,0])] := by
  decide +kernel

#print axioms agreement_iff
#print axioms controls

end Examples

end Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Descent
