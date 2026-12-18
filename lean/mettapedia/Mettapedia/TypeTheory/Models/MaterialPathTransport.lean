module

public import Mettapedia.TypeTheory.Models.MaterialPathInduction
public import Mettapedia.Logic.HOL.Embedding.ZFSetIdentityTransport

/-!
# When a material J determines coherent transport

Use the groupoid of types and bijections for the fibres. There is
one comparison arrow for each ordered pair of based points. It is
not an assertion that the underlying path sets are singletons.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame

open _root_.CategoryTheory
open Mettapedia.Logic.HOL.Embedding
open ZFSetDependentProducts ZFSetTraceProducts ZFSetIdentityTransport
open Mettapedia.TypeTheory.GroupoidIdentityElimination

universe u

variable (f : MaterialPathInduction.Frame.{u})

abbrev Point := Σ y : Elements f.space, Elements (f.path y.1)

def origin : f.Point := ⟨f.start,f.base⟩

noncomputable def value (p : ZFSet.{u}) (z : f.Point) := fibre p z.1.1 z.2.1

noncomputable abbrev Carrier (p : ZFSet.{u}) (z : f.Point) := point (f.value p z)

/-- The comparison data are independent of any proposed eliminator. -/
structure Transport (p : ZFSet.{u}) where
  move : ∀ i j : f.Point, f.Carrier p i ⟶ f.Carrier p j
  identity : ∀ i, move i i = 𝟙 _
  compose : ∀ i j k, move i j ≫ move j k = move i k

variable {f} {p M j : ZFSet.{u}}

theorem Transport.ext {T S : f.Transport p} (equal : ∀ x y, T.move x y = S.move x y) :
    T = S := by
  cases T
  cases S
  congr
  funext x y
  exact equal x y

noncomputable def routes (t : ∀ i, f.Carrier p f.origin ⟶ f.Carrier p i) :
    f.Transport p where
  move i j := inv (t i) ≫ t j
  identity i := by simp
  compose i j k := by simp

theorem Transport.look_back (T : f.Transport p) (x y : f.Point) :
    T.move x y = inv (T.move f.origin x) ≫ T.move f.origin y := by
  rw [← T.compose f.origin x y]
  simp

theorem Transport.based_ext {T S : f.Transport p}
    (same : ∀ x, T.move f.origin x = S.move f.origin x) : T = S := by
  apply Transport.ext
  intro x y
  rw [T.look_back,S.look_back,same,same]

noncomputable def along (typed : j ∈ f.operators M) (hp : p ∈ M) (z : f.Point)
    (d : Elements (f.method p)) : Elements (f.value p z) :=
  ⟨act j p d.1 z.1.1 z.2.1,f.in_fibre typed hp d.2 z.1.2 z.2.2⟩

theorem at_origin (beta : f.Admits M j) (hp : p ∈ M) (d : Elements (f.method p)) :
    along beta.1 hp f.origin d = d :=
  Subtype.ext (beta.2 p hp d.1 d.2)

def Explains (typed : j ∈ f.operators M) (hp : p ∈ M) (T : f.Transport p) :=
  ∀ (z : f.Point) (d : Elements (f.method p)),
    basedJ target (origin := f.Carrier p f.origin) d (T.move f.origin z) = along typed hp z d

theorem Explains.unique {typed : j ∈ f.operators M} {hp : p ∈ M}
    {T S : f.Transport p} (h : Explains typed hp T) (k : Explains typed hp S) : T = S := by
  apply Transport.based_ext
  intro z
  apply Core.hom_ext
  apply ConcreteCategory.hom_ext
  intro d
  exact (h z d).trans (k z d).symm

theorem Explains.bijection {typed : j ∈ f.operators M} {hp : p ∈ M}
    {T : f.Transport p} (h : Explains typed hp T) (z : f.Point) :
    Function.Bijective (along typed hp z) := by
  have eq : along typed hp z = (T.move f.origin z).iso.toEquiv := by
    funext d
    exact (h z d).symm
  rw [eq]
  exact (T.move f.origin z).iso.toEquiv.bijective

/-- All the changes of fibre, not just moves out of the base point,
are forced by this particular operation if they exist. -/
theorem explains_iff (beta : f.Admits M j) (hp : p ∈ M) :
    (∃! T : f.Transport p, Explains beta.1 hp T) ↔
      ∀ z, Function.Bijective (along beta.1 hp z) := by
  refine ⟨fun ⟨_,h,_⟩ => h.bijection, fun bij => ?_⟩
  let t (z : f.Point) : f.Carrier p f.origin ⟶ f.Carrier p z :=
    ⟨(Equiv.ofBijective _ (bij z)).toIso⟩
  have atBase : t f.origin = 𝟙 _ := by
    apply Core.hom_ext
    apply ConcreteCategory.hom_ext
    intro d
    exact at_origin beta hp d
  have exactMove : Explains beta.1 hp (routes t) := by
    intro z d
    have eq : (routes t).move f.origin z = t z := by
      simp only [routes, atBase, IsIso.inv_id, Category.id_comp]
    rw [eq]
    rfl
  exact ⟨_,exactMove,fun _ e => e.unique exactMove⟩

theorem graph_explains {typed : j ∈ f.operators M} {hp : p ∈ M} {T : f.Transport p}
    (h : Explains typed hp T) (z : f.Point) (d : Elements (f.method p)) :
    graphValue (b := fun _ => f.value p z) (ZFSetIdentityTransport.path (T.move f.origin z)) d =
      along typed hp z d :=
  (graph_J (T.move f.origin z) d).trans (h z d)

/-- Indexing by the actual set of allowed motives, assemble one
material graph from a geometry for each member. -/
abbrev Geometry (f : MaterialPathInduction.Frame.{u}) (M : ZFSet.{u}) :=
  ∀ p : Elements M, f.Transport p.1

variable (g : f.Geometry M)

noncomputable def encode : Elements (f.operators M) :=
  traceEncode (a := M) (b := fun p => tracePiSet (f.method p) fun _ => f.sections p)
    fun p => traceEncode (a := f.method p.1) (b := fun _ => f.sections p.1)
      fun d => traceEncode (a := f.space)
        (b := fun y => tracePiSet (f.path y) fun q => fibre p.1 y q)
        fun y => traceEncode (a := f.path y.1) (b := fun q => fibre p.1 y.1 q)
          fun q => basedJ target (origin := f.Carrier p.1 f.origin) d
            ((g p).move f.origin ⟨y,q⟩)

theorem read_encode_val (a : Elements M) (d : Elements (f.method a.1)) (z : f.Point) :
    act (encode g).1 a.1 d.1 z.1.1 z.2.1 =
      (basedJ target (origin := f.Carrier a.1 f.origin) d ((g a).move f.origin z) :
        Elements (f.value a.1 z)).1 := by
  let op : Elements (tracePiSet M (fun p => tracePiSet (f.method p) fun _ => f.sections p)) :=
    encode g
  let md := traceValue op a
  let result := traceValue md d
  let atY := traceValue (a := f.space)
    (b := fun y => tracePiSet (f.path y) fun q => fibre a.1 y q) result z.1
  change (traceValue atY z.2).1 = _
  unfold atY result md op encode
  erw [trace_beta,trace_beta,trace_beta,trace_beta]

theorem encode_admits : f.Admits M (encode g).1 := by
  refine ⟨(encode g).2,fun p hp d hd => ?_⟩
  have eq := read_encode_val g ⟨p,hp⟩ ⟨d,hd⟩ f.origin
  erw [(g _).identity,basedJ_beta] at eq
  exact eq

theorem encode_explains (a : Elements M) : Explains (encode g).2 a.2 (g a) :=
  fun z d => Subtype.ext (read_encode_val g a d z).symm

theorem encode_unique (typed : j ∈ f.operators M)
    (agrees : ∀ a : Elements M, Explains typed a.2 (g a)) : j = (encode g).1 := by
  refine f.operator_ext typed (encode g).2 fun p hp d hd y hy q hq => ?_
  let a : Elements M := ⟨p,hp⟩
  let z : f.Point := ⟨⟨y,hy⟩,⟨q,hq⟩⟩
  exact congrArg Subtype.val
    (((agrees a) z ⟨d,hd⟩).symm.trans (encode_explains g a z ⟨d,hd⟩))

theorem encode_injective : Function.Injective (encode (f := f) (M := M)) := by
  intro l r e
  funext a
  have first := encode_explains l a
  rw [e] at first
  exact first.unique (encode_explains r a)

/-- Unlike raw beta, reversible transport excludes an arbitrary
constant answer on every non-reflexive route. -/
def Reversible (f : MaterialPathInduction.Frame.{u}) (M : ZFSet.{u})
    (J : Elements (f.operators M)) :=
  f.Admits M J.1 ∧ ∀ (a : Elements M) z, Function.Bijective (along J.2 a.2 z)

theorem reversible_iff {J : Elements (f.operators M)} :
    f.Reversible M J ↔ ∃ T : f.Geometry M, encode T = J := by
  constructor
  · intro h
    choose T ht using fun a : Elements M => ((explains_iff h.1 a.2).mpr (h.2 a)).exists
    exact ⟨T,Subtype.ext (encode_unique T J.2 ht).symm⟩
  · rintro ⟨T,rfl⟩
    exact ⟨encode_admits _,fun a => (encode_explains T a).bijection⟩

noncomputable def correspondence (f : MaterialPathInduction.Frame.{u}) (M : ZFSet.{u}) :
    f.Geometry M ≃ {J : Elements (f.operators M) // f.Reversible M J} :=
  Equiv.ofBijective
    (fun T => ⟨encode T,reversible_iff.mpr ⟨T,rfl⟩⟩)
    ⟨fun _ _ h => encode_injective (congrArg Subtype.val h),fun J => by
      obtain ⟨T,h⟩ := reversible_iff.mp J.2
      exact ⟨T,Subtype.ext h⟩⟩

def Balanced (f : MaterialPathInduction.Frame.{u}) (p : ZFSet.{u}) :=
  ∀ z, Nonempty (Elements (f.method p) ≃ Elements (f.value p z))

theorem balanced_iff : f.Balanced p ↔ Nonempty (f.Transport p) := by
  constructor
  · intro h
    exact ⟨routes fun i => ⟨(Classical.choice (h i)).toIso⟩⟩
  · rintro ⟨T⟩ z
    exact ⟨(T.move f.origin z).iso.toEquiv⟩

theorem reversible_exists :
    (∃ J, f.Reversible M J) ↔ ∀ p ∈ M, f.Balanced p := by
  constructor
  · rintro ⟨J,h⟩ p hp
    obtain ⟨T,_⟩ := reversible_iff.mp h
    exact balanced_iff.mpr ⟨T ⟨p,hp⟩⟩
  intro valid
  let T : f.Geometry M := fun a => Classical.choice (balanced_iff.mp (valid _ a.2))
  exact ⟨encode T,reversible_iff.mpr ⟨T,rfl⟩⟩

noncomputable def reversibleDomain (f : MaterialPathInduction.Frame.{u}) (M : ZFSet.{u}) :=
  ZFSet.sep f.Balanced M

theorem greatest_reversible {L : ZFSet.{u}} (within : L ⊆ M) :
    (∃ J, f.Reversible L J) ↔ L ⊆ f.reversibleDomain M := by
  rw [reversible_exists]
  exact ⟨fun h _ hp => ZFSet.mem_sep.mpr ⟨within hp,h _ hp⟩,
    fun h _ hp => (ZFSet.mem_sep.mp (h hp)).2⟩

def Equinumerous (V : ZFSet.{u}) :=
  ∀ C ∈ V, ∀ D ∈ V, Nonempty (Elements C ≃ Elements D)

theorem reversible_full_iff {V : ZFSet.{u}} :
    (∃ J, f.Reversible (f.motives V) J) ↔ f.Rigid ∨ Equinumerous V := by
  rw [reversible_exists]
  constructor
  · intro all
    by_cases h : f.Rigid
    · exact .inl h
    obtain ⟨y,hy,q,hq,diff⟩ := f.off_base h
    right
    intro C hc D hd
    have e := all _ (f.split_mem hc hd) ⟨⟨y,hy⟩,⟨q,hq⟩⟩
    change Nonempty (Elements (f.method (f.splitMotive C D)) ≃
      Elements (fibre (f.splitMotive C D) y q)) at e
    rwa [split_method,split_away f hy hq diff] at e
  · rintro (rigid|all) p hp z
    · obtain ⟨⟨y,hy⟩,⟨q,hq⟩⟩ := z
      obtain ⟨rfl,rfl⟩ := rigid _ hy _ hq
      exact ⟨Equiv.refl _⟩
    · exact all _ (f.initial_allowed hp) _ (f.fibre_allowed hp z.1.2 z.2.2)

theorem Transport.twist (T : f.Transport p) (h : ¬ f.Rigid)
    {x y : Elements (f.method p)} (diff : x ≠ y) : ∃ S : f.Transport p, S ≠ T := by
  classical
  obtain ⟨w,hw,q,hq,avoid⟩ := f.off_base h
  let z : f.Point := ⟨⟨w,hw⟩,⟨q,hq⟩⟩
  have ne : z ≠ f.origin := by
    intro eq
    exact avoid ⟨congrArg (fun t : f.Point => t.1.1) eq,congrArg (fun t : f.Point => t.2.1) eq⟩
  let flip : f.Carrier p f.origin ⟶ f.Carrier p f.origin := exchange x y
  let t (i : f.Point) : f.Carrier p f.origin ⟶ f.Carrier p i :=
    if i = f.origin then T.move f.origin i else flip ≫ T.move f.origin i
  have root : t f.origin = 𝟙 _ := by simp [t,T.identity]
  have atZ : t z = flip ≫ T.move f.origin z := by simp [t,ne]
  refine ⟨routes t,fun same => ?_⟩
  have changeAtZ : T.move f.origin z = flip ≫ T.move f.origin z := by
    calc
      _ = (routes t).move f.origin z := by rw [same]
      _ = _ := by simp only [routes,root,IsIso.inv_id,Category.id_comp,atZ]
  have triv : flip = 𝟙 _ := (cancel_mono (T.move f.origin z)).mp
    (changeAtZ.symm.trans (Category.id_comp _).symm)
  exact (different_routes x y diff).2.1 (congrArg (fun r : point (f.method p) ⟶ _ =>
    ZFSetIdentityTransport.path r) triv)

theorem unique_reversible_iff :
    (∃! J, f.Reversible M J) ↔ (∃ J, f.Reversible M J) ∧ ∃! j, f.Admits M j := by
  classical
  constructor
  · intro h
    obtain ⟨J,ok⟩ := h.exists
    have old := ok.1
    refine ⟨⟨J,ok⟩,(unique_iff f).mpr ⟨(admits_iff f).mp ⟨_,old⟩,?_⟩⟩
    obtain ⟨T,rfl⟩ := reversible_iff.mp ok
    intro p hp d hd y hy q hq away x hx z hz
    let a : Elements M := ⟨p,hp⟩
    let u : f.Point := ⟨⟨y,hy⟩,⟨q,hq⟩⟩
    have surj := (encode_explains T a).bijection u
    obtain ⟨l,hl⟩ := surj.2 ⟨x,hx⟩
    obtain ⟨r,hr⟩ := surj.2 ⟨z,hz⟩
    by_cases same : l = r
    · exact congrArg Subtype.val
        (hl.symm.trans ((congrArg (along (encode T).2 a.2 u) same).trans hr))
    obtain ⟨S,ne⟩ := (T a).twist (fun rigid => away (rigid y hy q hq)) same
    let T' : f.Geometry M := Function.update T a S
    have eq : T' = T := encode_injective
      (h.unique (reversible_iff.mpr ⟨T',rfl⟩) (reversible_iff.mpr ⟨T,rfl⟩))
    exact (ne ((Function.update_self a S T).symm.trans (congrFun eq a))).elim
  · rintro ⟨⟨J,h⟩,only⟩
    exact ⟨J,h,fun _ e => Subtype.ext (only.unique e.1 h.1)⟩

theorem equinumerous_of_thin {V : ZFSet.{u}} (uniform : Uniform V) (thin : Thin V) :
    Equinumerous V := by
  intro C hc D hd
  refine ⟨⟨fun x => ⟨pick D,pick_mem _ (uniform _ hc _ hd ⟨_,x.2⟩)⟩,
    fun y => ⟨pick C,pick_mem _ (uniform _ hd _ hc ⟨_,y.2⟩)⟩,?_,?_⟩⟩
  · intro x
    exact Subtype.ext (thin _ hc _ (pick_mem _ (uniform _ hd _ hc (uniform _ hc _ hd ⟨_,x.2⟩))) _ x.2)
  · intro y
    exact Subtype.ext (thin _ hd _ (pick_mem _ (uniform _ hc _ hd (uniform _ hd _ hc ⟨_,y.2⟩))) _ y.2)

theorem reversible_full_unique_iff {V : ZFSet.{u}} :
    (∃! J, f.Reversible (f.motives V) J) ↔ ∃! j, f.Admits (f.motives V) j := by
  rw [unique_reversible_iff,reversible_full_iff,full_unique_iff]
  refine and_iff_right_of_imp ?_
  rintro (rigid|⟨uniform,thin⟩)
  · exact .inl rigid
  · exact .inr (equinumerous_of_thin uniform thin)

namespace Controls

open ZFSetDependentProducts.Controls
open Mettapedia.TypeTheory.Models.MaterialPathInduction.Controls (different fork fork_loops)

noncomputable def narrowing := fork.splitMotive two.{u} {∅}

theorem method_two : fork.method narrowing.{u} = two := fork.split_method ..

theorem away_one {y q : ZFSet.{u}} (hy : y ∈ fork.space) (hq : q ∈ fork.path y)
    (diff : ¬ (y = fork.start.1 ∧ q = fork.base.1)) : fibre narrowing y q = {∅} :=
  fork.split_away hy hq diff _ _

theorem only_one : ∃! j, fork.Admits {narrowing.{u}} j := by
  apply (unique_iff fork).mpr
  constructor
  · intro p hp d hd y hy q hq
    by_cases atBase : y = fork.start.1 ∧ q = fork.base.1
    · obtain ⟨rfl,rfl⟩ := atBase
      exact ⟨d,hd⟩
    rw [ZFSet.mem_singleton.mp hp,away_one hy hq atBase]
    exact ⟨_,ZFSet.mem_singleton.mpr rfl⟩
  · intro p hp _ _ y hy q hq diff
    rw [ZFSet.mem_singleton.mp hp,away_one hy hq diff]
    exact fun _ hx _ hy => (ZFSet.mem_singleton.mp hx).trans (ZFSet.mem_singleton.mp hy).symm

theorem no_inverse : ¬ ∃ J, fork.Reversible {narrowing.{u}} J := by
  intro yes
  have bal := reversible_exists.mp yes narrowing (ZFSet.mem_singleton.mpr rfl)
  obtain ⟨y,hy,q,hq,diff⟩ := fork.off_base fork_loops
  have e := bal ⟨⟨y,hy⟩,⟨q,hq⟩⟩
  change Nonempty (Elements (fork.method narrowing.{u}) ≃ Elements (fibre narrowing y q)) at e
  rw [method_two,away_one hy hq diff] at e
  obtain ⟨bij⟩ := e
  let a : Elements two.{u} := ⟨_,empty_mem_two⟩
  let b : Elements two.{u} := ⟨_,power_empty_mem_two⟩
  have eq : bij a = bij b := Subtype.ext ((ZFSet.mem_singleton.mp (bij a).2).trans
    (ZFSet.mem_singleton.mp (bij b).2).symm)
  exact different (congrArg Subtype.val (bij.injective eq))

theorem colors_reversible :
    ∃! J, fork.Reversible (fork.motives MaterialPathInduction.Controls.colors.{u}) J :=
  reversible_full_unique_iff.mpr MaterialPathInduction.Controls.determined

theorem distinct_reversible :
    (∃ J, fork.Reversible (fork.motives {two.{u}}) J) ∧
    ¬ (∃! J, fork.Reversible (fork.motives {two.{u}}) J) := by
  constructor
  · refine reversible_full_iff.mpr (.inr ?_)
    intro C hc D hd
    rw [ZFSet.mem_singleton.mp hc,ZFSet.mem_singleton.mp hd]
    exact ⟨Equiv.refl _⟩
  exact fun unique => MaterialPathInduction.Controls.several.2
    (reversible_full_unique_iff.mp unique)

end Controls

end Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame
