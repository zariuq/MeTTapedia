module

public import Mettapedia.GSLT.Control.StrategyQuestions
public import Mettapedia.GSLT.Control.StrategySelection

/-!
# Recursive orders and incomplete competitors

A mode calling itself and a pair of mutually recursive modes can perform
the same work. A call to a reversed order is visible one level deeper.
In a separate example, an unfinished strategy can still win a tie.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.LocalStrategy.Core.Pairs

open Mettapedia.GSLT.HennessyMilner (Formula)

inductive Term where
  | tick | done | pair (left right : Term)
inductive Side where
  | left | right
inductive Mode where
  | direct | alternate | back | nested | reverse
inductive Body where
  | forward | nested | reverse
  deriving DecidableEq

def order : Mode → List (Item Mode Side)
  | .direct => [.field .left, .field .right]
  | .alternate => [.field .left (some .back), .field .right (some .back)]
  | .back => [.field .left (some .alternate), .field .right (some .alternate)]
  | .nested => [.field .left (some .reverse), .field .right]
  | .reverse => [.field .right, .field .left]

def value : Term → Bool
  | .done => true
  | .pair a b => value a && value b
  | .tick => false

def pairs : Language Term Mode Side Bool where
  word m t := match t with
    | .tick => [.root]
    | .done => []
    | .pair .. => order m
  accepts _ := value
  locate t f := match t,f with
    | .pair a b, .left => some ⟨a,fun z => .pair z b⟩
    | .pair a b, .right => some ⟨b,fun z => .pair a z⟩
    | _,_ => none
  readback := by
    intro t f p h
    cases t <;> cases f <;> simp at h <;> subst p <;> rfl
  hasHead t name := match t with
    | .tick => name == "Tick"
    | .done => name == "Done"
    | .pair .. => name == "Pair"
  roots t := match t with
    | .tick => [(true,.done),(false,.done)]
    | _ => []
  closed _ := true

def body : Mode → Body
  | .direct | .alternate | .back => .forward
  | .nested => .nested
  | .reverse => .reverse

def compact : Sharing pairs body where
  representative
    | .forward => .direct
    | .nested => .nested
    | .reverse => .reverse
  section_key i := by cases i <;> rfl
  values _ _ _ _ := rfl
  words m n eq t := by
    cases m <;> cases n <;> simp [body] at eq <;> cases t <;> rfl

theorem aliases :
    classify pairs .direct = classify pairs .alternate ∧
    classify pairs .alternate = classify pairs .back :=
  ⟨refines _ _ compact rfl,refines _ _ compact rfl⟩

def first : Question (T := Term) (F := Side) :=
  .atom (.slot (.pair .tick .tick,0) (some (.field .left)))

def child : Question (T := Term) (F := Side) :=
  .dia (.pair .tick .tick,0) first

theorem delayed_difference :
    holds pairs first .direct ∧ holds pairs first .nested ∧
    holds pairs child .direct ∧ ¬holds pairs child .nested := by
  refine ⟨rfl,rfl,⟨Mode.direct,rfl,rfl⟩,?_⟩
  rintro ⟨m,e,obs⟩
  have eq : Mode.reverse = m := Option.some.inj e
  subst m
  change some (Item.field (Mode := Empty) Side.right) = some (.field .left) at obs
  cases obs

/-- No number of tests restricted to the outer instruction word can
distinguish these modes. Following one call suffices. -/
theorem first_depth (d : ℕ) :
    Difference pairs d .direct .nested ↔ 1 ≤ d := by
  constructor
  · rintro ⟨sites,a,b,short,run,test,diff⟩
    cases run with
    | start =>
      exfalso
      apply diff
      cases test with
      | accepts => rfl
      | slot site x =>
        rcases site with ⟨t,i⟩
        cases t with
        | tick | done => rfl
        | pair => cases i with
          | zero => rfl
          | succ i => cases i <;> rfl
    | visit => exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) short
  · intro h
    exact (difference_iff ..).mpr ⟨child,h,delayed_difference.2.2⟩

open scoped Classical in
private theorem resolves_one :
    Resolves pairs {classify pairs .direct,classify pairs .nested,classify pairs .reverse} 1 := by
  classical
  let code : Body → Fin 3 := fun x => match x with | .forward => 0 | .nested => 1 | .reverse => 2
  have inj : Function.Injective code := by
    intro x y
    cases x <;> cases y <;> decide
  let : Finite Body := Finite.of_injective _ inj
  have surjective : Function.Surjective (classify pairs ∘ compact.representative) := by
    intro c
    exact ⟨body c.out,(refines _ _ compact (compact.section_key _)).trans (Quotient.out_eq c)⟩
  let : Finite (ModeClass pairs) := Finite.of_surjective _ surjective
  have card : Nat.card (ModeClass pairs) ≤ 3 := by
    apply le_trans (minimum pairs body compact)
    simpa using Nat.card_le_card_of_injective code inj
  intro a b ne
  obtain ⟨sites,x,y,short,w⟩ :=
    (inspection_bound pairs _ _).mpr (show classify pairs a.val.out ≠ classify pairs b.val.out from
      fun eq => ne (Subtype.ext ((Quotient.out_eq _).symm.trans (eq.trans (Quotient.out_eq _)))))
  exact ⟨sites,x,y,by omega,w⟩

open scoped Classical in
theorem exact_depth (d : ℕ) :
    Resolves pairs {classify pairs .direct,classify pairs .nested,classify pairs .reverse} d ↔
      1 ≤ d := by
  classical
  constructor
  · intro fine
    let a := classify pairs .direct
    let b := classify pairs .nested
    have ne : a ≠ b :=
      fun same => delayed_difference.2.2.2 (((class_iff ..).mp same child).mp delayed_difference.2.2.1)
    have diff := fine ⟨a,by simp [a]⟩ ⟨b,by simp [b]⟩ (fun e => ne (congrArg Subtype.val e))
    obtain ⟨f,short,yes,no⟩ := (difference_iff ..).mp diff
    exact (first_depth d).mp ((difference_iff ..).mpr
      ⟨f,short,(holds_out ..).mp yes,fun h => no ((holds_out ..).mpr h)⟩)
  · intro deep a b ne
    obtain ⟨sites,x,y,short,w⟩ := resolves_one a b ne
    exact ⟨sites,x,y,le_trans short deep,w⟩

open scoped Classical in
theorem exact_bits (k : ℕ) :
    (∃ ask : Fin k → Question (T := Term) (F := Side),
      Identifies pairs {classify pairs .direct,classify pairs .nested,classify pairs .reverse} ask) ↔
      2 ≤ k := by
  classical
  have different (m n : Mode) (f : Question (T := Term) (F := Side))
      (yes : holds pairs f m) (no : ¬holds pairs f n) :
      classify pairs m ≠ classify pairs n :=
    fun eq => no (((class_iff ..).mp eq f).mp yes)
  have no : ¬holds pairs first .reverse := by
    change ¬some (Item.field (Mode := Empty) Side.right) = some (.field .left)
    intro h
    cases h
  have a := different .direct .nested child delayed_difference.2.2.1 delayed_difference.2.2.2
  have b := different .direct .reverse first rfl no
  have c := different .nested .reverse first rfl no
  rw [bits_iff]
  simp only [Finset.card_insert_of_notMem,Finset.mem_insert,Finset.mem_singleton,
    a,b,c,or_self,not_false_eq_true,Finset.card_singleton]
  constructor
  · intro h
    by_contra! less
    have casesK : k = 0 ∨ k = 1 := by omega
    rcases casesK with rfl | rfl <;> norm_num at h
  · intro h
    exact le_trans (show 3 ≤ 2 ^ 2 by decide) (Nat.pow_le_pow_right (by decide) h)

namespace Chain

/- Mode i visits the left field i times before switching to the right.
The last two modes attain the call depth bound at every family size. -/
variable {n : ℕ}

def previous (m : Fin (n+2)) : Fin (n+2) := ⟨m.val-1,by omega⟩

def controller (n : ℕ) : Language Term (Fin (n+2)) Side Bool where
  word m t := match t with
    | .tick => [.root]
    | .done => []
    | .pair .. => [.field (if m.val = 0 then .right else .left) (some (previous m))]
  accepts _ := value
  locate := pairs.locate
  readback := pairs.readback
  hasHead := pairs.hasHead
  roots := pairs.roots
  closed := pairs.closed

private theorem target {m u : Fin (n+2)} {s}
    (call : callAt (controller n) s m = some u) : u = previous m := by
  rcases s with ⟨t,i⟩
  cases t <;> cases i <;> simp [callAt,readSlot,controller,callee] at call
  exact call.symm

private theorem same {a b : Fin (n+2)} (ha : a.val ≠ 0) (hb : b.val ≠ 0) (p : Probe Term Side) :
    observes (controller n) p a ↔ observes (controller n) p b := by
  have nz : a ≠ 0 := fun h => ha (h ▸ rfl)
  have nx : b ≠ 0 := fun h => hb (h ▸ rfl)
  cases p with
  | accepts => rfl
  | slot s op =>
    rcases s with ⟨t,i⟩
    cases t <;> cases i <;> simp [observes,readSlot,controller,shape,nz,nx]

theorem depth (d : ℕ) (a b : Fin (n+2)) (lt : a.val < b.val) :
    Difference (controller n) d a b ↔ a.val ≤ d := by
  induction d using Nat.strong_induction_on generalizing a b with
  | ind d ih =>
    by_cases zero : a.val = 0
    · have h : b ≠ 0 := fun eq => (show b.val ≠ 0 by omega) (eq ▸ rfl)
      have z : a = 0 := Fin.ext zero
      refine iff_of_true ⟨[],a,b,Nat.zero_le d,.start _ _,
        .slot (.pair .tick .tick,0) (some (.field .right)),?_⟩ (by omega)
      simp [observes,readSlot,controller,shape,z,h]
    have prev : (previous a).val < (previous b).val := by simp [previous]; omega
    constructor
    · rintro ⟨sites,x,y,short,path,test,diff⟩
      cases path with
      | start => exact (diff (same zero (by omega) _)).elim
      | @visit _ _ s u v rest _ _ left right later =>
        obtain rfl := target left
        obtain rfl := target right
        simp only [List.length_cons] at short
        have h := (ih rest.length (by omega) _ _ prev).mp
          ⟨rest,x,y,le_rfl,later,test,diff⟩
        simp only [previous] at h
        omega
    · intro enough
      obtain ⟨sites,x,y,short,path,witness⟩ := (ih (d-1) (by omega) _ _ prev).mpr
        (by simp only [previous]; omega)
      refine ⟨(.pair .tick .tick,0)::sites,x,y,?_,.visit rfl rfl path,witness⟩
      simp only [List.length_cons]
      omega

private theorem separate {a b : Fin (n+2)} (lt : a.val < b.val) :
    classify (controller n) a ≠ classify (controller n) b := by
  obtain ⟨f,_,yes,no⟩ := (difference_iff ..).mp ((depth a.val a b lt).mpr le_rfl)
  exact fun eq => no (((class_iff ..).mp eq f).mp yes)

theorem sharp (n : ℕ) :
    Nat.card (ModeClass (controller n)) = n+2 ∧
    ∀ d, Difference (controller n) d ⟨n,by omega⟩ ⟨n+1,by omega⟩ ↔ n ≤ d := by
  have bij : Function.Bijective (classify (controller n)) := by
    constructor
    · intro a b eq
      rcases lt_trichotomy a.val b.val with left | tie | right
      · exact (separate left eq).elim
      · exact Fin.ext tie
      · exact (separate right eq.symm).elim
    · exact fun c => ⟨c.out,Quotient.out_eq c⟩
  refine ⟨?_,fun d => depth d _ _ (by simp)⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_fin]

end Chain

end Mettapedia.GSLT.Control.LocalStrategy.Core.Pairs

namespace Mettapedia.GSLT.Control.StrategySelection.Tie

open Mettapedia.GSLT.InevitableObservation

/-- Two ordered candidates both have a single move. One destination is
a known goal. At the other destination the goal test is still open. -/
def survey (known i : Bool) : Bounds Bool where
  required x y := x = false ∧ y = true
  permitted x y := x = false ∧ y = true
  certain x := x = true ∧ i = known
  possible x := x = true
  allowed := id
  consistent := And.left

def start (_ : Bool) := false

theorem known_first :
    ∀ C : World (X := fun _ => Bool) (survey false),
      ∃ k ≤ 1, best (survey false) start C false k := by
  apply (robust_by_iff ..).mpr
  refine ⟨1,le_rfl,Or.inr ⟨⟨true,rfl,rfl⟩,?_⟩,?_⟩
  · intro y edge
    exact ⟨edge.2,rfl⟩
  · intro j _ n h
    cases n with
    | zero => exact (Bool.false_ne_true h).elim
    | succ k =>
      cases k with
      | zero => exact .inr ⟨rfl,Bool.false_le _⟩
      | succ k => exact .inl (by omega)

theorem known_second :
    ¬∀ C : World (X := fun _ => Bool) (survey true),
      ∃ k, best (survey true) start C true k := by
  intro all
  obtain ⟨k,byK,priority⟩ := (robust_iff ..).mp all
  have possible : start false ∈ (survey true false).upperAt 1 :=
    Or.inr ⟨⟨true,⟨rfl,rfl⟩,rfl⟩,fun _ e => e.2⟩
  rcases priority false Bool.false_ne_true 1 possible with less | ⟨_,bad⟩
  · obtain rfl : k = 0 := by omega
    exact Bool.false_ne_true byK.1
  · exact (by decide : ¬true ≤ false) bad

end Mettapedia.GSLT.Control.StrategySelection.Tie
