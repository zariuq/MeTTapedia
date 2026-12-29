module

public import Mettapedia.Machines.Cursor.ByteNames
public import Mettapedia.Machines.Cursor.ColumnAgreement
public import Mettapedia.Machines.Cursor.FactorIntersection

/-!
# Counting ground matches with a private dictionary

A row can have any occurrence label. Its schema has rigid fields and
framed variable identities. A field repeated within a row is a constraint
even if no other row uses it. Only variables visible to two or more
factors need keys in the shared dictionary.

The reference chooses a physical row per leg of the query and asks for
one simultaneous assignment. The implementation checks local constraints,
retains the first value of each shared variable and counts by successive
intersections. Only the values actually exported from a successful row
need a code. The resulting numbers cannot be used to enumerate bindings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.ProjectedBags

open ColumnAgreement FactorIntersection
open Mettapedia.GSLT.Dynamics.RelationalCardinality

structure Bag (K A I : Type) where
  pattern : List (Field K A)
  facts : List (I × List A)

structure Row (K A I : Type) where
  pattern : List (Field K A)
  ticket : I
  fields : List A

variable {K A I B : Type}

def expand (b : Bag K A I) : List (Row K A I) :=
  b.facts.map fun x => ⟨b.pattern,x.1,x.2⟩

def Fits (t : List (Row K A I)) : Prop :=
  ∃ env : K → Option A, ∀ row ∈ t, row.pattern.map (value env) = row.fields.map some

theorem schemas {t : List (Row K A I)} {bags : List (Bag K A I)}
    (hit : t ∈ occurrenceProduct (bags.map expand)) :
    t.map Row.pattern = bags.map Bag.pattern := by
  induction bags generalizing t with
  | nil => simp [occurrenceProduct] at hit; subst t; rfl
  | cons b bs ih =>
    obtain ⟨row,mem,used⟩ := List.mem_flatMap.mp hit
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨tail,rest,rfl⟩ := List.mem_map.mp used
    rw [List.map_cons,List.map_cons,ih rest]

variable [DecidableEq K] [DecidableEq A]

def has (k : K) (pattern : List (Field K A)) : Bool := decide (.free k ∈ pattern)

def shared (bags : List (Bag K A I)) : List K :=
  let names := bags.flatMap fun b => b.pattern.filterMap fun
    | .rigid _ => none
    | .free k => some k
  names.dedup.filter fun k => 2 ≤ (bags.map Bag.pattern).countP (has k)

theorem shared_iff (bags : List (Bag K A I)) (k : K) :
    k ∈ shared bags ↔ 2 ≤ (bags.map Bag.pattern).countP (has k) := by
  simp only [shared,List.mem_filter,List.mem_dedup,decide_eq_true_eq,and_iff_right_iff_imp]
  intro twice
  obtain ⟨p,hp,present⟩ := List.countP_pos_iff.mp
    (show 0 < (bags.map Bag.pattern).countP (has k) by omega)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  exact List.mem_flatMap.mpr ⟨b,hb,List.mem_filterMap.mpr
    ⟨.free k,of_decide_eq_true present,rfl⟩⟩

theorem distinct_or_shared {t : List (Row K A I)} {bags : List (Bag K A I)}
    (hit : t ∈ occurrenceProduct (bags.map expand)) (k : K)
    {r s : Row K A I} (hr : r ∈ t) (hs : s ∈ t)
    (kr : .free k ∈ r.pattern) (ks : .free k ∈ s.pattern) :
    r = s ∨ k ∈ shared bags := by
  rw [shared_iff,← schemas hit,List.countP_map,List.countP_eq_length_filter]
  let keep : Row K A I → Bool := has k ∘ Row.pattern
  have a : r ∈ t.filter keep := List.mem_filter.mpr ⟨hr,decide_eq_true kr⟩
  have b : s ∈ t.filter keep := List.mem_filter.mpr ⟨hs,decide_eq_true ks⟩
  change r = s ∨ 2 ≤ (t.filter keep).length
  generalize t.filter keep = rows at *
  match rows with
  | [] => contradiction
  | [_] => exact Or.inl ((List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm)
  | _ :: _ :: _ => right; simp

def passes (r : Row K A I) := accepts (compile r.pattern) r.fields

def binding (k : K) (r : Row K A I) :=
  if .free k ∈ r.pattern then first r.pattern r.fields k else none

def key (code : A → Option B) (k : K) (r : Row K A I) : Option B :=
  (binding k r).bind code

def columns (bags : List (Bag K A I)) (code : A → Option B) :=
  (shared bags).map (key (I := I) code)

/-- Rigid, rejected and private fields impose no coding obligation. -/
def Covered (bags : List (Bag K A I)) (code : A → Option B) : Prop :=
  ∀ r ∈ (bags.map expand).flatten, passes r → ∀ k ∈ shared bags,
    .free k ∈ r.pattern → ∃ n, key code k r = some n

theorem supplied {bags : List (Bag K A I)} {code : A → Option B} (covered : Covered bags code)
    (col : Key (Row K A I) B) (mem : col ∈ columns bags code) :
    Supplied col ((bags.map expand).map (List.filter passes)) := by
  obtain ⟨k,common,rfl⟩ := List.mem_map.mp mem
  have two := (shared_iff bags k).mp common
  obtain ⟨p,hp,inP⟩ := List.countP_pos_iff.mp
    (show 0 < (bags.map Bag.pattern).countP (has k) by omega)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  have leg := List.mem_map_of_mem (f := expand) hb
  refine ⟨_,List.mem_map_of_mem leg,?_⟩
  intro r hr
  obtain ⟨used,ok⟩ := List.mem_filter.mp hr
  refine covered r (List.mem_flatten.mpr ⟨_,leg,used⟩) ok k common ?_
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  exact of_decide_eq_true inP

/-- Agreement is needed on the image of the variable, even if it
occurs underneath several syntactically different names. -/
def Separates (code : A → Option B) : Prop :=
  ∀ a b n, code a = some n → code b = some n → a = b

variable [DecidableEq B]

theorem agrees {t : List (Row K A I)} {bags : List (Bag K A I)} {code : A → Option B}
    (hit : t ∈ occurrenceProduct (bags.map expand)) (covered : Covered bags code)
    (faithful : Separates code) (localOK : t.all passes)
    (compatibleKeys : compatible (columns bags code) t) (k : K)
    {r s : Row K A I} (hr : r ∈ t) (hs : s ∈ t)
    (kr : .free k ∈ r.pattern) (ks : .free k ∈ s.pattern) :
    first r.pattern r.fields k = first s.pattern s.fields k := by
  rcases distinct_or_shared hit k hr hs kr ks with rfl|sharedKey
  · rfl
  have encoded (x : Row K A I) (hx : x ∈ t) (kx : .free k ∈ x.pattern) :=
    covered x ((picked hit).1 x hx) (List.all_eq_true.mp localOK x hx) k sharedKey kx
  obtain ⟨a,ha⟩ := encoded r hr kr
  obtain ⟨b,hb⟩ := encoded s hs ks
  have col : key (I := I) code k ∈ columns bags code := List.mem_map_of_mem sharedKey
  have same := (uniform_iff _ _).mp (List.all_eq_true.mp compatibleKeys _ col) r hr s hs a b ha hb
  subst b
  simp only [key,binding,ite_eq_left kr,ite_eq_left ks,Option.bind_eq_some_iff] at ha hb
  obtain ⟨x,hx,cx⟩ := ha
  obtain ⟨y,hy,cy⟩ := hb
  rw [hx,hy,faithful _ _ _ cx cy]


theorem enough {t : List (Row K A I)} {bags : List (Bag K A I)} {code : A → Option B}
    (hit : t ∈ occurrenceProduct (bags.map expand)) (covered : Covered bags code)
    (faithful : Separates code) :
    Fits t ↔ compatible (columns bags code) t ∧ t.all passes := by
  constructor
  · rintro ⟨env,envOK⟩
    refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
    · intro col member
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
      rw [uniform_iff]
      have get (r : Row K A I) (hr : r ∈ t) (v : B) (ok : key code k r = some v) :
          (env k).bind code = some v := by
        unfold key binding at ok
        split at ok
        · next present =>
          rwa [determined (envOK r hr) present] at ok
        · contradiction
      intro r hr s hs a b ha hb
      exact Option.some.inj ((get r hr _ ha).symm.trans (get s hs _ hb))
    · intro r hr
      exact (accepts_iff _ _).mpr ⟨env,envOK r hr⟩
  · rintro ⟨common,localOK⟩
    classical
    let used (k : K) := ∃ r ∈ t, .free k ∈ r.pattern
    let env (k : K) := if h : used k then
        first (Classical.choose h).pattern (Classical.choose h).fields k else none
    refine ⟨env,?_⟩
    intro r hr
    obtain ⟨localEnv,reads⟩ := (accepts_iff _ _).mp (List.all_eq_true.mp localOK r hr)
    rw [← reads]
    apply List.map_congr_left
    intro field hf
    cases field with
    | rigid => rfl
    | free k =>
      have present : used k := ⟨r,hr,hf⟩
      obtain ⟨belong,seen⟩ := Classical.choose_spec present
      change env k = localEnv k
      simp only [env,dite_eq_left present]
      exact (agrees hit covered faithful localOK common k belong hr seen hf).trans
        (determined reads hf)

def compute (bags : List (Bag K A I)) (code : A → Option B) :=
  count (columns bags code) ((bags.map expand).map (List.filter passes))

open scoped Classical in
/-- Cartesian choices of occurrences satisfying the original, unprojected
simultaneous substitution question. -/
noncomputable def solutions (bags : List (Bag K A I)) : List (List (Row K A I)) :=
  (occurrenceProduct (bags.map expand)).filter fun t => decide (Fits t)

theorem exact_count (bags : List (Bag K A I)) (code : A → Option B)
    (covered : Covered bags code) (faithful : Separates code) :
    compute bags code = (solutions bags).length := by
  classical
  rw [compute,count_exact _ _ (supplied covered),pushed,List.countP_filter,solutions,
    ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro t hit
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact (enough hit covered faithful).symm

/-- An empty dictionary can serve a query with no exported variables. -/
theorem private_only (bags : List (Bag K A I)) (localKeys : shared bags = []) :
    compute bags (fun _ => (none : Option Nat)) = (solutions bags).length := by
  apply exact_count
  · intro r _ _ k hk
    simp [localKeys] at hk
  · intro a b n h
    contradiction

open Mettapedia.Machines.BucketProbe

/-- Successful lookups in a final table can stand for spellings for
this count. No address must be allocated for an unobserved variable. -/
theorem byte_count {Tag Bucket : Type} (bags : List (Bag K (List ByteNames.Octet) I))
    (p : ByteNames.Index Bucket Tag) (t : Table Bucket Nat Tag)
    (root : ¬ Stored t 0) (covered : Covered bags (ByteNames.number p t)) :
    compute bags (ByteNames.number p t) = (solutions bags).length := by
  apply exact_count _ _ covered
  intro a b i ha hb
  apply ByteNames.chunks_injective
  simpa using congrArg List.reverse (ByteNames.distinct root ha hb)


namespace Controls

def link : Bag Nat Nat Nat :=
  ⟨[.rigid 4,.free 0,.free 1,.free 1],
    [(0,[4,2,7,7]),(1,[4,2,7,7]),(2,[4,2,7,8]),(3,[4,5,0,0])]⟩

def dest : Bag Nat Nat Nat :=
  ⟨[.rigid 8,.free 0],[(4,[8,2]),(5,[8,2]),(6,[8,9])]⟩

theorem private_repeat : shared [link,dest] = [0] := by decide

/-- Two copies on each side contribute four matches. The mismatched
pair of private fields in row 2 contributes none. -/
theorem multiplicity : compute [link,dest] some = 4 := by decide

theorem lossy : compute [link,dest] (fun _ => some (0 : Nat)) = 9 := by decide

theorem uncovered : compute [link,dest] (fun _ => (none : Option Nat)) = 0 := by decide

theorem no_dictionary : compute [link] (fun _ => (none : Option Nat)) = 3 := by decide

theorem empty_conjunction :
    compute ([] : List (Bag Nat Nat Nat)) some = 1 := by decide

end Controls

end Mettapedia.Machines.Cursor.ProjectedBags
