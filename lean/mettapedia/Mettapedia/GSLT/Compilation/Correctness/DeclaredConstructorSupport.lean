module

public import Mettapedia.GSLT.LanguageDef.ConstructorSupport
public import Mettapedia.OSLF.MeTTaIL.ConditionalEquations

/-!
# Constructor support at declared dependencies

A declared occurrence denotes a contextual value applied to its local
arguments. Substituting these arguments preserves and reflects support
if the arguments use only available constructors. This also covers a
non-invertible use checked after recovery at a different occurrence.
The result concerns structural substitution in `instantiateValue?`.
Additional beta reduction can erase a constructor inside an argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RedexSupport

open Mettapedia.OSLF.MeTTaIL Syntax Substitution
open Mettapedia.GSLT.LanguageDef

variable {allowed : String → Prop}

/-- A name used as a rest splices only a collection of the same kind.
An explicit substitution can discard a value. Include both arguments
when counting captures, and rely on neither to recover a capture. -/
abbrev Slot := String × Option CollType

mutual
def slots (captures : Bool) : Pattern → List Slot
  | .fvar n => [(n,none)]
  | .bvar _ => []
  | .lambda _ p | .multiLambda _ _ p => slots captures p
  | .apply _ ps => spine captures ps
  | .collection k ps tail => spine captures ps ++ tail.toList.map (·,some k)
  | .subst p q => if captures then slots captures p ++ slots captures q else []
termination_by structural p => p

def spine (captures : Bool) : List Pattern → List Slot
  | [] => []
  | p :: ps => slots captures p ++ spine captures ps
termination_by structural ps => ps
end

/-- Changing the ambient depth affects indices alone. This is an
equivalence, so support can also be recovered from a successful lowering. -/
theorem lift_iff (p : Pattern) (cutoff shift : ℕ) :
    ConstructorsWithin allowed (liftBVars cutoff shift p) ↔ ConstructorsWithin allowed p := by
  induction p using Pattern.inductionOn generalizing cutoff with
  | hbvar i =>
    simp only [liftBVars]
    split <;> rfl
  | hfvar => rfl
  | happly c ps ih | hcollection c ps _ ih =>
    simp only [liftBVars,liftBVarsList_eq_map,ConstructorsWithin,constructorListWithin_iff_forall,
      List.forall_mem_map]
    first
    | exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun h => ih p h _
    | exact forall_congr' fun p => forall_congr' fun h => ih p h _
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [liftBVars,ConstructorsWithin]
    exact ih _
  | hsubst _ _ left right =>
    simp only [liftBVars,ConstructorsWithin]
    exact and_congr (left _) (right _)

theorem erase_iff (p : Pattern) :
    ConstructorsWithin allowed p.eraseBinderMetadata ↔ ConstructorsWithin allowed p := by
  induction p using Pattern.inductionOn with
  | hbvar _ | hfvar _ => rfl
  | happly c ps ih | hcollection c ps _ ih =>
    simp only [Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
      ConstructorsWithin,constructorListWithin_iff_forall,List.forall_mem_map]
    first
    | exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun h => ih p h
    | exact forall_congr' fun p => forall_congr' fun h => ih p h
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [Pattern.eraseBinderMetadata,ConstructorsWithin]
    exact ih
  | hsubst _ _ left right =>
    simp only [Pattern.eraseBinderMetadata,ConstructorsWithin]
    exact and_congr left right

theorem append_iff (xs ys : List Pattern) :
    ConstructorListWithin allowed (xs ++ ys) ↔
      ConstructorListWithin allowed xs ∧ ConstructorListWithin allowed ys := by
  simp only [constructorListWithin_iff_forall,List.forall_mem_append]

namespace Declared

open RuleBinding ScopedRuleMatching
open ReferenceStep (Frame)
open ContextualMatching (Test Site)

variable {r : RewriteRule} {spec : RuleBindingSpec} {d : Nat}

def Uses (allowed : String → Prop) (b : RuleBindingSpec) : Prop :=
  ∀ row ∈ b.occurrences, ConstructorListWithin allowed row.arguments

private theorem arguments {n site path xs} (ok : Uses allowed spec)
    (given : arguments? r spec n site path = some xs) : ConstructorListWithin allowed xs := by
  simp only [arguments?,Option.bind_eq_bind,Option.bind_eq_some_iff] at given
  obtain ⟨_,_,_,_,h⟩ := given
  split at h
  · split at h <;> cases h
    simp
  · next row eq =>
    split at h <;> cases h
    apply ok row
    exact (List.mem_filter.mp (eq ▸ List.mem_singleton_self row)).1
  · cases h

private theorem lifted {f : ContextSubstitution.Assignment}
    (h : ∀ i, ConstructorsWithin allowed (f i)) (k i : ℕ) :
    ConstructorsWithin allowed (ContextSubstitution.lift k f i) := by
  unfold ContextSubstitution.lift
  split
  · trivial
  · exact (lift_iff ..).mpr (h _)

private theorem subst_iff {f : ContextSubstitution.Assignment}
    (h : ∀ i, ConstructorsWithin allowed (f i)) (p : Pattern) :
    ConstructorsWithin allowed (ContextSubstitution.substitute f p) ↔ ConstructorsWithin allowed p := by
  induction p using Pattern.inductionOn generalizing f with
  | hbvar i => exact iff_true_intro (h i)
  | hfvar => rfl
  | happly c ps ih | hcollection c ps _ ih =>
    simp only [ContextSubstitution.substitute,ContextSubstitution.substituteList_eq_map,
      ConstructorsWithin,constructorListWithin_iff_forall,List.forall_mem_map]
    first
    | exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ih p hp h
    | exact forall_congr' fun p => forall_congr' fun hp => ih p hp h
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [ContextSubstitution.substitute,ConstructorsWithin]
    exact ih (lifted h _)
  | hsubst _ _ left right =>
    simp only [ContextSubstitution.substitute,ConstructorsWithin]
    exact and_congr (left (lifted h _)) (right h)

private theorem instantiate_iff {v : ContextualValue} {k args x}
    (within : ConstructorListWithin allowed args)
    (applied : instantiateValue? v d k args = some x) :
    ConstructorsWithin allowed v.body ↔ ConstructorsWithin allowed x := by
  unfold instantiateValue? at applied
  dsimp only at applied
  repeat' first | split at applied | cases applied
  refine (subst_iff ?_ _).symm
  intro i
  simp only [occurrenceAssignment,List.getD]
  split
  · cases eq : args[i]? with
    | none => trivial
    | some p => exact within.of_mem (List.mem_of_getElem? eq)
  · trivial

private theorem agrees {p q : Pattern} (same : Frame.agrees p q) :
    ConstructorsWithin allowed p ↔ ConstructorsWithin allowed q := by
  have eq := beq_iff_eq.mp (show p.eraseBinderMetadata == q.eraseBinderMetadata from same)
  rw [← erase_iff p, eq, erase_iff]

variable {a b : ScopedRuleMatching.Assignment} {q : Test}

private def Known (allowed : String → Prop) (a : ScopedRuleMatching.Assignment) (x : String) : Prop :=
  ∀ ⦃v⦄, lookup a x = some v → ConstructorsWithin allowed v.body

private def Local (allowed : String → Prop) (q : Test) : Prop :=
  ∀ xs, q.1.args = some xs → ConstructorListWithin allowed xs

private structure Records (allowed : String → Prop) (a b : ScopedRuleMatching.Assignment)
    (qs : List Test) : Prop where
  forward : (∀ x, Known allowed a x) → (∀ q ∈ qs, ConstructorsWithin allowed q.2) →
    ∀ x, Known allowed b x
  old : ∀ x, Known allowed b x → Known allowed a x
  read : ∀ q ∈ qs, Known allowed b q.1.name → ConstructorsWithin allowed q.2

private abbrev alpha := fun (_ : String) => Frame.agrees
private theorem capture (fit : Local allowed q)
    (action : ContextualMatching.Test.action alpha d a q = some b) :
    Records allowed a b [q] := by
  simp only [ContextualMatching.Test.action,Option.bind_eq_bind,Option.bind_eq_some_iff] at action
  obtain ⟨ds,_,xs,args,v,recovered,assigned⟩ := action
  have supported := instantiate_iff (fit _ args)
    (recoverValue?_forward _ _ _ _ _ _ recovered)
  unfold assignWith at assigned
  split at assigned
  · next free =>
    cases assigned
    have same : lookup ((q.1.name,v) :: a) q.1.name = some v := by simp [lookup]
    have other (y : String) (different : q.1.name ≠ y) :
        lookup ((q.1.name,v) :: a) y = lookup a y := by simp [lookup,different]
    constructor
    · intro before offered y w hw
      by_cases eq : q.1.name = y
      · subst y
        cases same.symm.trans hw
        exact supported.mpr (offered q (by simp))
      · exact before y ((other y eq).symm.trans hw)
    · intro y after w hw
      by_cases eq : q.1.name = y
      · subst y
        cases free.symm.trans hw
      · exact after ((other y eq).trans hw)
    · rintro p hp known
      obtain rfl := List.mem_singleton.mp hp
      exact supported.mp (known same)
  · next w stored =>
    split at assigned
    · next eq =>
      cases assigned
      refine ⟨fun h _ => h,fun _ h => h,?_⟩
      intro p hp known
      obtain rfl := List.mem_singleton.mp hp
      rw [Bool.and_eq_true] at eq
      exact supported.mp ((agrees eq.2).mp (known stored))
    · cases assigned

private theorem captured {qs : List Test}
    (fit : ∀ q ∈ qs, Local allowed q)
    (actions : qs.foldlM (ContextualMatching.Test.action alpha d) a = some b) :
    Records allowed a b qs := by
  induction qs generalizing a with
  | nil =>
    simp at actions
    subst b
    exact ⟨fun h _ => h,fun _ h => h,by simp⟩
  | cons q qs ih =>
    rw [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at actions
    obtain ⟨acc,first,rest⟩ := actions
    have one := capture (fit q (by simp)) first
    have many := ih (fun p h => fit p (.tail _ h)) rest
    refine ⟨?_,fun x h => one.old x (many.old x h),?_⟩
    · intro before offered
      apply many.forward (one.forward before ?_) (fun p hp => offered p (.tail _ hp))
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact offered _ (.head _)
    intro p hp known
    rcases List.mem_cons.mp hp with rfl | mem
    · exact one.read _ (by simp) (many.old _ known)
    · exact many.read p mem known

private theorem solved {qs : List Test} (fit : ∀ q ∈ qs, Local allowed q)
    (answer : ContextualMatching.solve alpha d a qs = some b) : Records allowed a b qs := by
  obtain ⟨actions,check⟩ := ContextualMatching.solve_iff.mp answer
  have inv := captured (allowed := allowed) (fun q h => fit q (List.mem_filter.mp h).1) actions
  refine ⟨fun h hs => inv.forward h (fun q hm => hs q (List.mem_filter.mp hm).1),inv.old,?_⟩
  intro q h known
  cases yes : ContextualMatching.invertible q with
  | true => exact inv.read q (List.mem_filter.mpr ⟨h,yes⟩) known
  | false =>
    obtain ⟨v,xs,y,hv,_,args,applied,same⟩ := check q h yes
    exact (agrees same).mp ((instantiate_iff (fit q h xs args) applied).mp (known hv))

/-! ## The subject and the selected occurrences -/

private structure Row (allowed : String → Prop) (qs : List Test) (keys : List Slot) (P : Prop) : Prop where
  fit : ∀ q ∈ qs, Local allowed q
  keyed : ∀ q ∈ qs, ∃ k, (q.1.name,k) ∈ keys
  within : P ↔ ∀ q ∈ qs, ConstructorsWithin allowed q.2

variable {xs ys : List Test} {keys more : List Slot} {P Q : Prop}

private theorem Row.join (one : Row allowed xs keys P) (two : Row allowed ys more Q) :
    Row allowed (xs ++ ys) (keys ++ more) (P ∧ Q) where
  fit q h := (List.mem_append.mp h).elim (one.fit q) (two.fit q)
  keyed q h := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k,mem⟩ := one.keyed q h
      exact ⟨k,List.mem_append_left _ mem⟩
    · obtain ⟨k,mem⟩ := two.keyed q h
      exact ⟨k,List.mem_append_right _ mem⟩
  within := by rw [one.within,two.within,List.forall_mem_append]

private theorem Row.change (h : Row allowed xs keys P) (same : P ↔ Q) :
    Row allowed xs keys Q := ⟨h.fit,h.keyed,same.symm.trans h.within⟩

private theorem Row.empty (p : P) : Row allowed [] [] P :=
  ⟨by simp,by simp,by simp [p]⟩

open ContextualMatching (align ordered unordered here both)

private theorem Row.single (ok : Uses allowed spec) (x path d t k) :
    Row allowed [(here r spec x path d,t)] [(x,k)] (ConstructorsWithin allowed t) := by
  refine ⟨?_,?_,by simp⟩
  · intro q h args ha
    obtain rfl := List.mem_singleton.mp h
    exact arguments (r := r) ok ha
  · intro q h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨k,.head _⟩

private theorem split_both {L R : ContextualMatching.Choices} {qs}
    (mem : qs ∈ both L R) : ∃ a ∈ L, ∃ b ∈ R, a ++ b = qs := by
  simpa only [both,List.mem_flatMap,List.mem_map] using mem

mutual
private theorem selected (ok : Uses allowed spec) (path : List ℕ) (d : ℕ) (p t : Pattern)
    (has : ConstructorsWithin allowed p) {qs} (hit : qs ∈ align (here r spec) path d p t) :
    Row allowed qs (slots true p) (ConstructorsWithin allowed t) := by
  cases p with
  | fvar n =>
    rw [align] at hit
    obtain rfl := List.mem_singleton.mp hit
    exact Row.single (r := r) ok _ _ _ _ _
  | bvar =>
    cases t <;> simp only [align,List.not_mem_nil] at hit
    split at hit
    · obtain rfl := List.mem_singleton.mp hit
      exact Row.empty (by trivial)
    · contradiction
  | apply c ps =>
    cases t <;> simp only [align,List.not_mem_nil] at hit
    split at hit
    · next eq =>
      obtain rfl := beq_iff_eq.mp eq
      exact (selectedArgs ok path d 0 ps _ has.2 hit).change
        ⟨fun h => ⟨has.1,h⟩,fun h => h.2⟩
    · contradiction
  | lambda hint p =>
    cases t <;> simp only [align,List.not_mem_nil] at hit
    simp only [slots,ConstructorsWithin]
    exact selected ok _ _ p _ has hit
  | multiLambda n hints p =>
    cases t <;> simp only [align,List.not_mem_nil] at hit
    split at hit
    · simp only [slots,ConstructorsWithin]
      exact selected ok _ _ p _ has hit
    · contradiction
  | subst p y =>
    cases t <;> simp only [align,List.not_mem_nil] at hit
    obtain ⟨a,ma,b,mb,rfl⟩ := split_both hit
    exact (selected ok _ _ p _ has.1 ma).join (selected ok _ _ y _ has.2 mb)
  | collection k ps tail =>
    cases t <;> simp only [align,List.not_mem_nil] at hit
    rename_i kind ts rest
    split at hit
    · split at hit
      · cases tail with
        | none =>
          simp only [slots,Option.toList_none,List.map_nil,List.append_nil,ConstructorsWithin]
          exact selectedArgs ok _ _ _ ps ts has hit
        | some n =>
          obtain ⟨a,ma,b,mb,rfl⟩ := split_both hit
          obtain rfl := List.mem_singleton.mp mb
          have row := (selectedArgs ok _ _ _ ps _ has ma).join
            (Row.single (r := r) ok n (path ++ [ps.length]) d
              (.collection k (ts.drop ps.length) none) (some k))
          apply row.change
          simp only [ConstructorsWithin,← append_iff,List.take_append_drop]
      · exact selectedBag ok _ _ _ ps tail _ ts has hit
    · contradiction
termination_by structural p

private theorem selectedArgs (ok : Uses allowed spec) (path : List ℕ) (d i : ℕ) (ps ts : List Pattern)
    (has : ConstructorListWithin allowed ps) {qs}
    (hit : qs ∈ ordered (here r spec) path d i ps ts) :
    Row allowed qs (spine true ps) (ConstructorListWithin allowed ts) := by
  cases ps with
  | nil =>
    cases ts <;> simp only [ordered,List.not_mem_nil] at hit
    obtain rfl := List.mem_singleton.mp hit
    exact Row.empty (by simp)
  | cons p ps =>
    cases ts <;> simp only [ordered,List.not_mem_nil] at hit
    obtain ⟨a,ma,b,mb,rfl⟩ := split_both hit
    exact (selected ok _ _ p _ has.1 ma).join (selectedArgs ok _ _ _ ps _ has.2 mb)
termination_by structural ps

private theorem selectedBag (ok : Uses allowed spec) (path : List ℕ) (d i : ℕ)
    (ps : List Pattern) (tail : Option String) (k : CollType) (ts : List Pattern)
    (has : ConstructorListWithin allowed ps) {qs}
    (hit : qs ∈ unordered (here r spec) path d i ps tail k ts) :
    Row allowed qs (spine true ps ++ tail.toList.map (·,some k))
      (ConstructorListWithin allowed ts) := by
  cases ps with
  | nil =>
    cases tail with
    | none =>
      rw [unordered] at hit
      split at hit
      · next empty =>
        obtain rfl := List.isEmpty_iff.mp empty
        obtain rfl := List.mem_singleton.mp hit
        exact Row.empty (by simp)
      · contradiction
    | some n =>
      rw [unordered] at hit
      obtain rfl := List.mem_singleton.mp hit
      exact Row.single (r := r) ok n _ d (.collection k ts none) (some k)
  | cons p ps =>
    rw [unordered] at hit
    obtain ⟨⟨v,j⟩,member,hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨a,ma,b,mb,rfl⟩ := split_both hit
    obtain ⟨pos,hi,eq⟩ := List.exists_mem_zipIdx'.mp
      (show ∃ x ∈ ts.zipIdx, x = (v,j) from ⟨_,member,rfl⟩)
    have same : pos = j := (Prod.ext_iff.mp eq).2
    subst j
    have val : ts[pos] = v := (Prod.ext_iff.mp eq).1
    subst v
    rw [spine,List.append_assoc]
    exact ((selected ok _ _ p _ has.1 ma).join (selectedBag ok _ _ _ ps tail k _ has.2 mb)).change
      (ConstructorListWithin.perm (List.getElem_cons_eraseIdx_perm hi))
termination_by structural ps
end
/-! ## Reading the same values at their output occurrences -/

private structure Emits (allowed : String → Prop) (a : ScopedRuleMatching.Assignment)
    (keys : List Slot) (P : Prop) : Prop where
  forward : (∀ x, Known allowed a x) → P
  recover : P → ∀ ⦃x k⦄, (x,k) ∈ keys → Known allowed a x

private theorem Emits.join (one : Emits allowed a keys P) (two : Emits allowed a more Q) :
    Emits allowed a (keys ++ more) (P ∧ Q) :=
  ⟨fun h => ⟨one.forward h,two.forward h⟩,
    fun h _ _ mem => (List.mem_append.mp mem).elim (fun m => one.recover h.1 m) (fun m => two.recover h.2 m)⟩

private theorem Emits.change (h : Emits allowed a keys P) (eq : P ↔ Q) :
    Emits allowed a keys Q := ⟨fun k => eq.mp (h.forward k),fun p => h.recover (eq.mpr p)⟩

private theorem Emits.one {v : ContextualValue} {name t} (k : Option CollType)
    (found : lookup a name = some v)
    (supported : ConstructorsWithin allowed v.body ↔ ConstructorsWithin allowed t) :
    Emits allowed a [(name,k)] (ConstructorsWithin allowed t) := by
  refine ⟨fun h => supported.mp (h name found),?_⟩
  intro has x i mem w hw
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp (List.mem_singleton.mp mem)
  cases found.symm.trans hw
  exact supported.mpr has

mutual
private theorem emit (ok : Uses allowed spec) {site path depth} {p t : Pattern}
    (has : ConstructorsWithin allowed p)
    (done : instantiateWith? instantiateBVar r spec d site path depth a p = some t) :
    Emits allowed a (slots false p) (ConstructorsWithin allowed t) := by
  cases p with
  | fvar n =>
    simp only [instantiateWith?,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
    obtain ⟨v,hv,args,supplied,applied⟩ := done
    exact Emits.one none hv (instantiate_iff (arguments ok supplied) applied)
  | bvar =>
    rw [instantiateWith?] at done
    cases done
    exact ⟨fun _ => has,by simp [slots]⟩
  | apply c ps =>
    simp only [instantiateWith?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨ts,hs,rfl⟩ := done
    exact (emitArgs ok has.2 hs).change ⟨fun h => ⟨has.1,h⟩,fun h => h.2⟩
  | lambda hint p | multiLambda arity hints p =>
    simp only [instantiateWith?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨body,sub,rfl⟩ := done
    simp only [slots,ConstructorsWithin]
    exact emit ok has sub
  | subst body arg =>
    simp only [instantiateWith?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨b,hb,x,hx,rfl⟩ := done
    exact ⟨fun h => constructorsWithin_instantiateBVar ((emit ok has.1 hb).forward h)
      ((emit ok has.2 hx).forward h),by simp [slots]⟩
  | collection k ps tail =>
    rw [instantiateWith?,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
    obtain ⟨ts,hs,done⟩ := done
    have parts := emitArgs ok has hs
    cases tail with
    | none =>
      cases done
      simp only [slots,Option.toList_none,List.map_nil,List.append_nil,ConstructorsWithin]
      exact parts
    | some name =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at done
      obtain ⟨v,hv,args,supplied,value,applied,rest⟩ := done
      split at rest <;> try contradiction
      split at rest <;> cases rest
      have output := Emits.one (some k) hv (instantiate_iff (arguments ok supplied) applied)
      exact (parts.join output).change (append_iff ..).symm
termination_by structural p

private theorem emitArgs (ok : Uses allowed spec) {site path depth index} {ps ts : List Pattern}
    (has : ConstructorListWithin allowed ps)
    (done : instantiateArgsWith? instantiateBVar r spec d site path depth a index ps = some ts) :
    Emits allowed a (spine false ps) (ConstructorListWithin allowed ts) := by
  cases ps with
  | nil =>
    rw [instantiateArgsWith?] at done
    cases done
    exact ⟨fun _ => has,by simp [spine]⟩
  | cons p ps =>
    simp only [instantiateArgsWith?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨t,one,ts,many,rfl⟩ := done
    exact (emit ok has.1 one).join (emitArgs ok has.2 many)
termination_by structural ps
end
/-- Repeated captures, non-invertible tests and residual collections
use one assignment. Every captured slot must have a surviving use. -/
theorem instance_iff {s t : Pattern}
    (ok : Uses allowed spec)
    (left : ConstructorsWithin allowed r.left) (right : ConstructorsWithin allowed r.right)
    (survives : slots true r.left ⊆ slots false r.right)
    (hit : a ∈ ContextualMatching.solutions (fun _ => Frame.agrees) r spec d s)
    (out : reduct? r spec d a = some t) :
    ConstructorsWithin allowed s ↔ ConstructorsWithin allowed t := by
  obtain ⟨qs,picked,answer⟩ := List.mem_filterMap.mp hit
  have row := selected ok _ _ _ _ left picked
  have values := solved row.fit answer
  have target := emit ok right out
  constructor
  · intro h
    exact target.forward (values.forward (by simp [Known,lookup]) (row.within.mp h))
  · intro h
    apply row.within.mpr
    intro q mem
    obtain ⟨k,used⟩ := row.keyed q mem
    exact values.read q mem (target.recover h (survives used))

#print axioms instance_iff

/-- Check each declaration at its actual orientation. Arguments count
even if their constructors are invisible in the endpoint patterns. -/
def accepts (alphabet : List String) (r : RewriteRule) : Bool :=
  r.bindings.any fun b => admittedFor r b &&
    b.occurrences.all fun row => checkConstructorListIn alphabet row.arguments

theorem accepts_iff {alphabet : List String} :
    accepts alphabet r ↔ ∃ b, r.bindings = some b ∧ admittedFor r b ∧ Uses (· ∈ alphabet) b := by
  cases h : r.bindings <;>
    simp [accepts,h,Uses,List.all_eq_true,checkConstructorListIn_eq_true_iff]
end Declared
end Mettapedia.GSLT.Compilation.Correctness.RedexSupport
