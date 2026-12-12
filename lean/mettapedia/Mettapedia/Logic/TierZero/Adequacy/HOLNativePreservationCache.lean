module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationGrowth
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphIngress
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceBinding

/-! # Resuming the checked HOL metadata pass at its verified frontier

The accumulated summary array is retained. The kernel proves that resuming on
new rows yields exactly the cold checker's result for the resulting graph.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation
open HOLNativeTermGraph HOLNativeTermGraph.SummaryChecker

private theorem row_later (e : Extends g h) (a : Array Summary) (n : TermNode)
    (ok : rowSummary g a n = some s) : rowSummary h a n = some s := by
  obtain ⟨key,ty,need⟩ := n
  cases key with
  | const _ t | free _ t | bound _ t =>
    by_cases valid : t < g.types.size
    · simpa [rowSummary,valid,lt_of_lt_of_le valid e.types_size_le] using ok
    · simp [rowSummary,valid] at ok
  | app f x =>
    obtain ⟨l,lf,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,rx,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨t,shape,tail⟩ := Option.bind_eq_some_iff.mp tail
    simp only [rowSummary,lf,rx,e.types shape,Option.bind_eq_bind,Option.bind_some]
    simpa [e.ops] using tail
  | lam d b =>
    obtain ⟨body,rb,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,live,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨witness,inner,tail⟩ := Option.bind_eq_some_iff.mp tail
    cases witness
    obtain ⟨_,shape,done⟩ := Option.bind_eq_some_iff.mp tail
    have dLive : d < g.types.size := by simpa [guard] using live
    have arr : g.types[ty]? = some (.op g.ops.fnOp [d,body.ty]) := by simpa [guard] using shape
    apply Option.bind_eq_some_iff.mpr ⟨body,rb,?_⟩
    apply Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,lt_of_lt_of_le dLive e.types_size_le],?_⟩
    apply Option.bind_eq_some_iff.mpr ⟨(),inner,?_⟩
    apply Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,e.types arr,e.ops],done⟩

private theorem plainStep_later (e : Extends g h) {a b : Array Summary} (ok : plainStep g a = some b) :
    plainStep h a = some b := by
  obtain ⟨row,r,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,formed,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,valid,done⟩ := Option.bind_eq_some_iff.mp tail
  have good : rowOK g row s := by simpa [guard] using valid
  have later : rowOK h row s := ⟨good.1,good.2.1,lt_of_lt_of_le good.2.2.1 e.types_size_le,good.2.2.2⟩
  simpa [plainStep,e.terms r,row_later e _ _ formed,guard,later] using done

private theorem plainRun_later (e : Extends g h) (n : Nat) {a b : Array Summary}
    (ok : plainRun g n a = some b) : plainRun h n a = some b := by
  induction n generalizing a with
  | zero => exact ok
  | succ n ih =>
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨mid,plainStep_later e head,ih tail⟩

private theorem run_add (g : Graph) (n m : Nat) (a : Array Summary) :
    plainRun g (n+m) a = (plainRun g n a).bind (plainRun g m) := by
  induction n generalizing a with
  | zero => simp [plainRun]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [plainRun]
    cases plainStep g a <;> simp [ih]

private theorem cold_data {g : Graph} (ok : checkTerms g = some summaries) :
    checkTypeKeys g = true ∧ plainRun g g.terms.size #[] = some summaries ∧ summaries.size = g.terms.size := by
  obtain ⟨_,keys,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,ran,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,sz,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj ret
  exact ⟨((Bool.and_eq_true_iff.mp (guard_true keys)).1),ran,guard_true sz⟩

private def EarlierPrefix (g : Graph) (count : Nat) : Prop :=
  ∀ i, i < count → ∀ n, g.terms[i]? = some n → ∀ j ∈ HOLNativeInference.children n.key, j < i

private theorem next_earlier {g : Graph} {a b : Array Summary} (ok : plainStep g a = some b)
    (earlier : EarlierPrefix g a.size) : EarlierPrefix g b.size := by
  obtain ⟨node,r,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,form,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj done
  intro i lt n read j member
  by_cases old : i < a.size
  · exact earlier i old n read j member
  · have eq : i = a.size := by simp at lt; omega
    subst i
    have nodeEq := Option.some.inj (read.symm.trans r)
    subst n
    obtain ⟨k,ty,sz⟩ := node
    cases k <;> simp [HOLNativeInference.children] at member
    case app f x =>
      obtain ⟨_,lf,tail⟩ := Option.bind_eq_some_iff.mp form
      obtain ⟨_,rx,_⟩ := Option.bind_eq_some_iff.mp tail
      rcases member with rfl | rfl
      · exact (Array.getElem?_eq_some_iff.mp lf).1
      · exact (Array.getElem?_eq_some_iff.mp rx).1
    case lam d b =>
      obtain ⟨_,rb,_⟩ := Option.bind_eq_some_iff.mp form
      subst j; exact (Array.getElem?_eq_some_iff.mp rb).1

private theorem run_earlier {g : Graph} {a b : Array Summary} (n : Nat) (ok : plainRun g n a = some b)
    (prev : EarlierPrefix g a.size) : EarlierPrefix g b.size := by
  induction n generalizing a with
  | zero => cases ok; exact prev
  | succ n ih =>
    obtain ⟨m,step,tail⟩ := Option.bind_eq_some_iff.mp ok
    exact ih tail (next_earlier step prev)

/-- Only the summary array is stored at runtime. The graph is the index;
the original evidence for the complete submitted named table is immutable. -/
structure Cache (g : Graph) where
  rows : Array Summary
  checked : checkTerms g = some rows
  names : ∀ τ κ, FaithfulTypes g τ → NamedWF g τ κ

def Cache.admitted {g : Graph} {s : Array Summary} (ok : admitSyntax g = some s) : Cache g where
  rows := s
  checked := ((admitSyntax_iff ..).mp ok).1
  names := fun _ _ f => checkNamed_sound ((admitSyntax_iff ..).mp ok).2.1 f

theorem Cache.earlier (s : Cache g) : HOLNativeInference.EarlierTerms g := by
  obtain ⟨_,full,size⟩ := cold_data s.checked
  have all := run_earlier _ full (by simp [EarlierPrefix])
  intro i n read
  exact all i (size ▸ (Array.getElem?_eq_some_iff.mp read).1) n read

def extraTypes (base : Nat) (g : Graph) : Bool :=
  (List.range' base (g.types.size-base)).all (fun i => (g.types[i]?).any (typeRowOK g.ops i))

private theorem typeKeys_later (wrote : Interns g h) (clean : Canonical g) (old : checkTypeKeys g = true)
    (new : extraTypes g.types.size h = true) : checkTypeKeys h = true := by
  obtain ⟨bits,prior⟩ := Bool.and_eq_true_iff.mp old
  have reserved := (Bool.and_eq_true_iff.mp bits).1
  have keys := (wrote.unique clean).types
  apply Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simpa [wrote.grows.ops] using reserved,decide_eq_true keys⟩,?_⟩
  apply List.all_eq_true.mpr
  intro i inside
  have bound := List.mem_range.mp inside
  by_cases oldId : i < g.types.size
  · have read := Array.getElem?_eq_getElem (xs := g.types) oldId
    have earlier := List.all_eq_true.mp prior i (List.mem_range.mpr oldId)
    simpa [read,wrote.grows.types read,wrote.grows.ops] using earlier
  · exact List.all_eq_true.mp new i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

theorem checked_later {g h : Graph} (wrote : Interns g h) (s : Cache g)
    (types : extraTypes g.types.size h = true)
    (run : plainRun h (h.terms.size-g.terms.size) s.rows = some rows)
    (size : rows.size = h.terms.size) : checkTerms h = some rows := by
  have canonical := (checkTerms_spec s.checked).1
  obtain ⟨oldKeys,trace,_⟩ := cold_data s.checked
  have prefixRun := plainRun_later wrote.grows _ trace
  have len : g.terms.size + (h.terms.size-g.terms.size) = h.terms.size := by
    have := wrote.grows.terms_size_le; omega
  have full := run_add h g.terms.size (h.terms.size-g.terms.size) #[]
  rw [len,prefixRun] at full
  have all : plainRun h h.terms.size #[] = some rows := full.trans run
  have typeOK := typeKeys_later wrote canonical oldKeys types
  simp [checkTerms,typeOK,(wrote.unique canonical).terms,all,size]

theorem retainNames (wrote : Interns g h) (s : Cache g) : ∀ τ κ, FaithfulTypes h τ → NamedWF h τ κ := by
  intro τ κ faithful i n read
  have fromOld : g.named[i]? = some n := wrote.names ▸ read
  obtain ⟨t,nt,ct⟩ := s.names τ κ (fun a b la lb =>
    faithful a b (lt_of_lt_of_le la wrote.grows.types_size_le) (lt_of_lt_of_le lb wrote.grows.types_size_le)) i n fromOld
  exact ⟨t,nt.later wrote.grows (fun _ _ old => wrote.names ▸ old),ct.later wrote.grows⟩

/-- Validate precisely the appended type and term rows, with all previous
summaries available for indexing. A failed stage publishes no new cache. -/
def Cache.extend (s : Cache g) (h : Graph) (wrote : Interns g h) : Option (Cache h) := do
  if types : extraTypes g.types.size h then
    match ran : plainRun h (h.terms.size-g.terms.size) s.rows with
    | none => none
    | some rows =>
      if size : rows.size = h.terms.size then
        return ⟨rows,checked_later wrote s types ran size,retainNames wrote s⟩
      else none
  else none

/-- The suffix validator accepts exactly the reachable intern extensions
accepted by the full cold checker, with the identical complete summary bank. -/
theorem Cache.extend_exact (s : Cache g) (h : Graph) (wrote : Interns g h) :
    (s.extend h wrote).map (·.rows) = checkTerms h := by
  cases checked : checkTerms h with
  | none =>
    cases result : s.extend h wrote with
    | none => rfl
    | some c => have impossible := c.checked; rw [checked] at impossible; contradiction
  | some rows =>
    obtain ⟨typeOK,full,size⟩ := cold_data checked
    have suffixTypes : extraTypes g.types.size h = true := by
      apply List.all_eq_true.mpr
      intro i member
      have limits := List.mem_range'_1.mp member
      have le := wrote.grows.types_size_le
      exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp typeOK).2 i (List.mem_range.mpr (by omega))
    have previous := plainRun_later wrote.grows _ (cold_data s.checked).2.1
    have len : g.terms.size + (h.terms.size-g.terms.size) = h.terms.size := by
      have := wrote.grows.terms_size_le; omega
    have suffix := run_add h g.terms.size (h.terms.size-g.terms.size) #[]
    rw [len,full,previous] at suffix
    have ran : plainRun h (h.terms.size-g.terms.size) s.rows = some rows := suffix.symm
    unfold Cache.extend
    split <;> try contradiction
    split
    · rename_i missing; rw [ran] at missing; contradiction
    · rename_i r got; cases Option.some.inj (got.symm.trans ran)
      simp [size]

/-- Row-validation counts add across intermediate banks. This counts summary
checks, independently of the cost of the primitive's own lookup or algorithm. -/
theorem validation_count {g h k : Graph} (a : Interns g h) (b : Interns h k) :
    (h.terms.size-g.terms.size) + (k.terms.size-h.terms.size) = k.terms.size-g.terms.size := by
  have := a.grows.terms_size_le; have := b.grows.terms_size_le; omega

/-- Reusing the same type/term banks after installing a checked named key
needs no summary update. A builder supplies the proof of that name's meaning. -/
def Cache.reframe (s : Cache g) (h : Graph) (ops : g.ops = h.ops) (tys : g.types = h.types)
    (terms : g.terms = h.terms) (names : ∀ τ κ, FaithfulTypes h τ → NamedWF h τ κ) : Cache h where
  rows := s.rows
  names := names
  checked := by
    have e : Extends g h := ⟨ops,fun read => tys ▸ read,fun read => terms ▸ read⟩
    obtain ⟨keys,prefixRun,size⟩ := cold_data s.checked
    have newKeys : checkTypeKeys h = true := by simpa [checkTypeKeys,ops,tys] using keys
    have keyClean := (checkTerms_spec s.checked).1.terms
    have newTrace := plainRun_later e _ prefixRun
    rw [terms] at newTrace size keyClean
    simp [checkTerms,newKeys,keyClean,newTrace,size]

def start (g : Graph) : Option (Cache g) :=
  match ok : admitSyntax g with
  | none => none
  | some _ => some (Cache.admitted ok)

theorem start_iff (g : Graph) : (start g).isSome = (admitSyntax g).isSome := by
  unfold start; split <;> simp_all

end Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation
