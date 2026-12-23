module

public import Mettapedia.GSLT.Causality.ResourceSequence
public import Mettapedia.GSLT.Causality.ResourceWaves

/-!
# Compiling an ordered resource dialogue into a single wave demand

Reads do not consume their reply; takes do. The compiled demand
requires one extra occurrence precisely for a read following the
last take of that value. No result becomes public between requests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.ResourceInteraction

universe u

inductive Request (R : Type u) where
  | look (r : R)
  | spend (r : R)
  deriving DecidableEq

namespace Request
variable {R : Type u}

inductive Step : Request R → Multiset R → Multiset R → Prop
  | look (r : R) (M : Multiset R) : r ∈ M → Step (.look r) M M
  | spend (r : R) (M : Multiset R) : Step (.spend r) ({r} + M) M

def Runs : List (Request R) → Multiset R → Multiset R → Prop
  | [],M,N => N = M
  | q::qs,M,N => ∃ U, Step q M U ∧ Runs qs U N

variable [DecidableEq R]

def precede : Request R → WaveDemand R → WaveDemand R
  | .spend x,p => ⟨{x}+p.consume,p.read⟩
  | .look x,p =>
    if x ∈ p.consume ∨ x ∈ p.read then p else ⟨p.consume,{x}+p.read⟩

def compile (qs : List (Request R)) := qs.foldr precede WaveDemand.empty

def span (p : WaveDemand R) : Boundary R := ⟨p.consume+p.read,p.read⟩

theorem look_exact (x : R) (p : WaveDemand R) (M N : Multiset R) :
    (span (precede (.look x) p)).Runs M N ↔ x ∈ M ∧ (span p).Runs M N := by
  rw [precede]
  split
  · rename_i h
    refine ⟨fun run => ⟨?_,run⟩,And.right⟩
    obtain ⟨f,rfl,_⟩ := run
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr h))
  · rename_i unused
    constructor
    · rintro ⟨f,rfl,rfl⟩
      refine ⟨?_,{x}+f,?_,?_⟩ <;> simp only [span]
      · simp
      · ac_rfl
      · ac_rfl
    · rintro ⟨present,f,rfl,rfl⟩
      have here : x ∈ f :=
        (Multiset.mem_add.mp present).resolve_left (fun bad => unused (Multiset.mem_add.mp bad))
      obtain ⟨rest,h⟩ := Multiset.exists_cons_of_mem here
      rw [h,← Multiset.singleton_add]
      refine ⟨rest,?_,?_⟩ <;> simp only [span] <;> ac_rfl

theorem precede_iff (q : Request R) (p : WaveDemand R) (M N : Multiset R) :
    (span (precede q p)).Runs M N ↔ ∃ U, Step q M U ∧ (span p).Runs U N := by
  cases q with
  | look x =>
    rw [look_exact]
    constructor
    · rintro ⟨h,run⟩
      exact ⟨_,.look _ _ h,run⟩
    · rintro ⟨u,h,run⟩
      cases h with | look _ _ haveX => exact ⟨haveX,run⟩
  | spend x =>
    constructor
    · rintro ⟨f,rfl,rfl⟩
      simp only [span,precede,add_assoc]
      exact ⟨_,.spend _ _,f,add_assoc _ _ _ |>.symm,rfl⟩
    · rintro ⟨u,h,run⟩
      cases h
      obtain ⟨f,rfl,rfl⟩ := run
      exact ⟨f,by simp [span,precede,add_assoc],rfl⟩

theorem compile_iff (qs : List (Request R)) (M N : Multiset R) :
    (span (compile qs)).Runs M N ↔ Runs qs M N := by
  induction qs generalizing M with
  | nil => simp [compile,span,WaveDemand.empty,Boundary.Runs,Runs]
  | cons q qs ih =>
    change (span (precede q (compile qs))).Runs M N ↔ _
    simp only [precede_iff,ih,Runs]

theorem fits_iff (qs : List (Request R)) (M : Multiset R) :
    (compile qs).Fits M ↔ ∃ N, Runs qs M N := by
  change (span (compile qs)).need ≤ M ↔ _
  rw [← Boundary.least]
  simp only [compile_iff]

omit [DecidableEq R] in
theorem append (xs ys : List (Request R)) (M N : Multiset R) :
    Runs (xs ++ ys) M N ↔ ∃ U, Runs xs M U ∧ Runs ys U N := by
  induction xs generalizing M with
  | nil => simp [Runs]
  | cons q qs ih =>
    simp only [List.cons_append,Runs,ih]
    constructor
    · rintro ⟨u,i,v,j,k⟩
      exact ⟨v,⟨u,i,j⟩,k⟩
    · rintro ⟨v,⟨u,i,j⟩,k⟩
      exact ⟨u,i,v,j,k⟩

theorem compile_append (xs ys : List (Request R)) :
    span (compile (xs ++ ys)) = (span (compile xs)).seq (span (compile ys)) := by
  apply Boundary.ext
  intro M N
  simp only [Boundary.seq_iff,compile_iff,append]

theorem consumed (qs : List (Request R)) (x : R) :
    x ∈ (compile qs).consume ↔ spend x ∈ qs := by
  induction qs with
  | nil => simp [compile,WaveDemand.empty]
  | cons q qs ih =>
    change x ∈ (precede q (compile qs)).consume ↔ _
    cases q with
    | look y => rw [precede]; split <;> simp [ih]
    | spend y => simp [precede,ih]

theorem durable (qs : List (Request R)) :
    (compile qs).read.Nodup := by
  induction qs with
  | nil => simp [compile,WaveDemand.empty]
  | cons q qs ih =>
    change (precede q (compile qs)).read.Nodup
    cases q with
    | look x =>
      rw [precede]
      split
      · exact ih
      · rename_i h; simp [ih,not_or.mp h |>.2]
    | spend y => exact ih

/-- The suffix after the selected read must not spend that resource.
Other reads, including reads of the same copy, need not be last. -/
def Held (x : R) (qs : List (Request R)) :=
  ∃ before after, qs = before ++ look x :: after ∧ spend x ∉ after

omit [DecidableEq R] in
theorem held_cons (x : R) (q : Request R) (qs : List (Request R)) :
    Held x (q::qs) ↔ (q = look x ∧ spend x ∉ qs) ∨ Held x qs := by
  constructor
  · rintro ⟨_|⟨a,bs⟩,ys,h,ok⟩
    · simp only [List.nil_append,List.cons.injEq] at h
      exact .inl ⟨h.1,h.2.symm ▸ ok⟩
    · exact .inr ⟨bs,ys,(List.cons.inj h).2,ok⟩
  · rintro (⟨rfl,h⟩|⟨xs,ys,rfl,h⟩)
    · exact ⟨[],_,rfl,h⟩
    · exact ⟨q::xs,ys,rfl,h⟩

theorem read_iff (qs : List (Request R)) (x : R) :
    x ∈ (compile qs).read ↔ Held x qs := by
  induction qs with
  | nil => simp [compile,WaveDemand.empty,Held]
  | cons q qs ih =>
    change x ∈ (precede q (compile qs)).read ↔ _
    rw [held_cons,← ih,← consumed]
    cases q with
    | spend y => simp [precede]
    | look y =>
      rw [precede]
      by_cases same : x = y
      · subst y
        split <;> simp <;> grind
      · split <;> simp [same,Ne.symm same]

omit [DecidableEq R] in
theorem span_injective : Function.Injective (span (R := R)) := by
  intro p q eq
  have r : p.read = q.read := congrArg Boundary.leave eq
  have c : p.consume + p.read = q.consume + q.read := congrArg Boundary.need eq
  rw [r] at c
  exact WaveDemand.ext (add_right_cancel c) r

theorem same_iff (xs ys : List (Request R)) :
    compile xs = compile ys ↔ ∀ M N, Runs xs M N ↔ Runs ys M N := by
  constructor
  · intro h M N
    rw [← compile_iff,← compile_iff,h]
  · intro h
    apply span_injective
    apply Boundary.ext
    simpa only [compile_iff] using h

/-- Order matters even when the response values are identical. -/
theorem one_copy (x : R) :
    Runs [.look x,.spend x] {x} 0 ∧ ¬ Runs [.spend x,.look x] {x} 0 := by
  rw [← compile_iff,← compile_iff]
  simp [compile,precede,WaveDemand.empty,span,Boundary.Runs]

end Request

end Mettapedia.GSLT.Causality.ResourceInteraction
