module

public import Mettapedia.OSLF.Framework.RhoScopeGradeSeparation
public import Mettapedia.OSLF.Framework.RhoScopeExpressionLaws
public import Mettapedia.OSLF.Syntax.RhoScopedConstructorInventory

/-!
# Disjoint scopes can share description data

Two different channels have the same binary suffix. Three fixed
instructions describe a send on either channel or both sends carrying
that suffix. The tags have equal cost. The suffix is supplied once
in the joint instruction and once in each separate description.

The comparison is over all expressions in one fixed positive scope
language, including recursively defined predicates. The lower bound
for an individual scope follows by induction on its expression, using
a pre-fixed point which excludes the particular name. The two process
scopes are nonempty singletons with separate channels and unique halves.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.RhoScopeSharedDescription

open Mettapedia.OSLF.Binding RhoSchema RhoQuotationClassFibres RhoScopedParallelInventory
open RhoScopedScopeDecomposition RhoFiniteQuotationOrigins RhoScopedNameSeparatedDecomposition
open RhoIntrinsicReadback RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoSchema.IntrinsicEncoding
open RhoScopeExpression RhoScopeExpressionCode RhoScopeExpressionDecomposition
open RhoScopeBinaryDescription KolmogorovComplexity
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Context
open Mettapedia.OSLF.MeTTaIL.Syntax

/-- Counting the supplied symbols, including the atomic prices, is
exactly additive for the two quoted scopes. -/
theorem supplied_length {Atom : Type*} (cost : Atom → Nat)
    (left right : Expression Atom .pr) :
    Expression.description cost (.quote (.par left right)) =
      Expression.description cost (.quote left) + Expression.description cost (.quote right) := by
  simp only [Expression.description]
  omega

theorem classified_membership {Γ : Ctx sig} {Atom : Type*}
    (interpret : Atom → Process Γ → Prop) (ρ : Environment Γ)
    (first second : Expression Atom .pr)
    [DecidablePred (reading interpret ρ first)] [DecidablePred (reading interpret ρ second)]
    {classify : Prime Γ → Bool}
    (left : LeftSupported classify (reading interpret ρ first))
    (right : RightSupported classify (reading interpret ρ second)) (n : Name Γ) :
    reading interpret ρ (.quote (.par first second)) n ↔
      (RhoScopedOriginDecision.classified classify
        (reading interpret ρ first) (reading interpret ρ second) n).Nonempty := by
  rw [reading_quote_parallel]
  exact RhoScopedOriginDecision.membership_iff left right n

inductive Label
  | one (side : Bool) (bits : List Bool)
  | both (bits : List Bool)
  deriving DecidableEq

def code : AtomCode Label where
  encode
    | .one side bits => false :: side :: bits
    | .both bits => true :: false :: bits
  decode
    | false :: side :: bits => some (.one side bits)
    | true :: false :: bits => some (.both bits)
    | _ => none
  roundtrip l := by cases l <;> rfl

theorem output_exposed (n : Name []) (p : Process []) : Exposed (outputClass n p) := by
  rw [Exposed,encode_output]
  rfl

theorem output_size (n : Name []) (p : Process []) : (read (outputClass n p)).card = 1 := by
  have eq := congrArg Multiset.card (values_read (outputClass n p))
  simpa only [values,Multiset.card_map,output_components,Multiset.card_singleton] using eq

theorem output_injective {a b : Name []} {p q : Process []}
    (h : outputClass a p = outputClass b q) : a = b ∧ p = q := by
  have eq := congrArg encodeEquationClass h
  rw [encode_output,encode_output] at eq
  have parts := outputPattern_injective [] eq
  exact ⟨congrArg Prod.fst parts,congrArg Prod.snd parts⟩

def bitName (b : Bool) := if b then quote visible else quote (zero [])

theorem bitName_injective : Function.Injective bitName := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (RhoScopeQuotientControls.quoted_output_not_null h.symm).elim
  · exact (RhoScopeQuotientControls.quoted_output_not_null h).elim
  · rfl

def word : List Bool → Process []
  | [] => zero []
  | b :: bs => outputClass (bitName b) (word bs)

theorem word_injective : Function.Injective word := by
  intro a b eq
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs =>
      have card := congrArg (fun p => (read p).card) eq
      rw [word, word, read_zero, Multiset.card_zero, output_size] at card
      cases card
  | cons a as ih =>
    cases b with
    | nil =>
      have card := congrArg (fun p => (read p).card) eq
      rw [word, word, read_zero, Multiset.card_zero, output_size] at card
      cases card
    | cons b bs =>
      simp only [word] at eq
      obtain ⟨names,payloads⟩ := output_injective eq
      exact congrArg₂ List.cons (bitName_injective names) (ih payloads)

def channel (b : Bool) (bits : List Bool) := quote (word (b :: bits))

def send (b : Bool) (bits : List Bool) := outputClass (channel b bits) (zero [])

theorem channel_injective {a b : Bool} {xs ys : List Bool}
    (eq : channel a xs = channel b ys) : a = b ∧ xs = ys := by
  have same := quote_injective_on_exposed (first := word (a :: xs)) (second := word (b :: ys))
    (output_exposed _ _) (output_exposed _ _) eq
  exact List.cons.inj (word_injective same)

theorem quote_send_injective {a b : Bool} {xs ys : List Bool}
    (eq : quote (send a xs) = quote (send b ys)) : a = b ∧ xs = ys := by
  have same := quote_injective_on_exposed (output_exposed _ _) (output_exposed _ _) eq
  exact channel_injective (output_injective same).1

def meaning : Label → Process []
  | .one b bits => send b bits
  | .both bits => join (send false bits) (send true bits)

def atoms (l : Label) (p : Process []) := p = meaning l
def env : Environment [] := fun _ _ => False
def part (b : Bool) (bits : List Bool) : Process [] → Prop := atoms (.one b bits)
abbrev named (b : Bool) (bits : List Bool) : Name [] → Prop :=
  reading atoms env (.quote (.atom (.one b bits)))

theorem separate (bits : List Bool) : NameSeparated (part false bits) (part true bits) := by
  rintro p q rfl rfl
  change Disjoint (channelSupport (outputClass (channel false bits) (zero [])))
    (channelSupport (outputClass (channel true bits) (zero [])))
  rw [channelSupport,channelSupport,encode_output,encode_output]
  simp only [outputPattern, freeNames]
  apply Set.disjoint_singleton.mpr
  intro same
  have eq := canonical_encoding_injective [] Srt.nm same
  cases (channel_injective eq).1

theorem named_iff (b : Bool) (bits : List Bool) (n : Name []) :
    named b bits n ↔ n = quote (send b bits) := by
  change (∃ p, p = send b bits ∧ quote p = n) ↔ _
  constructor
  · rintro ⟨_,rfl,rfl⟩
    rfl
  · rintro rfl
    exact ⟨_,rfl,rfl⟩

theorem names_disjoint (bits : List Bool) (n : Name []) :
    ¬ (named false bits n ∧ named true bits n) := by
  rw [named_iff,named_iff]
  rintro ⟨rfl,same⟩
  cases (quote_send_injective same).1

theorem unique (bits : List Bool) {n : Name []}
    (h : Composite (part false bits) (part true bits) n) :
    ∃! pair, RhoScopedOriginDecision.Admitted (part false bits) (part true bits) n pair := by
  obtain ⟨p,q,hp,hq,eq⟩ := h
  refine ⟨(p,q),⟨hp,hq,eq⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv,_⟩
  exact Prod.ext (Eq.trans hu hp.symm) (Eq.trans hv hq.symm)

def allowed (b : Bool) (bits : List Bool) :
    {s : Srt} → TermQ rhoSourceE [] s → Prop
  | .nm,n => n ≠ quote (send b bits)
  | .pr,p => 0 < (read p).card ∧ quote p ≠ quote (send b bits)

theorem join_allowed (b : Bool) (bits : List Bool) {p q : Process []}
    (first : 0 < (read p).card) (second : 0 < (read q).card) :
    allowed b bits (join p q) := by
  have size : 1 < (read (join p q)).card := by
    rw [read_join,Multiset.card_add]
    omega
  refine ⟨Nat.lt_trans Nat.zero_lt_one size,?_⟩
  intro same
  have eq := quote_injective_on_exposed (exposed_join_of_nonempty first second)
    (output_exposed _ _) same
  rw [eq, output_size] at size
  exact Nat.lt_irrefl _ size

theorem atom_allowed (b : Bool) (bits : List Bool) {l : Label} (other : l ≠ .one b bits) :
    allowed b bits (meaning l) := by
  cases l with
  | both _ =>
    apply join_allowed <;> rw [send,output_size] <;> exact Nat.zero_lt_one
  | one c ys =>
    refine ⟨by rw [meaning,send,output_size]; exact Nat.zero_lt_one,?_⟩
    intro same
    obtain ⟨rfl,rfl⟩ := quote_send_injective same
    exact other rfl

/-- The omitted label cannot be synthesized from a parallel pair, a
name binder, a suspension or arbitrarily many unfoldings of a fixed
point. This uses all constructors of the positive scope language. -/
theorem absent_label (b : Bool) (bits : List Bool) {sort : Srt} (e : Expression Label sort)
    (missing : Instruction.atom (.one b bits) ∉ encode e) :
    ∀ (ρ : Environment []), (∀ i n, ρ i n → allowed b bits n) →
      ∀ p, reading atoms ρ e p → allowed b bits p := by
  induction e with
  | atom label =>
    intro ρ _ p ok
    change p = meaning label at ok
    subst p
    exact atom_allowed b bits fun same => missing (by simp [encode,same])
  | var i =>
    intro ρ safe n member
    exact safe i n member
  | or first second ih₁ ih₂ =>
    simp only [encode, List.mem_append, List.mem_singleton] at missing
    intro ρ safe p member
    change reading atoms ρ first p ∨ reading atoms ρ second p at member
    rcases member with inFirst | inSecond
    · exact ih₁ (fun h => missing (.inl (.inl h))) ρ safe p inFirst
    · exact ih₂ (fun h => missing (.inl (.inr h))) ρ safe p inSecond
  | quote process ih =>
    intro ρ safe n member
    change ∃ p, reading atoms ρ process p ∧ quote p = n at member
    obtain ⟨p,h,rfl⟩ := member
    have smaller : Instruction.atom (.one b bits) ∉ encode process :=
      fun h => missing (List.mem_append_left _ h)
    exact (ih smaller ρ safe p h).2
  | drop name ih =>
    intro ρ safe p member
    change ∃ n, reading atoms ρ name n ∧ drop n = p at member
    obtain ⟨n,h,rfl⟩ := member
    have smaller : Instruction.atom (.one b bits) ∉ encode name :=
      fun h => missing (List.mem_append_left _ h)
    refine ⟨?_,?_⟩
    · have eq := congrArg Multiset.card (values_read (drop n))
      rw [values,Multiset.card_map,drop_components,Multiset.card_singleton] at eq
      exact Nat.zero_lt_one.trans_eq eq.symm
    · rw [quote_drop]
      exact ih smaller ρ safe n h
  | par first second ih₁ ih₂ =>
    intro ρ safe p member
    change ∃ a c, reading atoms ρ first a ∧ reading atoms ρ second c ∧ join a c = p at member
    obtain ⟨a,c,inFirst,inSecond,rfl⟩ := member
    rw [encode, List.mem_append, List.mem_append] at missing
    exact join_allowed b bits
      (ih₁ (fun h => missing (.inl (.inl h))) ρ safe a inFirst).1
      (ih₂ (fun h => missing (.inl (.inr h))) ρ safe c inSecond).1
  | mu body ih =>
    intro ρ safe
    have smaller : Instruction.atom (.one b bits) ∉ encode body :=
      fun h => missing (List.mem_append_left _ h)
    apply RhoScopeExpressionLaws.mu_induction atoms body ρ (allowed b bits (s := Srt.nm))
    apply ih smaller
    intro i n member
    cases i with
    | zero => exact member
    | succ i => exact safe i n member

theorem pays_for_instruction (l : Label) {program : List (Instruction Label)}
    (used : Instruction.atom l ∈ program) :
    (cell code (.atom l)).length ≤ (stream code program).length := by
  induction program with
  | nil => cases used
  | cons hd tl ih =>
    change _ ≤ (cell code hd ++ stream code tl).length
    rw [List.length_append]
    rcases List.mem_cons.mp used with eq | later
    · subst hd
      exact Nat.le_add_right _ _
    · exact (ih later).trans (Nat.le_add_left _ _)

def rate (bits : List Bool) :=
  3 + (bits.length + 2 + 2 * (binaryBits (bits.length + 2)).length + 1)

theorem one_length (b : Bool) (bits : List Bool) :
    (cell code (.atom (.one b bits))).length = rate bits := by
  simp [rate,cell,code,e2encode_length,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  omega

theorem joint_length (bits : List Bool) :
    (encodeBinary code (.quote (.atom (.both bits)))).length = rate bits + 3 := by
  simp [encodeBinary,encode,stream,rate,cell,code,e2encode_length,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  omega

theorem lower (b : Bool) (bits : List Bool) {s : Srt}
    (predicate : TermQ rhoSourceE [] s → Prop) (desc : Describable atoms env predicate)
    (p : TermQ rhoSourceE [] s) (member : predicate p) (denied : ¬ allowed b bits p) :
    rate bits ≤ minimum atoms env code predicate := by
  obtain ⟨e,den,len⟩ := minimum_realized atoms env code desc
  rw [← len,← one_length b]
  apply pays_for_instruction
  by_contra missing
  apply denied
  apply absent_label _ _ _ missing env (fun _ _ h => False.elim h) p
  rw [den]
  exact member

theorem part_minimum (b : Bool) (bits : List Bool) :
    minimum atoms env code (part b bits) = rate bits := by
  have represents : reading atoms env (.atom (.one b bits)) = part b bits := rfl
  apply Nat.le_antisymm
  · have upper := minimum_le_supplied_description atoms env code (.atom (.one b bits))
    rw [← represents,← one_length b]
    simpa only [encodeBinary,encode,stream,List.flatMap_cons,List.flatMap_nil,List.append_nil] using upper
  · exact lower b bits _ ⟨_,represents⟩ (send b bits) rfl (fun valid => valid.2 rfl)

theorem name_minimum_lower (b : Bool) (bits : List Bool) :
    rate bits ≤ minimum atoms env code (named b bits) :=
  lower b bits _ ⟨.quote (.atom (.one b bits)),rfl⟩ _
    ((named_iff b bits _).mpr rfl) (fun excluded => excluded rfl)

abbrev joint (bits : List Bool) := Composite (part false bits) (part true bits)

theorem represents_joint (bits : List Bool) :
    reading atoms env (.quote (.atom (.both bits))) = joint bits := by
  funext n
  apply propext
  change (∃ p, p = join (send false bits) (send true bits) ∧ quote p = n) ↔
    ∃ p q, p = send false bits ∧ q = send true bits ∧ quote (join p q) = n
  constructor
  · rintro ⟨_,rfl,h⟩
    exact ⟨_,_,rfl,rfl,h⟩
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact ⟨_,rfl,h⟩

theorem joint_upper (bits : List Bool) :
    minimum atoms env code (joint bits) ≤ rate bits + 3 := by
  rw [← represents_joint,← joint_length]
  exact minimum_le_supplied_description _ _ _ _

theorem observed (bits : List Bool) : joint bits (quote (join (send false bits) (send true bits))) :=
  ⟨_,_,rfl,rfl,rfl⟩

/-- In a single fixed code, no additive lower constant works. This
holds whether one charges the parts as process predicates or as their
quoted name extensions. Every part and composite has a witness. -/
theorem unbounded_saving (overhead : ℕ) :
    ∃ bits,
      NameSeparated (part false bits) (part true bits) ∧
      (∀ n, ¬ (named false bits n ∧ named true bits n)) ∧
      (∃ n, joint bits n) ∧
      (∀ n, joint bits n →
        ∃! pair, RhoScopedOriginDecision.Admitted (part false bits) (part true bits) n pair) ∧
      minimum atoms env code (joint bits) + overhead <
        minimum atoms env code (part false bits) + minimum atoms env code (part true bits) ∧
      minimum atoms env code (joint bits) + overhead <
        minimum atoms env code (named false bits) + minimum atoms env code (named true bits) := by
  let bits := List.replicate overhead false
  refine ⟨bits,separate bits,names_disjoint bits,⟨_,observed bits⟩,fun _ => unique bits,?_⟩
  have long : overhead + 3 < rate bits := by
    simp only [rate,bits,List.length_replicate]
    omega
  have cheaper := joint_upper bits
  have left := name_minimum_lower false bits
  have right := name_minimum_lower true bits
  rw [part_minimum,part_minimum]
  omega

end Mettapedia.OSLF.Framework.RhoScopeSharedDescription
