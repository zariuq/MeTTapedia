module

public import Mettapedia.GSLT.Compilation.AnswerSearch.FirstUse

/-!
# What each imported operation has to preserve

The use of an answer determines the observation required at that
specific call. In particular a collapse inside a first-answer client
protects its producer from inspection of the order. The continuation
still has the original obligation. A direct cut can use just a first
answer, even when other calls in the very same client need all replies.

An assignment of obligations can be partial. A private recursive
question outside the portion demanded by the entry point has no
obligations at all.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PortUse

universe u v w z

inductive Need where
  | bag
  | first
  | stream
  deriving DecidableEq, Repr

open Search

variable {V : Type v} {Q : Type u} {R : Type w} {L : Type z}

/-- A continuation may reject the first reply and take a later one. -/
def producer : Need → Need
  | .bag => .bag
  | .first | .stream => .stream

inductive Uses (ports : Q → Need → Prop) : Need → Code Q V → Prop where
  | empty {d} : Uses ports d .empty
  | quote {d v} : Uses ports d (.quote v)
  | call {d q} : ports q d → Uses ports d (.call q)
  | choice {d x y} : Uses ports d x → Uses ports d y → Uses ports d (.superpose x y)
  | bind {d x k} : Uses ports (producer d) x → (∀ v, Uses ports d (k v)) →
      Uses ports d (.letE x k)
  | cut {d x} : Uses ports .first x → Uses ports d (.once x)
  | gather {d x k} : Uses ports .bag x → (∀ b, Uses ports d (k b)) →
      Uses ports d (.collapse x k)

def Preserves (p q : Search V) : Need → Prop
  | .bag => Bags.Included p q
  | .first => FirstUse p q
  | .stream => Refines p q

variable {p p' q q' : Search V} {d : Need}

theorem Preserves.refl (p : Search V) (d : Need) : Preserves p p d := by
  cases d
  · exact fun _ h => h
  · exact FirstUse.refl _
  · exact Refines.refl _

theorem of_stream (h : Refines p q) (d : Need) : Preserves p q d := by
  cases d
  · exact fun _ => h.ends
  · exact h.firstUse
  · exact h

theorem Preserves.start (h : Preserves p q d) : Preserves (Search.start p) (Search.start q) d := by
  cases d with
  | bag =>
    intro b
    rw [Bags.ends_start,Bags.ends_start]
    exact h b
  | first => exact FirstUse.start h
  | stream => exact Refines.start h

theorem Preserves.choice (o : Order) (a : Preserves p p' d) (b : Preserves q q' d)
    (l : p' (.more [])) (r : q' (.more [])) :
    Preserves (Search.choice o p q) (Search.choice o p' q') d := by
  cases d with
  | bag => exact Bags.Included.choice a b
  | first => exact FirstUse.choice o a b ⟨_,l⟩ ⟨_,r⟩
  | stream => exact Refines.choice o a b ⟨_,l⟩ ⟨_,r⟩

theorem Preserves.bind {k k' : V → Search V} (a : Preserves p p' (producer d))
    (each : ∀ x, Preserves (k x) (k' x) d) (stops : ∀ x, k' x (.more [])) :
    Preserves (Search.bind p k) (Search.bind p' k') d := by
  cases d with
  | bag => exact Bags.Included.bind a each
  | first => exact first_bind a each stops
  | stream => exact Refines.bind a each stops

theorem gather {k k' : Multiset V → Search V} (a : Bags.Included p p')
    (each : ∀ b, Preserves (k b) (k' b) d) (stop : p' (.more [])) :
    Preserves (Search.gather p k) (Search.gather p' k') d := by
  cases d with
  | bag => exact Bags.Included.gather a each
  | first =>
    rintro xs ⟨r,⟨ys,found,out⟩|⟨_,rfl⟩,e⟩
    · obtain ⟨zs,ok,same⟩ := a _ ⟨ys,found,rfl⟩
      obtain ⟨s,next,res⟩ := each _ xs ⟨_,out,e⟩
      exact ⟨s,Or.inl ⟨zs,ok,same.symm ▸ next⟩,res⟩
    · cases e
  | stream =>
    rintro r (⟨ys,found,out⟩ | ⟨_,rfl⟩)
    · obtain ⟨zs,ok,same⟩ := a _ ⟨ys,found,rfl⟩
      obtain ⟨s,next,res⟩ := each _ r out
      exact ⟨s,Or.inl ⟨zs,ok,same.symm ▸ next⟩,res⟩
    · exact ⟨_,Or.inr ⟨⟨[],stop⟩,rfl⟩,.refl _⟩

theorem local_use {ports : Q → Need → Prop} {e : Code Q V} {ρ σ : Replies Q V}
    (syntaxOk : Uses ports d e) (o : Order)
    (env : ∀ q n, ports q n → Preserves (ρ q) (σ q) n) :
    Preserves (e.eval o ρ) (e.eval o σ) d := by
  induction syntaxOk with
  | empty | quote => exact .refl _ _
  | call ok => exact (env _ _ ok).start
  | @choice d x y _ _ a b => exact a.choice o b (x.stoppable ..) (y.stoppable ..)
  | @bind d x k _ _ a each => exact a.bind each (fun y => (k y).stoppable ..)
  | @cut d x _ a => exact of_stream (FirstUse.cut a (x.stoppable ..)) _
  | @gather d x k _ _ a each => exact gather a each (x.stoppable ..)

/-- The induction hypothesis for just one report. An interrupted
run places no requirement on a consumer that only asks for a bag. -/
def Supplied (r : Report V) (q : Search V) : Need → Prop
  | .bag => ∀ xs, r = .done xs → ends q xs
  | .first => ∀ xs, .done xs = Search.first r → once q (.done xs)
  | .stream => ∃ s, q s ∧ r.Below s

theorem pointwise : Preserves p q d ↔ ∀ r, p r → Supplied r q d := by
  cases d with
  | bag =>
    constructor
    · rintro pass _ h xs rfl
      exact pass _ ⟨xs,h,rfl⟩
    · rintro all _ ⟨xs,h,rfl⟩
      exact all _ h xs rfl
  | first =>
    constructor
    · exact fun pass r h xs eq => pass xs ⟨r,h,eq⟩
    · rintro all xs ⟨r,h,eq⟩
      exact all r h xs eq
  | stream => rfl

theorem Supplied.mono {r : Report V} (h : Supplied r p d) (le : p ≤ q) :
    Supplied r q d := by
  cases d with
  | bag =>
    intro xs e
    obtain ⟨ys,found,same⟩ := h xs e
    exact ⟨ys,le _ found,same⟩
  | first => exact fun xs e => once_mono le _ (h xs e)
  | stream =>
    obtain ⟨s,a,b⟩ := h
    exact ⟨s,le _ a,b⟩

/-- Only marked uses of client clauses and imports have to be checked.
The assignments may be recursive and the library can have private calls. -/
structure Plan (client : L → Code (R ⊕ L) V) where
  imports : R → Need → Prop
  nodes : L → Need → Prop
  check : ∀ i n, nodes i n → Uses (Sum.elim imports nodes) n (client i)

variable {client : L → Code (R ⊕ L) V}

theorem Plan.refines (plan : Plan client) {ρ σ : Replies R V} {c : L}
    (root : plan.nodes c d) (o : Order)
    (env : ∀ q n, plan.imports q n → Preserves (ρ q) (σ q) n) :
    Preserves (Reported (Equations.clientStep ρ client o) c)
      (Reported (Equations.clientStep σ client o) c) d := by
  let target := Reported (Equations.clientStep σ client o)
  let valid : Replies L V := fun i r => ∀ n, plan.nodes i n → Supplied r (target i) n
  have move : Reported (Equations.clientStep ρ client o) ≤ valid := by
    apply Reported.least
    · intro i n _
      exact (pointwise.mp (.refl (target i) n)) _ (.stop _)
    · intro τ ih i r step n demand
      have ports : ∀ j k, Sum.elim plan.imports plan.nodes j k →
          Preserves (Sum.elim ρ τ j) (Sum.elim σ target j) k := by
        rintro (a|b) k edge
        · exact env a k edge
        · exact pointwise.mpr fun report h => ih b report h k edge
      have result := pointwise.mp (local_use (plan.check i n demand) o ports) r step
      exact result.mono (fun _ h => Reported.step (ρ := target) (fun _ _ proof => proof) h)
  exact pointwise.mpr fun r h => move c r h d root

/-- Per-import replacement for a recursive client. Its inlining
schedule is free to change independently of the library choice. -/
theorem Plan.replace {Q' : Type*} (plan : Plan client)
    (P : Equations Q V) (P' : Equations Q' V) (a : R → Q) (b : R → Q')
    (o : Order) (forward : ∀ r n, plan.imports r n →
      Preserves (P.runs o (a r)) (P'.runs o (b r)) n)
    (backward : ∀ r n, plan.imports r n →
      Preserves (P'.runs o (b r)) (P.runs o (a r)) n)
    (choose : (Q ⊕ L) → (Q ⊕ L) → Bool) (choose' : (Q' ⊕ L) → (Q' ⊕ L) → Bool)
    {c : L} (entry : plan.nodes c .bag) (out : Multiset V) :
    ((P.link a client).inlineProgram choose).Returns o (.inr c) out ↔
      ((P'.link b client).inlineProgram choose').Returns o (.inr c) out := by
  rw [Equations.Returns,Equations.Returns,Equations.inline_correct,Equations.inline_correct,
    Equations.link_iff,Equations.link_iff]
  have forth := plan.refines (ρ := P.runs o ∘ a) (σ := P'.runs o ∘ b) entry o forward
  have back := plan.refines (ρ := P'.runs o ∘ b) (σ := P.runs o ∘ a) entry o backward
  exact ⟨forth out,back out⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.PortUse
