module

public import Mettapedia.Machines.OrderedProtocol.Offers
public import Mettapedia.Logic.ConstraintTypes.Execution

/-! # Observing an ordered search without spending its retry
A listener may mark a boundary in the result. It must not enumerate the
remaining answers. A client can discard the retry, call it in a changed
world, cut to the saved retry, raise or pause. Erasure is quantified over
all such related continuations, not just clients collecting a final list. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Machines.OrderedProtocol.Erasure
open Mettapedia.Logic.ConstraintTypes (Trace)
variable {S W F P X Y : Type}

def At (drop : X → Y) (a : W → X) (b : W → Y) := ∀ w, drop (a w) = b w

def OnSuccess (drop : X → Y) (a : Success S W X) (b : Success S W Y) :=
  ∀ s next rest, At drop next rest → At drop (a s next) (b s rest)

def Sim (drop : X → Y) (a : Kernel S W F P X) (b : Kernel S W F P Y) :=
  ∀ s ok ok' no no' saved saved' fault fault' pause pause',
    OnSuccess drop ok ok' → At drop no no' → At drop saved saved' →
    (∀ e, At drop (fault e) (fault' e)) → (∀ p, At drop (pause p) (pause' p)) →
    At drop (a s ok no saved fault pause) (b s ok' no' saved' fault' pause')

theorem silent (drop : X → Y) : Sim (S:=S) (W:=W) (F:=F) (P:=P) drop done done := by
  intro s _ _ no no' _ _ _ _ _ _ yes hn _ _ _
  exact yes s no no' hn

theorem seq {drop : X → Y} {a c : Kernel S W F P X} {b d : Kernel S W F P Y}
    (left : Sim drop a b) (right : Sim drop c d) : Sim drop (sequence a c) (sequence b d) := by
  intro s ok ok' no no' saved saved' f f' p p' yes hn hs hf hp
  apply left s _ _ no no' saved saved' f f' p p' _ hn hs hf hp
  intro state r r' hr
  exact right state ok ok' r r' saved saved' f f' p p' yes hr hs hf hp

theorem alt {drop : X → Y} {a c : Kernel S W F P X} {b d : Kernel S W F P Y}
    (left : Sim drop a b) (right : Sim drop c d) : Sim drop (choice a c) (choice b d) := by
  intro s ok ok' no no' saved saved' f f' p p' yes hn hs hf hp
  exact left s ok ok' _ _ saved saved' f f' p p' yes
    (right s ok ok' no no' saved saved' f f' p p' yes hn hs hf hp) hs hf hp

theorem word {A B : Type} {drop : X → Y} (a : A → Kernel S W F P X) (b : B → Kernel S W F P Y)
    (inject : B → A) (xs : List B)
    (ops : ∀ x ∈ xs, Sim drop (a (inject x)) (b x)) :
    Sim drop (execute a (xs.map inject)) (execute b xs) := by
  induction xs with
  | nil => exact silent _
  | cons x xs ih =>
    exact seq (ops x List.mem_cons_self) (ih (fun y hy => ops y (List.mem_cons_of_mem _ hy)))

theorem choices {drop : X → Y} {xs : List (Kernel S W F P X)} {ys : List (Kernel S W F P Y)}
    (agree : List.Forall₂ (Sim drop) xs ys) : Sim drop (alternatives xs) (alternatives ys) := by
  induction agree with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ hn _ _ _; exact hn
  | cons h _ ih => exact alt h ih

/-- Left effects are listener marks; right effects are original program
effects, including those from an alternative returning no answers. -/
def erase {A F E Mark : Type} : Trace A F (Sum Mark E) → Trace A F E
  | .done => .done
  | .fault f => .fault f
  | .answer a t => .answer a (erase t)
  | .effect (.inl _) t => erase t
  | .effect (.inr e) t => .effect e (erase t)

def note {A E Mark : Type} (label : S → W → Mark) :
    Kernel S W F P (Trace A F (Sum Mark E)) :=
  fun s ok no _ _ _ w => .effect (.inl (label s w)) (ok s no w)

theorem note_silent {A E Mark : Type} (label : S → W → Mark) :
    Sim (F:=F) (P:=P) (erase (A:=A) (E:=E)) (note label) done := by
  intro s _ _ no no' _ _ _ _ _ _ yes hn _ _ _ w
  exact yes s no no' hn w

inductive Port where
  | call | yield | redo | next | saved | fault | pause
  deriving DecidableEq, Repr

/-- A redo is emitted on *demand* for the original retry. The logical
bindings of the previous answer are not assigned to a resumed world.
The two failure continuations need not denote the same search suffix. -/
def watch (mark : Port → Option S → W → X → X) (k : Kernel S W F P X) : Kernel S W F P X :=
  fun s ok no saved fault pause w => mark .call (some s) w (k s
    (fun s' retry reached => mark .yield (some s') reached
      (ok s' (fun latest => mark .redo none latest (retry latest)) reached))
    (fun reached => mark .next none reached (no reached))
    (fun reached => mark .saved none reached (saved reached))
    (fun e reached => mark .fault none reached (fault e reached))
    (fun p reached => mark .pause none reached (pause p reached)) w)

theorem watch_sim {drop : X → Y} {a : Kernel S W F P X} {b : Kernel S W F P Y}
    (mark : Port → Option S → W → X → X) (quiet : ∀ port s w r, drop (mark port s w r) = drop r)
    (action : Sim drop a b) : Sim drop (watch mark a) b := by
  intro s ok ok' no no' saved saved' f f' p p' yes hn hs hf hp w
  unfold watch
  rw [quiet]
  apply action
  · intro st r r' hr reached
    rw [quiet]
    apply yes
    intro latest
    rw [quiet,hr]
  · intro reached; rw [quiet,hn]
  · intro reached; rw [quiet,hs]
  · intro e reached; rw [quiet,hf]
  · intro e reached; rw [quiet,hp]

/-- A genuinely world-independent finite head can be prepared as an
ordered word and its terminal outcome. The body may still write, cut or
decline: it receives the reached world and can suppress the remaining
word (including a terminal fault) by not retrying. This is not a licence
to collect a world-dependent producer calls-first. -/
theorem prepared_word {A B R : Type} (head : Trace A F Empty) (body : A → Offers.Producer B W F P R) :
    Offers.bind (Offers.pureTrace head) body =
      head.answers.foldr (fun a rest => Offers.alternative (body a) rest)
        (match head.terminalFault with | none => Offers.refuse | some e => Offers.raise e) := by
  induction head with
  | done | fault _ => rfl
  | effect e _ _ => nomatch e
  | answer a t ih =>
    simp only [Trace.answers,Trace.terminalFault,List.foldr_cons]
    rw [← ih]
    rfl

end Mettapedia.Machines.OrderedProtocol.Erasure

