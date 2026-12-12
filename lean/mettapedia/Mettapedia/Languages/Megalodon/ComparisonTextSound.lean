module

public import Mettapedia.Languages.Megalodon.ComparisonText
import all Mettapedia.Languages.Megalodon.ComparisonText
public import Mettapedia.Languages.Megalodon.AuthoredConversion
import all Mettapedia.Languages.Megalodon.AuthoredConversion
import all Init.Data.Repr
import all Init.Data.ByteArray.Basic
/-!
# What the emitted comparison says is true

The program emitted for Megalodon's conversion (`ComparisonText`) works on atoms that write terms, frames and ends. For any
comparison that obeys the laws the program relies on (`Laws`), each kind of atom has a meaning (`Fact`): an evaluation ends
where it is said to end, two terms compare as they are said to.

**Every rule of the program keeps the facts** (`machine_true`, `parts_true`, `questions_true`, `etas_true`,
`common_true`): what it makes of true atoms is true.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ComparisonText

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars instantiateBVar instantiateBVarAt)
open Mettapedia.GSLT.Control.Comparison (Frame End Language Says)
open Mettapedia.GSLT.Compilation
open ProgramText
open ProgramText.Scope (zero succ two three clauses Fits Right)
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.PortRules (str cells)
open EvaluationLocalWords.Payload (raw args opt raw_injective)
open EvaluationComparison (Key Slot)
open AuthoredConversion (appKey typeAppKey)

/-! ## The terms, as the module writes them -/

/-- A value. -/
inductive Val where
  /-- An abstraction over terms. -/
  | lam (a b : Pattern)
  /-- An abstraction over types. -/
  | typeLam (b : Pattern)
  /-- An implication. -/
  | imp (p q : Pattern)
  /-- A quantification over terms. -/
  | all (a b : Pattern)
  /-- A quantification over types. -/
  | typeAll (b : Pattern)

/-- It, as a term. -/
def Val.term : Val → Pattern
  | lam a b => .apply "Lam" [a, .lambda none b]
  | typeLam b => .apply "TypeLam" [.lambda none b]
  | imp p q => .apply "Imp" [p, q]
  | all a b => .apply "All" [a, .lambda none b]
  | typeAll b => .apply "TypeAll" [.lambda none b]

/-- Its constructor, with what cannot compute. -/
def Val.key : Val → Key
  | lam a _ => ⟨"Lam", [.fixed a, .part (some none)], none⟩
  | typeLam _ => ⟨"TypeLam", [.part (some none)], none⟩
  | imp _ _ => ⟨"Imp", [.part none, .part none], none⟩
  | all a _ => ⟨"All", [.fixed a, .part (some none)], none⟩
  | typeAll _ => ⟨"TypeAll", [.part (some none)], none⟩

/-- Its parts. -/
def Val.parts : Val → List Pattern
  | lam _ b | typeLam b | all _ b | typeAll b => [b]
  | imp p q => [p, q]

/-- A frame around a term. -/
inductive Around where
  /-- It is applied to a term. -/
  | app (x : Pattern)
  /-- It is applied to a type. -/
  | typeApp (a : Pattern)

/-- It, as a frame of the comparison. -/
def Around.frame : Around → Frame Pattern Key
  | app x => (appKey, [x])
  | typeApp a => (typeAppKey a, [])

/-- Some frames, the innermost first. -/
def frames (fs : List Around) : List (Frame Pattern Key) := fs.map Around.frame

/-- An end of an evaluation. -/
inductive Final where
  /-- A value. -/
  | value (v : Val)
  /-- A head under frames. -/
  | stuck (h : Pattern) (fs : List Around)

/-- It, as an end of the comparison. -/
def Final.end_ : Final → End Pattern Key
  | value v => .value v.key v.parts
  | stuck h fs => .stuck h (frames fs)

/-! ## How the program writes them -/

/-- Frames as one term. -/
def stackP : List Around → Pattern
  | [] => .apply "CekHalt_Tm" []
  | .app x :: fs => .apply "CekFrame_App_0" [x, stackP fs]
  | .typeApp a :: fs => .apply "CekFrame_TypeApp_0" [a, stackP fs]

/-- A term to evaluate under frames, as one term. -/
def startP (t : Pattern) (fs : List Around) : Pattern := .apply "CekEval_Tm" [t, stackP fs]

/-- **A state of the machine.** -/
inductive Machine where
  /-- A term is evaluated. -/
  | eval (t : Pattern) (fs : List Around)
  /-- A value goes back to the frames. -/
  | returned (v : Val) (fs : List Around)
  /-- An application of a value to a term. -/
  | app (v : Val) (x : Pattern) (fs : List Around)
  /-- An application of a value to a type. -/
  | typeApp (v : Val) (a : Pattern) (fs : List Around)
  /-- The evaluation has given a value. -/
  | finished (v : Val)

namespace Machine

/-- The state as one term. -/
def pattern : Machine → Pattern
  | eval t fs => startP t fs
  | returned v fs => .apply "CekApply_Tm" [v.term, stackP fs]
  | app v x fs => .apply "CekReduce_Tm" [.apply "App" [v.term, x], stackP fs]
  | typeApp v a fs => .apply "CekReduce_Tm" [.apply "TypeApp" [v.term, a], stackP fs]
  | finished v => .apply "CekDone_Tm" [v.term]

/-- The term under evaluation. -/
def term : Machine → Pattern
  | eval t _ => t
  | returned v _ | app v _ _ | typeApp v _ _ | finished v => v.term

/-- The frames around it. -/
def around : Machine → List Around
  | eval _ fs | returned _ fs => fs
  | app _ x fs => .app x :: fs
  | typeApp _ a fs => .typeApp a :: fs
  | finished _ => []

end Machine

/-- A place in the order of declaration. -/
def place (i : ℕ) : Atom := .grounded (.int i)

/-- Pairs of terms to compare. -/
def pairList : List (Pattern × Pattern) → Atom
  | [] => nil
  | p :: ps => cell (pair tm (raw p.1) (raw p.2)) (pairList ps)

/-- An end of an evaluation as an atom. -/
def Final.atom : Final → Atom
  | value v => done (raw v.term)
  | stuck h fs => ComparisonText.stuck (raw h) (raw (stackP fs))

/-- An answer as an atom. -/
def bit : Bool → Atom
  | true => yes
  | false => no

/-! ## What the program relies on -/

/-- **The laws of a comparison of Megalodon's terms**: how an evaluation moves, how the etas read a term, and which
definitions wait. -/
structure Laws (L : Language Pattern Key) (definitions : List (ℕ × Pattern × Pattern)) : Prop where
  /-- An application evaluates its function. -/
  app (f x : Pattern) (fs : List (Frame Pattern Key)) : L.move (.apply "App" [f, x]) fs = .inl (f, (appKey, [x]) :: fs)
  /-- So does an application to a type. -/
  typeApp (f a : Pattern) (fs : List (Frame Pattern Key)) :
    L.move (.apply "TypeApp" [f, a]) fs = .inl (f, (typeAppKey a, []) :: fs)
  /-- A value without frames is the end. -/
  value (v : Val) : L.move v.term [] = .inr (.value v.key v.parts)
  /-- The beta of terms. -/
  beta (a b x : Pattern) (fs : List (Frame Pattern Key)) :
    L.move (Val.lam a b).term ((appKey, [x]) :: fs) = .inl (instantiateBVar x b, fs)
  /-- The beta of types. -/
  typeBeta (b a : Pattern) (fs : List (Frame Pattern Key)) :
    L.move (Val.typeLam b).term ((typeAppKey a, []) :: fs) = .inl (instantiateBVar a b, fs)
  /-- No other value computes when it is applied to a term. -/
  unapplied {v : Val} (other : ∀ a b, v ≠ .lam a b) (x : Pattern) (fs : List (Frame Pattern Key)) :
    L.move v.term ((appKey, [x]) :: fs) = .inr (.stuck v.term ((appKey, [x]) :: fs))
  /-- No other value computes when it is applied to a type. -/
  unapplied_type {v : Val} (other : ∀ b, v ≠ .typeLam b) (a : Pattern) (fs : List (Frame Pattern Key)) :
    L.move v.term ((typeAppKey a, []) :: fs) = .inr (.stuck v.term ((typeAppKey a, []) :: fs))
  /-- A variable does not compute. -/
  bound (i : ℕ) (fs : List (Frame Pattern Key)) : L.move (.bvar i) fs = .inr (.stuck (.bvar i) fs)
  /-- Nor does a free name. -/
  free (x : String) (fs : List (Frame Pattern Key)) : L.move (.fvar x) fs = .inr (.stuck (.fvar x) fs)
  /-- Nor does a named constant, before it is unfolded, or a primitive. -/
  atomic {c : String} (head : c = "Named" ∨ c = "Prim") (ts : List Pattern) (fs : List (Frame Pattern Key)) :
    L.move (.apply c ts) fs = .inr (.stuck (.apply c ts) fs)
  /-- A term without frames. -/
  plug_nil (t : Pattern) : L.plug t [] = t
  /-- A term under frames. -/
  plug_cons (t : Pattern) (f : Around) (fs : List (Frame Pattern Key)) : L.plug t (f.frame :: fs) =
    L.plug (match f with | .app x => .apply "App" [t, x] | .typeApp a => .apply "TypeApp" [t, a]) fs
  /-- The eta of terms. -/
  eta (a b t : Pattern) : L.view (Val.lam a b).key t = some [.apply "App" [liftBVars 0 1 t, .bvar 0]]
  /-- The eta of types. -/
  typeEta (b t : Pattern) : L.view (Val.typeLam b).key t = some [.apply "TypeApp" [liftBVars 0 1 t, .bvar 0]]
  /-- No equation is about propositions. -/
  noView {v : Val} (other : (∀ a b, v ≠ .lam a b) ∧ ∀ b, v ≠ .typeLam b) (t : Pattern) : L.view v.key t = none
  /-- A definition waits at its name. -/
  defined {i : ℕ} {x t : Pattern} (member : (i, x, t) ∈ definitions) : L.waiting (.apply "Named" [x]) = some (i, t)
  /-- Nothing else waits. -/
  folded {h : Pattern} (other : ∀ x, h = .apply "Named" [x] → ∀ i t, (i, x, t) ∉ definitions) : L.waiting h = none
  /-- The name declared later goes first. -/
  later (m n : ℕ) : L.yields m n = decide (m < n)

/-! ## What an atom says -/

section Facts

variable (L : Language Pattern Key) (definitions : List (ℕ × Pattern × Pattern)) (left right : Pattern)

/-- **The atoms of the store that say something true**: of the comparison `L`, with its definitions, about the question
`left`, `right`. -/
inductive Fact : Atom → Prop
  /-- An evaluation that is here ends where it ends from here. -/
  | state {t : Pattern} {fs : List Around} (c : Machine) :
      (∀ e, L.Ends c.term (frames c.around) e → L.Ends t (frames fs) e) →
      Fact (state (raw (startP t fs)) (raw c.pattern))
  /-- An evaluation has ended. -/
  | ended {t : Pattern} {fs : List Around} (e : Final) : L.Ends t (frames fs) e.end_ →
      Fact (ended (raw (startP t fs)) e.atom)
  /-- Nothing waits at a head. -/
  | folded {h : Pattern} : L.waiting h = none → Fact (entry (raw h) none_)
  /-- A definition waits at a head. -/
  | waits {h t : Pattern} {i : ℕ} : L.waiting h = some (i, t) → Fact (entry (raw h) (body (place i) (raw t)))
  /-- A question. -/
  | compare (a b : Pattern) : Fact (compare tm (raw a) (raw b))
  /-- Its answer. -/
  | compared {a b : Pattern} {r : Bool} : Says L (.answer a b r) → Fact (compared tm (raw a) (raw b) (bit r))
  /-- Two ends are awaited. -/
  | wait {a b t u : Pattern} {fs gs : List Around} : Says L (.wait a b (t, frames fs) (u, frames gs)) →
      Fact (wait tm (raw a) (raw b) (raw (startP t fs)) (raw (startP u gs)))
  /-- The left end is awaited. -/
  | waitLeft {a b t : Pattern} {fs : List Around} (w : Final) : Says L (.waitLeft a b (t, frames fs) w.end_) →
      Fact (waitLeft tm (raw a) (raw b) (raw (startP t fs)) w.atom)
  /-- The right end is awaited. -/
  | waitRight {a b u : Pattern} {gs : List Around} (v : Final) : Says L (.waitRight a b v.end_ (u, frames gs)) →
      Fact (waitRight tm (raw a) (raw b) v.atom (raw (startP u gs)))
  /-- Two ends meet. -/
  | meet {a b : Pattern} (v w : Final) : Says L (.meet a b v.end_ w.end_) → Fact (meet tm (raw a) (raw b) v.atom w.atom)
  /-- Parts are left to compare. -/
  | pairs {a b : Pattern} (ps : List (Pattern × Pattern)) : Says L (.pairs a b (ps.map Prod.fst) (ps.map Prod.snd)) →
      Fact (pairs tm (raw a) (raw b) (pairList ps))
  /-- Frames are left to compare. -/
  | spine {a b h : Pattern} {k l fs gs : List Around} : Says L (.spine a b h (frames k) (frames l) (frames fs) (frames gs)) →
      Fact (spine tm (raw a) (raw b) (raw h) (raw (stackP k)) (raw (stackP l)) (raw (stackP fs)) (raw (stackP gs)))
  /-- Parts of one frame are left to compare. -/
  | along {a b h : Pattern} {k l fs gs : List Around} (ps : List (Pattern × Pattern)) :
      Says L (.along a b h (frames k) (frames l) (ps.map Prod.fst) (ps.map Prod.snd) (frames fs) (frames gs)) →
      Fact (along tm (raw a) (raw b) (raw h) (raw (stackP k)) (raw (stackP l)) (pairList ps) (raw (stackP fs))
        (raw (stackP gs)))
  /-- The frames differ. -/
  | differ {a b h : Pattern} {k l : List Around} : Says L (.differ a b h (frames k) (frames l)) →
      Fact (differ tm (raw a) (raw b) (raw h) (raw (stackP k)) (raw (stackP l)))
  /-- A head under frames is put together. -/
  | whole {h t : Pattern} {k fs : List Around} : L.plug h (frames k) = L.plug t (frames fs) →
      Fact (whole (raw h) (raw (stackP k)) (raw t) (raw (stackP fs)))
  /-- A constructor that no equation is about. -/
  | plain {c : String} : c ∈ ["Imp", "All", "TypeAll"] → Fact (plain (str c))
  /-- A definition. -/
  | holds {i : ℕ} {x t : Pattern} : (i, x, t) ∈ definitions →
      Fact (holds (str "defined") (place i) (cell (raw x) (cell (raw t) nil)))
  /-- The question of the run. -/
  | question : Fact (question tm (raw left) (raw right))
  /-- Its answer. -/
  | verdict {r : Bool} : Says L (.answer left right r) → Fact (verdict (bit r))
  /-- An atom of the library. -/
  | library {a : Atom} : Kept Fits Right (clauses id) a → Fact a

variable {L definitions left right}

/-- The heads of the atoms that are not the library's. -/
def heads : List String :=
  ["at", "ended", "entry", "compare", "compared", "wait", "wait-left", "wait-right", "meet", "pairs", "spine", "along",
    "differ", "whole", "plain", "holds", "question", "verdict"]

theorem library_readable : Readable (clauses id) where
  apart := by decide +kernel
  unique := by decide +kernel
  moded := by decide +kernel

/-- The library has no atom with one of these heads. -/
theorem no_library {h : String} (listed : h ∈ heads) (xs : List Atom) : ¬ Kept Fits Right (clauses id) (form h xs) := by
  have names : ∀ c ∈ clauses id, ∀ i ≤ c.goals.length, c.stageName i ∉ heads := by decide +kernel
  intro kept
  generalize whole : form h xs = a at kept
  cases kept with
  | ask _ => rw [form_head whole] at listed; exact absurd listed (by decide)
  | reply _ => rw [form_head whole] at listed; exact absurd listed (by decide)
  | @stage c i value member bound _ _ =>
    rw [substitute_stage] at whole
    rw [form_head whole] at listed
    exact names c member i bound listed

theorem fact_state {x c : Atom} (fact : Fact L definitions left right (state x c)) :
    ∃ (t : Pattern) (fs : List Around) (m : Machine), x = raw (startP t fs) ∧ c = raw m.pattern ∧
      ∀ e, L.Ends m.term (frames m.around) e → L.Ends t (frames fs) e := by
  generalize whole : state x c = a at fact
  cases fact with
  | state m ends =>
    simp only [state, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, m, whole.1, whole.2, ends⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_ended {x e : Atom} (fact : Fact L definitions left right (ended x e)) :
    ∃ (t : Pattern) (fs : List Around) (f : Final), x = raw (startP t fs) ∧ e = f.atom ∧ L.Ends t (frames fs) f.end_ := by
  generalize whole : ended x e = a' at fact
  cases fact with
  | ended f ends =>
    simp only [ended, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, f, whole.1, whole.2, ends⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_compare {s a b : Atom} (fact : Fact L definitions left right (compare s a b)) :
    ∃ p q : Pattern, s = tm ∧ a = raw p ∧ b = raw q := by
  generalize whole : compare s a b = a' at fact
  cases fact with
  | compare p q =>
    simp only [ComparisonText.compare, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨p, q, whole⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_compared {s a b r : Atom} (fact : Fact L definitions left right (compared s a b r)) :
    ∃ (p q : Pattern) (v : Bool), s = tm ∧ a = raw p ∧ b = raw q ∧ r = bit v ∧ Says L (.answer p q v) := by
  generalize whole : compared s a b r = a' at fact
  cases fact with
  | compared told =>
    simp only [compared, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, _, whole.1, whole.2.1, whole.2.2.1, whole.2.2.2, told⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_wait {s a b x y : Atom} (fact : Fact L definitions left right (wait s a b x y)) :
    ∃ (p q t u : Pattern) (fs gs : List Around), s = tm ∧ a = raw p ∧ b = raw q ∧ x = raw (startP t fs) ∧
      y = raw (startP u gs) ∧ Says L (.wait p q (t, frames fs) (u, frames gs)) := by
  generalize whole : wait s a b x y = a' at fact
  cases fact with
  | wait told =>
    simp only [wait, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, _, _, _, _, whole.1, whole.2.1, whole.2.2.1, whole.2.2.2.1, whole.2.2.2.2, told⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_waitLeft {s a b x w : Atom} (fact : Fact L definitions left right (waitLeft s a b x w)) :
    ∃ (p q t : Pattern) (fs : List Around) (f : Final), s = tm ∧ a = raw p ∧ b = raw q ∧ x = raw (startP t fs) ∧
      w = f.atom ∧ Says L (.waitLeft p q (t, frames fs) f.end_) := by
  generalize whole : waitLeft s a b x w = a' at fact
  cases fact with
  | waitLeft f told =>
    simp only [waitLeft, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, _, _, f, whole.1, whole.2.1, whole.2.2.1, whole.2.2.2.1, whole.2.2.2.2, told⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_waitRight {s a b v y : Atom} (fact : Fact L definitions left right (waitRight s a b v y)) :
    ∃ (p q u : Pattern) (gs : List Around) (f : Final), s = tm ∧ a = raw p ∧ b = raw q ∧ v = f.atom ∧
      y = raw (startP u gs) ∧ Says L (.waitRight p q f.end_ (u, frames gs)) := by
  generalize whole : waitRight s a b v y = a' at fact
  cases fact with
  | waitRight f told =>
    simp only [waitRight, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, _, _, f, whole.1, whole.2.1, whole.2.2.1, whole.2.2.2.1, whole.2.2.2.2, told⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_meet {s a b v w : Atom} (fact : Fact L definitions left right (meet s a b v w)) :
    ∃ (p q : Pattern) (f g : Final), s = tm ∧ a = raw p ∧ b = raw q ∧ v = f.atom ∧ w = g.atom ∧
      Says L (.meet p q f.end_ g.end_) := by
  generalize whole : meet s a b v w = a' at fact
  cases fact with
  | meet f g told =>
    simp only [meet, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, f, g, whole.1, whole.2.1, whole.2.2.1, whole.2.2.2.1, whole.2.2.2.2, told⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_pairs {s a b r : Atom} (fact : Fact L definitions left right (pairs s a b r)) :
    ∃ (p q : Pattern) (ps : List (Pattern × Pattern)), s = tm ∧ a = raw p ∧ b = raw q ∧ r = pairList ps ∧
      Says L (.pairs p q (ps.map Prod.fst) (ps.map Prod.snd)) := by
  generalize whole : pairs s a b r = a' at fact
  cases fact with
  | pairs ps told =>
    simp only [pairs, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, ps, whole.1, whole.2.1, whole.2.2.1, whole.2.2.2, told⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_spine {s a b h k l m n : Atom} (fact : Fact L definitions left right (spine s a b h k l m n)) :
    ∃ (p q u : Pattern) (ks ls fs gs : List Around), s = tm ∧ a = raw p ∧ b = raw q ∧ h = raw u ∧ k = raw (stackP ks) ∧
      l = raw (stackP ls) ∧ m = raw (stackP fs) ∧ n = raw (stackP gs) ∧
      Says L (.spine p q u (frames ks) (frames ls) (frames fs) (frames gs)) := by
  generalize whole : spine s a b h k l m n = a' at fact
  cases fact with
  | spine told =>
    simp only [spine, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, _, _, _, _, _, whole.1, whole.2.1, whole.2.2.1, whole.2.2.2.1, whole.2.2.2.2.1, whole.2.2.2.2.2.1,
      whole.2.2.2.2.2.2.1, whole.2.2.2.2.2.2.2, told⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_along {s a b h k l r m n : Atom} (fact : Fact L definitions left right (along s a b h k l r m n)) :
    ∃ (p q u : Pattern) (ks ls fs gs : List Around) (ps : List (Pattern × Pattern)), s = tm ∧ a = raw p ∧ b = raw q ∧
      h = raw u ∧ k = raw (stackP ks) ∧ l = raw (stackP ls) ∧ r = pairList ps ∧ m = raw (stackP fs) ∧ n = raw (stackP gs) ∧
      Says L (.along p q u (frames ks) (frames ls) (ps.map Prod.fst) (ps.map Prod.snd) (frames fs) (frames gs)) := by
  generalize whole : along s a b h k l r m n = a' at fact
  cases fact with
  | along ps told =>
    simp only [along, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, _, _, _, _, _, ps, whole.1, whole.2.1, whole.2.2.1, whole.2.2.2.1, whole.2.2.2.2.1, whole.2.2.2.2.2.1,
      whole.2.2.2.2.2.2.1, whole.2.2.2.2.2.2.2.1, whole.2.2.2.2.2.2.2.2, told⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_differ {s a b h k l : Atom} (fact : Fact L definitions left right (differ s a b h k l)) :
    ∃ (p q u : Pattern) (ks ls : List Around), s = tm ∧ a = raw p ∧ b = raw q ∧ h = raw u ∧ k = raw (stackP ks) ∧
      l = raw (stackP ls) ∧ Says L (.differ p q u (frames ks) (frames ls)) := by
  generalize whole : differ s a b h k l = a' at fact
  cases fact with
  | differ told =>
    simp only [differ, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, _, _, _, whole.1, whole.2.1, whole.2.2.1, whole.2.2.2.1, whole.2.2.2.2.1, whole.2.2.2.2.2, told⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_whole {h k t r : Atom} (fact : Fact L definitions left right (whole h k t r)) :
    ∃ (p u : Pattern) (ks fs : List Around), h = raw p ∧ k = raw (stackP ks) ∧ t = raw u ∧ r = raw (stackP fs) ∧
      L.plug p (frames ks) = L.plug u (frames fs) := by
  generalize whole : whole h k t r = a' at fact
  cases fact with
  | whole same =>
    simp only [ComparisonText.whole, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, _, _, whole.1, whole.2.1, whole.2.2.1, whole.2.2.2, same⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_plain {c : Atom} (fact : Fact L definitions left right (plain c)) :
    ∃ d : String, c = str d ∧ d ∈ ["Imp", "All", "TypeAll"] := by
  generalize whole : plain c = a' at fact
  cases fact with
  | plain listed =>
    simp only [plain, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, whole, listed⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_holds {r i xs : Atom} (fact : Fact L definitions left right (holds r i xs)) :
    ∃ (n : ℕ) (x t : Pattern), i = place n ∧ xs = cell (raw x) (cell (raw t) nil) ∧ (n, x, t) ∈ definitions := by
  generalize whole : holds r i xs = a' at fact
  cases fact with
  | holds member =>
    simp only [holds, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact ⟨_, _, _, whole.2.1, whole.2.2, member⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_question {s a b : Atom} (fact : Fact L definitions left right (question s a b)) :
    s = tm ∧ a = raw left ∧ b = raw right := by
  generalize whole : question s a b = a' at fact
  cases fact with
  | question =>
    simp only [question, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact whole
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along, differ,
      ComparisonText.whole, plain, holds, question, verdict, form] at whole

theorem fact_entry {h e : Atom} (fact : Fact L definitions left right (entry h e)) :
    (∃ u : Pattern, h = raw u ∧ e = none_ ∧ L.waiting u = none) ∨
      ∃ (u t : Pattern) (i : ℕ), h = raw u ∧ e = body (place i) (raw t) ∧ L.waiting u = some (i, t) := by
  generalize whole : entry h e = a' at fact
  cases fact with
  | folded none =>
    simp only [entry, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact .inl ⟨_, whole.1, whole.2, none⟩
  | waits found =>
    simp only [entry, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
    exact .inr ⟨_, _, _, whole.1, whole.2, found⟩
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along,
      differ, ComparisonText.whole, plain, holds, question, verdict, form] at whole

/-- An answer of the library is right. -/
theorem fact_reply {relation : String} {input output : Atom}
    (fact : Fact L definitions left right (reply relation input output)) : Right relation input output := by
  generalize whole : reply relation input output = a' at fact
  cases fact with
  | library kept => exact reply_right library_readable (whole ▸ kept)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine, along,
      differ, ComparisonText.whole, plain, holds, question, verdict, form, reply] at whole

/-! ## Reading written terms -/

theorem ap_raw {c xs : Atom} {t : Pattern} : form "ap" [c, xs] = raw t ↔
    ∃ (h : String) (ts : List Pattern), t = .apply h ts ∧ c = str h ∧ xs = args ts := by
  cases t <;> simp [raw, form]

theorem lam_raw {d b : Atom} {t : Pattern} : form "lam" [d, b] = raw t ↔
    ∃ (x : Option String) (u : Pattern), t = .lambda x u ∧ d = opt x ∧ b = raw u := by
  cases t <;> simp [raw, form]

theorem bv_raw {i : Atom} {t : Pattern} : form "bv" [i] = raw t ↔
    ∃ n : ℕ, t = .bvar n ∧ i = EvaluationLocalWords.Payload.nat n := by
  cases t <;> simp [raw, form]

theorem fv_raw {i : Atom} {t : Pattern} : form "fv" [i] = raw t ↔ ∃ x : String, t = .fvar x ∧ i = str x := by
  cases t <;> simp [raw, form]

theorem cell_args {x xs : Atom} {ts : List Pattern} : form "cell" [x, xs] = args ts ↔
    ∃ (u : Pattern) (us : List Pattern), ts = u :: us ∧ x = raw u ∧ xs = args us := by
  cases ts <;> simp [args, form]

theorem nil_args {ts : List Pattern} : Atom.symbol "nil" = args ts ↔ ts = [] := by
  cases ts <;> simp [args, form]

theorem none_opt {x : Option String} : Atom.symbol "none" = opt x ↔ x = none := by
  cases x <;> simp [opt, form]

theorem holds_apart {a b : Atom} : Holds (form "/=" [a, b]) ↔ a ≠ b := by
  constructor
  · intro held
    generalize whole : form "/=" [a, b] = c at held
    cases held with
    | apart ne => simp [form] at whole; rwa [whole.1, whole.2]
    | below _ => simp [form] at whole
  · exact .apart

theorem holds_below {a b : Atom} : Holds (form "<" [a, b]) ↔
    ∃ m n : Int, a = .grounded (.int m) ∧ b = .grounded (.int n) ∧ m < n := by
  constructor
  · intro held
    generalize whole : form "<" [a, b] = c at held
    cases held with
    | apart _ => simp [form] at whole
    | @below m n lt => simp [form] at whole; exact ⟨m, n, whole.1, whole.2, lt⟩
  · rintro ⟨m, n, rfl, rfl, lt⟩
    exact .below lt

theorem opt_none : opt none = Atom.symbol "none" := rfl

theorem str_eq {a b : String} : str a = str b ↔ a = b := by simp [str]

theorem form_eq {a b : String} {xs ys : List Atom} : form a xs = form b ys ↔ a = b ∧ xs = ys := by simp [form]

theorem substitute_str (value : String → Atom) (a : String) : substitute value (str a) = str a := by simp [str, substitute]

/-! ## Every rule keeps the facts -/

attribute [local simp] state ended done stuck entry body none_ holds plain ComparisonText.compare
  compared yes no wait waitLeft waitRight meet pair pairs spine along differ ComparisonText.whole question verdict apart
  below tm nil cell ap con bv fv app typeApp lam typeLam imp all typeAll halt appFrame typeAppFrame eval returned reduce
  finished cells ask reply two three zero succ substitute_str str_eq form_eq raw args opt_none EvaluationLocalWords.Payload.nat
  ap_raw lam_raw bv_raw fv_raw cell_args nil_args none_opt Machine.pattern startP Val.term holds_apart
  holds_below

theorem true_state {x c : Atom} {t : Pattern} {fs : List Around} (m : Machine) (start : x = raw (startP t fs))
    (here : c = raw m.pattern) (ends : ∀ e, L.Ends m.term (frames m.around) e → L.Ends t (frames fs) e) :
    Fact L definitions left right (form "at" [x, c]) := by
  subst start here
  exact .state m ends

theorem true_stuck {x h k : Atom} {t u : Pattern} {fs gs : List Around} (start : x = raw (startP t fs)) (head : h = raw u)
    (under : k = raw (stackP gs)) (ends : L.Ends t (frames fs) (.stuck u (frames gs))) :
    Fact L definitions left right (form "ended" [x, form "stuck" [h, k]]) := by
  subst start head under
  exact .ended (.stuck u gs) ends

theorem true_folded {h : Atom} {u : Pattern} (head : h = raw u) (none : L.waiting u = none) :
    Fact L definitions left right (form "entry" [h, .symbol "none"]) := by
  subst head
  exact .folded none

/-- The library's instance of a term. -/
theorem instance_eq {r t : Pattern} {y : Atom}
    (right : Right "instantiate" (form "," [.symbol "z", raw r, raw t]) y) : y = raw (instantiateBVarAt 0 r t) := by
  obtain ⟨q, related, same, answer⟩ := right
  obtain rfl : q = .instantiate 0 r t := Scope.Question.unique related (by rw [← same]; rfl)
  exact answer

/-- The library's lifting of a term past one binder. -/
theorem lifted_eq {t : Pattern} {y : Atom}
    (right : Right "lift" (form "," [.symbol "z", form "s" [.symbol "z"], raw t]) y) : y = raw (liftBVars 0 1 t) := by
  obtain ⟨q, related, same, answer⟩ := right
  obtain rfl : q = .lift 0 1 t := Scope.Question.unique related (by rw [← same]; rfl)
  exact answer

theorem machine_true (laws : Laws L definitions) : ∀ r ∈ machine, ∀ value : String → Atom,
    (∀ check ∈ r.checks, Holds (substitute value check)) →
      (∀ a ∈ r.reads, Fact L definitions left right (substitute value a)) →
        ∀ a ∈ r.makes, Fact L definitions left right (substitute value a) := by
  simp only [machine, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro value <;> simp
  -- the beta of terms asks for its substitution, and goes on with the answer
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i v x gs
    cases v <;> simp at here
    rename_i a b
    exact .library (.ask (relation := "instantiate") ⟨.instantiate 0 x b, rfl, by simp [here, Scope.Question.input]⟩)
  · intro fact answer
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i v x gs
    cases v <;> simp at here
    rename_i a b
    have instance_ := fact_reply (relation := "instantiate") answer
    rw [here.1.2, here.1.1.2] at instance_
    exact true_state (.eval (instantiateBVar x b) gs) start (by simp [here, instance_eq instance_]; rfl)
      fun e later => ends e (.there (laws.beta a b x _) later)
  -- the beta of types
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i v x gs
    cases v <;> simp at here
    rename_i b
    exact .library (.ask (relation := "instantiate") ⟨.instantiate 0 x b, rfl, by simp [here, Scope.Question.input]⟩)
  · intro fact answer
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i v x gs
    cases v <;> simp at here
    rename_i b
    have instance_ := fact_reply (relation := "instantiate") answer
    rw [here.1.2, here.1.1] at instance_
    exact true_state (.eval (instantiateBVar x b) gs) start (by simp [here, instance_eq instance_]; rfl)
      fun e later => ends e (.there (laws.typeBeta b x _) later)
  -- the five values go back to the frames
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨a, b, rfl, first, second⟩, under⟩ := here
    exact true_state (.returned (.lam a b) gs) start (by simp [first, second, under]) ends
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨b, rfl, first⟩, under⟩ := here
    exact true_state (.returned (.typeLam b) gs) start (by simp [first, under]) ends
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨p, q, rfl, first, second⟩, under⟩ := here
    exact true_state (.returned (.imp p q) gs) start (by simp [first, second, under]) ends
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨a, b, rfl, first, second⟩, under⟩ := here
    exact true_state (.returned (.all a b) gs) start (by simp [first, second, under]) ends
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨b, rfl, first⟩, under⟩ := here
    exact true_state (.returned (.typeAll b) gs) start (by simp [first, under]) ends
  -- an application evaluates its function, and a value comes back to it
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨f, x, rfl, first, second⟩, under⟩ := here
    exact true_state (.eval f (.app x :: gs)) start (by simp [first, second, under, stackP])
      fun e later => ends e (.there (laws.app f x _) later)
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i v gs
    obtain ⟨first, under⟩ := here
    cases gs with
    | nil => simp [stackP] at under
    | cons g gs =>
      cases g <;> simp [stackP] at under
      rename_i x
      exact true_state (.app v x gs) start (by simp [first, under]) ends
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨f, x, rfl, first, second⟩, under⟩ := here
    exact true_state (.eval f (.typeApp x :: gs)) start (by simp [first, second, under, stackP])
      fun e later => ends e (.there (laws.typeApp f x _) later)
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i v gs
    obtain ⟨first, under⟩ := here
    cases gs with
    | nil => simp [stackP] at under
    | cons g gs =>
      cases g <;> simp [stackP] at under
      rename_i x
      exact true_state (.typeApp v x gs) start (by simp [first, under]) ends
  -- a value without frames is the end
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i v gs
    obtain ⟨first, under⟩ := here
    cases gs with
    | cons g gs => cases g <;> simp [stackP] at under
    | nil => exact true_state (.finished v) start (by simp [first]) ends
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i v
    rw [start, here]
    exact .ended (.value v) (ends _ (.here (laws.value v)))
  -- a head that does not compute is the end
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨n, rfl, first⟩, under⟩ := here
    exact ⟨true_stuck (u := .bvar n) start (by simp [first]) under (ends _ (.here (laws.bound n _))),
      true_folded (u := .bvar n) (by simp [first]) (laws.folded (by simp))⟩
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨n, rfl, first⟩, under⟩ := here
    exact ⟨true_stuck (u := .fvar n) start (by simp [first]) under (ends _ (.here (laws.free n _))),
      true_folded (u := .fvar n) (by simp [first]) (laws.folded (by simp))⟩
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨ts, rfl, first⟩, under⟩ := here
    exact true_stuck (u := .apply "Named" ts) start (by simp [first]) under (ends _ (.here (laws.atomic (.inl rfl) ts _)))
  · intro fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i u gs
    obtain ⟨⟨ts, rfl, first⟩, under⟩ := here
    exact ⟨true_stuck (u := .apply "Prim" ts) start (by simp [first]) under (ends _ (.here (laws.atomic (.inr rfl) ts _))),
      true_folded (u := .apply "Prim" ts) (by simp [first]) (laws.folded (by simp))⟩
  -- a value that does not match the application is a head
  · intro differs fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i v x gs
    obtain ⟨⟨head, second⟩, under⟩ := here
    have other : ∀ a b, v ≠ .lam a b := by rintro a b rfl; simp at head; exact differs head.1
    replace head : form "ap" [value "v1", value "v2"] = raw v.term := ap_raw.mpr head
    refine ⟨true_stuck (u := v.term) (gs := .app x :: gs) start head (by simp [second, under, stackP])
      (ends _ (.here (laws.unapplied other x _))), true_folded head (laws.folded ?_)⟩
    cases v <;> simp
  · intro differs fact
    obtain ⟨t, fs, m, start, here, ends⟩ := fact_state fact
    cases m <;> simp at here
    rename_i v x gs
    obtain ⟨⟨head, second⟩, under⟩ := here
    have other : ∀ b, v ≠ .typeLam b := by rintro b rfl; simp at head; exact differs head.1
    replace head : form "ap" [value "v1", value "v2"] = raw v.term := ap_raw.mpr head
    refine ⟨true_stuck (u := v.term) (gs := .typeApp x :: gs) start head (by simp [second, under, stackP])
      (ends _ (.here (laws.unapplied_type other x _))), true_folded head (laws.folded ?_)⟩
    cases v <;> simp

theorem stack_app {x k : Atom} {fs : List Around} :
    form "ap" [str "CekFrame_App_0", form "cell" [x, form "cell" [k, .symbol "nil"]]] = raw (stackP fs) →
      ∃ (y : Pattern) (gs : List Around), fs = .app y :: gs ∧ x = raw y ∧ k = raw (stackP gs) := by
  cases fs with
  | nil => simp [stackP]
  | cons g gs => cases g <;> simp [stackP]

theorem stack_typeApp {x k : Atom} {fs : List Around} :
    form "ap" [str "CekFrame_TypeApp_0", form "cell" [x, form "cell" [k, .symbol "nil"]]] = raw (stackP fs) →
      ∃ (y : Pattern) (gs : List Around), fs = .typeApp y :: gs ∧ x = raw y ∧ k = raw (stackP gs) := by
  cases fs with
  | nil => simp [stackP]
  | cons g gs => cases g <;> simp [stackP]

theorem done_value {x : Atom} {f : Final} : form "done" [x] = f.atom → ∃ v : Val, f = .value v ∧ x = raw v.term := by
  cases f <;> simp [Final.atom]

theorem stuck_head {h k : Atom} {f : Final} : form "stuck" [h, k] = f.atom →
    ∃ (u : Pattern) (fs : List Around), f = .stuck u fs ∧ h = raw u ∧ k = raw (stackP fs) := by
  cases f <;> simp [Final.atom]

/-- What an abstract rule makes of true atoms is true. -/
theorem told {reads makes : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)}
    (rule : Mettapedia.GSLT.Control.Comparison.Rule L reads makes) (true_ : ∀ f ∈ reads, Says L f) :
    ∀ f ∈ makes, Says L f :=
  Mettapedia.GSLT.Control.Comparison.says_closed _ _ rule true_

/-- A rule that reads one atom and makes one. -/
theorem told₁ {f g : Mettapedia.GSLT.Control.Comparison.Atom Pattern Key}
    (rule : Mettapedia.GSLT.Control.Comparison.Rule L [f] [g]) (known : Says L f) : Says L g :=
  told rule (List.forall_mem_singleton.mpr known) g (List.mem_singleton_self g)

theorem parts_true (laws : Laws L definitions) : ∀ r ∈ parts, ∀ value : String → Atom,
    (∀ check ∈ r.checks, Holds (substitute value check)) →
      (∀ a ∈ r.reads, Fact L definitions left right (substitute value a)) →
        ∀ a ∈ r.makes, Fact L definitions left right (substitute value a) := by
  simp only [parts, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro value <;> simp
  · intro fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨w, rfl, hw⟩ := done_value hg
    cases v <;> simp at hv
    cases w <;> simp at hw
    rename_i a b a' b'
    obtain rfl : a = a' := raw_injective (hv.1.symm.trans hw.1)
    simp only [hs, hp, hq, hv.2, hw.2]
    exact .pairs [(b, b')] (told₁ (.value (ps := [b]) (qs := [b'])) known)
  · intro differs fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨w, rfl, hw⟩ := done_value hg
    cases v <;> simp at hv
    cases w <;> simp at hw
    rename_i a b a' b'
    have keys : (Val.lam a b).key ≠ (Val.lam a' b').key := fun same => differs (by
      simp only [Val.key, Key.mk.injEq, List.cons.injEq, Slot.fixed.injEq, true_and, and_true] at same
      rw [hv.1, hw.1, same])
    simp only [hs, hp, hq]
    exact .compared (r := false) (told₁ (.clash keys) known)
  · intro fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨w, rfl, hw⟩ := done_value hg
    cases v <;> simp at hv
    cases w <;> simp at hw
    rename_i b b'
    simp only [hs, hp, hq, hv, hw]
    exact .pairs [(b, b')] (told₁ (.value (ps := [b]) (qs := [b'])) known)
  · intro fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨w, rfl, hw⟩ := done_value hg
    cases v <;> simp at hv
    cases w <;> simp at hw
    rename_i b c b' c'
    simp only [hs, hp, hq, hv, hw]
    exact .pairs [(b, b'), (c, c')] (told₁ (.value (ps := [b, c]) (qs := [b', c'])) known)
  · intro fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨w, rfl, hw⟩ := done_value hg
    cases v <;> simp at hv
    cases w <;> simp at hw
    rename_i a b a' b'
    obtain rfl : a = a' := raw_injective (hv.1.symm.trans hw.1)
    simp only [hs, hp, hq, hv.2, hw.2]
    exact .pairs [(b, b')] (told₁ (.value (ps := [b]) (qs := [b'])) known)
  · intro differs fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨w, rfl, hw⟩ := done_value hg
    cases v <;> simp at hv
    cases w <;> simp at hw
    rename_i a b a' b'
    have keys : (Val.all a b).key ≠ (Val.all a' b').key := fun same => differs (by
      simp only [Val.key, Key.mk.injEq, List.cons.injEq, Slot.fixed.injEq, true_and, and_true] at same
      rw [hv.1, hw.1, same])
    simp only [hs, hp, hq]
    exact .compared (r := false) (told₁ (.clash keys) known)
  · intro fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨w, rfl, hw⟩ := done_value hg
    cases v <;> simp at hv
    cases w <;> simp at hw
    rename_i b b'
    simp only [hs, hp, hq, hv, hw]
    exact .pairs [(b, b')] (told₁ (.value (ps := [b]) (qs := [b'])) known)
  -- frames
  · intro fact
    obtain ⟨p, q, u, ks, ls, fs, gs, hs, hp, hq, hu, hk, hl, hf, hg, known⟩ := fact_spine fact
    obtain ⟨x, fs, rfl, hx, hf⟩ := stack_app hf
    obtain ⟨y, gs, rfl, hy, hg⟩ := stack_app hg
    simp only [hs, hp, hq, hu, hk, hl, hx, hy, hf, hg]
    exact .along [(x, y)] (told₁ .spineNext known)
  · intro fact
    obtain ⟨p, u, ks, fs, hp, hk, hu, hf, same⟩ := fact_whole fact
    obtain ⟨x, fs, rfl, hx, hf⟩ := stack_app hf
    simp only [hp, hk, hu, hx, hf]
    exact .whole (t := .apply "App" [u, x]) (same.trans (laws.plug_cons u (.app x) _))
  · intro fact
    obtain ⟨p, q, u, ks, ls, fs, gs, hs, hp, hq, hu, hk, hl, hf, hg, known⟩ := fact_spine fact
    obtain ⟨x, fs, rfl, hx, hf⟩ := stack_typeApp hf
    obtain ⟨y, gs, rfl, hy, rest⟩ := stack_typeApp hg
    obtain rfl : x = y := raw_injective (hx.symm.trans hy)
    simp only [hs, hp, hq, hu, hk, hl, hf, rest]
    exact .along [] (told₁ .spineNext known)
  · intro fact
    obtain ⟨p, u, ks, fs, hp, hk, hu, hf, same⟩ := fact_whole fact
    obtain ⟨x, fs, rfl, hx, hf⟩ := stack_typeApp hf
    simp only [hp, hk, hu, hx, hf]
    exact .whole (t := .apply "TypeApp" [u, x]) (same.trans (laws.plug_cons u (.typeApp x) _))
  · intro differs fact
    obtain ⟨p, q, u, ks, ls, fs, gs, hs, hp, hq, hu, hk, hl, hf, hg, known⟩ := fact_spine fact
    obtain ⟨x, fs, rfl, hx, hf⟩ := stack_typeApp hf
    obtain ⟨y, gs, rfl, hy, hg⟩ := stack_typeApp hg
    have keys : typeAppKey x ≠ typeAppKey y := fun same => differs (by
      simp only [typeAppKey, Key.mk.injEq, List.cons.injEq, Slot.fixed.injEq, true_and, and_true] at same
      rw [hx, hy, same])
    simp only [hs, hp, hq, hu, hk, hl]
    exact .differ (told₁ (.spineClash keys) known)

/-- Nothing waits at a head that has such an entry. -/
theorem entry_none {x : Atom} (fact : Fact L definitions left right (form "entry" [x, .symbol "none"])) {u : Pattern}
    (head : x = raw u) : L.waiting u = none := by
  rcases fact_entry fact with ⟨w, same, -, none⟩ | ⟨w, t, i, same, other, -⟩
  · rwa [raw_injective (head.symm.trans same)]
  · simp [form] at other

/-- A definition waits at a head that has such an entry. -/
theorem entry_body {x i t : Atom} (fact : Fact L definitions left right (form "entry" [x, form "body" [i, t]]))
    {u : Pattern} (head : x = raw u) : ∃ (n : ℕ) (w : Pattern), i = place n ∧ t = raw w ∧ L.waiting u = some (n, w) := by
  rcases fact_entry fact with ⟨w, same, other, -⟩ | ⟨w, t, i, same, shape, found⟩
  · simp [form] at other
  · simp at shape
    rw [raw_injective (head.symm.trans same)]
    exact ⟨i, t, shape.1, shape.2, found⟩

/-- An evaluation that begins. -/
theorem true_start {x k : Atom} {t : Pattern} {fs : List Around} (term : x = raw t) (under : k = raw (stackP fs)) :
    Fact L definitions left right (form "at" [form "ap" [str "CekEval_Tm", form "cell" [x, form "cell" [k, .symbol "nil"]]],
      form "ap" [str "CekEval_Tm", form "cell" [x, form "cell" [k, .symbol "nil"]]]]) := by
  subst term under
  exact .state (.eval t fs) fun _ ends => ends

theorem place_lt {m n : ℕ} {a b : Int} (first : place m = .grounded (.int a)) (second : place n = .grounded (.int b))
    (lt : a < b) : m < n := by
  simp only [place, Atom.grounded.injEq, GroundedValue.int.injEq] at first second
  omega

theorem place_eq {m n : ℕ} : place m = place n ↔ m = n := by simp [place]

/-- A value whose constructor is plain is no abstraction. -/
theorem plain_value {c xs : Atom} {v : Val} (fact : Fact L definitions left right (form "plain" [c]))
    (same : form "ap" [c, xs] = raw v.term) : (∀ a b, v ≠ .lam a b) ∧ ∀ b, v ≠ .typeLam b := by
  obtain ⟨d, rfl, listed⟩ := fact_plain fact
  constructor
  · rintro a b rfl
    simp at same
    simp [same.1] at listed
  · rintro b rfl
    simp at same
    simp [same.1] at listed

theorem questions_true (laws : Laws L definitions) : ∀ r ∈ questions, ∀ value : String → Atom,
    (∀ check ∈ r.checks, Holds (substitute value check)) →
      (∀ a ∈ r.reads, Fact L definitions left right (substitute value a)) →
        ∀ a ∈ r.makes, Fact L definitions left right (substitute value a) := by
  simp only [questions, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro value <;> simp
  · intro differs fact
    obtain ⟨p, q, hs, hp, hq⟩ := fact_compare fact
    have ne : p ≠ q := fun same => differs (by rw [hp, hq, same])
    refine ⟨true_start (fs := []) hp rfl, true_start (fs := []) hq rfl, ?_⟩
    simp only [hp, hq]
    exact .wait (fs := []) (gs := []) (told (.ask ne) (by simp [Says]) _ (by simp [frames]))
  · intro fact waits
    obtain ⟨p, q, u, ks, ls, hs, hp, hq, hu, hk, hl, known⟩ := fact_differ fact
    obtain ⟨n, w, hn, hw, found⟩ := entry_body waits hu
    refine ⟨true_start hw hk, true_start hw hl, ?_⟩
    simp only [hp, hq, hw, hk, hl]
    exact .wait (told (.again found) (List.forall_mem_singleton.mpr known) _ (by simp))
  -- two names wait, and the one declared later is on the right, or on the left
  · intro differs m hm n hn lt fact first second
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hg
    obtain ⟨i, t, hi, ht, found⟩ := entry_body first hu
    obtain ⟨j, v, hj, hv, other⟩ := entry_body second hw
    have ne : u ≠ w := fun same => differs (by rw [hu, hw, same])
    have later : i < j := place_lt (hi.symm.trans hm) (hj.symm.trans hn) lt
    refine ⟨true_start hv hl, ?_⟩
    simp only [hp, hq, hu, hk, hv, hl]
    exact .waitRight (.stuck u fs) (told (.rightHead ne other fun k x held => by
      rw [found] at held; cases held; simp [laws.later, later]) (List.forall_mem_singleton.mpr known) _ (by simp [Final.end_]))
  · intro differs m hm n hn lt fact first second
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hg
    obtain ⟨i, t, hi, ht, found⟩ := entry_body first hu
    obtain ⟨j, v, hj, hv, other⟩ := entry_body second hw
    have ne : u ≠ w := fun same => differs (by rw [hu, hw, same])
    have later : j < i := place_lt (hj.symm.trans hm) (hi.symm.trans hn) lt
    refine ⟨true_start ht hk, ?_⟩
    simp only [hp, hq, hw, hk, ht, hl]
    exact .waitLeft (.stuck w gs) (told (.leftHead ne found fun k x held => by
      rw [other] at held; cases held; simp [laws.later, later.le]) (List.forall_mem_singleton.mpr known) _
        (by simp [Final.end_]))
  · intro differs fact first second
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hg
    obtain ⟨i, t, hi, ht, found⟩ := entry_body first hu
    obtain ⟨j, v, hj, hv, other⟩ := entry_body second hw
    have ne : u ≠ w := fun same => differs (by rw [hu, hw, same])
    obtain rfl : i = j := place_eq.mp (hi.symm.trans hj)
    refine ⟨true_start ht hk, ?_⟩
    simp only [hp, hq, hw, hk, ht, hl]
    exact .waitLeft (.stuck w gs) (told (.leftHead ne found fun k x held => by
      rw [other] at held; cases held; simp [laws.later]) (List.forall_mem_singleton.mpr known) _ (by simp [Final.end_]))
  -- only one name waits
  · intro fact first second
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hg
    have none := entry_none first hu
    obtain ⟨j, v, hj, hv, other⟩ := entry_body second hw
    have ne : u ≠ w := by rintro rfl; rw [none] at other; cases other
    refine ⟨true_start hv hl, ?_⟩
    simp only [hp, hq, hu, hk, hv, hl]
    exact .waitRight (.stuck u fs) (told (.rightHead ne other fun k x held => by rw [none] at held; cases held)
      (List.forall_mem_singleton.mpr known) _ (by simp [Final.end_]))
  · intro fact first second
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hg
    obtain ⟨i, t, hi, ht, found⟩ := entry_body first hu
    have none := entry_none second hw
    have ne : u ≠ w := by rintro rfl; rw [none] at found; cases found
    refine ⟨true_start ht hk, ?_⟩
    simp only [hp, hq, hw, hk, ht, hl]
    exact .waitLeft (.stuck w gs) (told (.leftHead ne found fun k x held => by rw [none] at held; cases held)
      (List.forall_mem_singleton.mpr known) _ (by simp [Final.end_]))
  -- a value that no equation is about, and a name
  · intro fact plain_ waits
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hg
    obtain ⟨i, t, hi, ht, found⟩ := entry_body waits hw
    refine ⟨true_start ht hl, ?_⟩
    simp only [hp, hq, ht, hl, hv]
    exact .waitRight (.value v) (told (.fireRight (laws.noView (plain_value plain_ hv) _) found)
      (List.forall_mem_singleton.mpr known) _ (by simp [Final.end_]))
  · intro fact plain_ waits
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hf
    obtain ⟨v, rfl, hv⟩ := done_value hg
    obtain ⟨i, t, hi, ht, found⟩ := entry_body waits hw
    refine ⟨true_start ht hl, ?_⟩
    simp only [hp, hq, ht, hl, hv]
    exact .waitLeft (.value v) (told (.fireLeft (laws.noView (plain_value plain_ hv) _) found)
      (List.forall_mem_singleton.mpr known) _ (by simp [Final.end_]))

theorem stackP_injective : ∀ {fs gs : List Around}, stackP fs = stackP gs → fs = gs
  | [], [], _ => rfl
  | [], .app _ :: _, same => by simp [stackP] at same
  | [], .typeApp _ :: _, same => by simp [stackP] at same
  | .app _ :: _, [], same => by simp [stackP] at same
  | .typeApp _ :: _, [], same => by simp [stackP] at same
  | .app _ :: _, .typeApp _ :: _, same => by simp [stackP] at same
  | .typeApp _ :: _, .app _ :: _, same => by simp [stackP] at same
  | .app x :: fs, .app y :: gs, same => by
      simp only [stackP, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
      rw [same.1, stackP_injective same.2]
  | .typeApp x :: fs, .typeApp y :: gs, same => by
      simp only [stackP, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
      rw [same.1, stackP_injective same.2]

/-- A head under its frames, put together. -/
theorem put_together (laws : Laws L definitions) {h k t : Atom} {u : Pattern} {fs : List Around}
    (fact : Fact L definitions left right (form "whole" [h, k, t, form "ap" [str "CekHalt_Tm", .symbol "nil"]]))
    (head : h = raw u) (under : k = raw (stackP fs)) : t = raw (L.plug u (frames fs)) := by
  obtain ⟨p, w, ks, rest, hp, hk, hw, hr, same⟩ := fact_whole fact
  obtain rfl : p = u := raw_injective (hp.symm.trans head)
  obtain rfl : ks = fs := stackP_injective (raw_injective (hk.symm.trans under))
  obtain rfl : rest = [] := by
    cases rest with
    | nil => rfl
    | cons g gs => cases g <;> simp [stackP] at hr
  rw [same, show frames [] = [] from rfl, laws.plug_nil]
  exact hw

theorem etas_true (laws : Laws L definitions) : ∀ r ∈ etas, ∀ value : String → Atom,
    (∀ check ∈ r.checks, Holds (substitute value check)) →
      (∀ a ∈ r.reads, Fact L definitions left right (substitute value a)) →
        ∀ a ∈ r.makes, Fact L definitions left right (substitute value a) := by
  simp only [etas, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro value <;> simp
  -- a head under its frames has been put together, and is lifted
  · intro fact
    obtain ⟨p, u, ks, fs, hp, hk, hu, hf, same⟩ := fact_whole fact
    simp only [hu]
    exact .library (.ask (relation := "lift") ⟨.lift 0 1 u, rfl, rfl⟩)
  · intro fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hg
    simp only [hu, hk]
    exact .whole rfl
  · intro fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    simp only [hu, hk]
    exact .whole rfl
  -- the eta of terms
  · intro fact whole lifted
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hg
    cases v <;> simp at hv
    rename_i a b
    have answer := fact_reply (relation := "lift") lifted
    rw [put_together laws whole hu hk] at answer
    simp only [hs, hp, hq, hv.2, lifted_eq answer]
    exact .pairs [(b, .apply "App" [liftBVars 0 1 (L.plug u (frames fs)), .bvar 0])]
      (told (.viewRight (laws.eta a b _)) (List.forall_mem_singleton.mpr known) _ (by simp [Val.parts]))
  · intro fact whole lifted
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    obtain ⟨v, rfl, hv⟩ := done_value hg
    cases v <;> simp at hv
    rename_i a b
    have answer := fact_reply (relation := "lift") lifted
    rw [put_together laws whole hu hk] at answer
    simp only [hs, hp, hq, hv.2, lifted_eq answer]
    exact .pairs [(.apply "App" [liftBVars 0 1 (L.plug u (frames fs)), .bvar 0], b)]
      (told (.viewLeft (laws.eta a b _)) (List.forall_mem_singleton.mpr known) _ (by simp [Val.parts]))
  -- the eta of types
  · intro fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hg
    simp only [hu, hk]
    exact .whole rfl
  · intro fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    simp only [hu, hk]
    exact .whole rfl
  · intro fact whole lifted
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hg
    cases v <;> simp at hv
    rename_i b
    have answer := fact_reply (relation := "lift") lifted
    rw [put_together laws whole hu hk] at answer
    simp only [hs, hp, hq, hv, lifted_eq answer]
    exact .pairs [(b, .apply "TypeApp" [liftBVars 0 1 (L.plug u (frames fs)), .bvar 0])]
      (told (.viewRight (laws.typeEta b _)) (List.forall_mem_singleton.mpr known) _ (by simp [Val.parts]))
  · intro fact whole lifted
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    obtain ⟨v, rfl, hv⟩ := done_value hg
    cases v <;> simp at hv
    rename_i b
    have answer := fact_reply (relation := "lift") lifted
    rw [put_together laws whole hu hk] at answer
    simp only [hs, hp, hq, hv, lifted_eq answer]
    exact .pairs [(.apply "TypeApp" [liftBVars 0 1 (L.plug u (frames fs)), .bvar 0], b)]
      (told (.viewLeft (laws.typeEta b _)) (List.forall_mem_singleton.mpr known) _ (by simp [Val.parts]))

theorem startP_injective {t u : Pattern} {fs gs : List Around} (same : startP t fs = startP u gs) : t = u ∧ fs = gs := by
  simp only [startP, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
  exact ⟨same.1, stackP_injective same.2⟩

/-- The end of an evaluation that is awaited. -/
theorem ended_at {x e : Atom} (fact : Fact L definitions left right (form "ended" [x, e])) {t : Pattern} {fs : List Around}
    (start : x = raw (startP t fs)) : ∃ f : Final, e = f.atom ∧ L.Ends t (frames fs) f.end_ := by
  obtain ⟨u, gs, f, same, he, ends⟩ := fact_ended fact
  obtain ⟨rfl, rfl⟩ := startP_injective (raw_injective (start.symm.trans same))
  exact ⟨f, he, ends⟩

theorem pairList_nil {ps : List (Pattern × Pattern)} (same : Atom.symbol "nil" = pairList ps) : ps = [] := by
  cases ps with
  | nil => rfl
  | cons p ps => simp [pairList, form] at same

theorem pairList_cons {s x y r : Atom} {ps : List (Pattern × Pattern)}
    (same : form "cell" [form "pair" [s, x, y], r] = pairList ps) :
    ∃ (p q : Pattern) (rest : List (Pattern × Pattern)), ps = (p, q) :: rest ∧ s = tm ∧ x = raw p ∧ y = raw q ∧
      r = pairList rest := by
  cases ps with
  | nil => simp [pairList, form] at same
  | cons p ps =>
    simp [pairList] at same
    exact ⟨p.1, p.2, ps, rfl, same.1.1, same.1.2.1, same.1.2.2, same.2⟩

/-- An answer that is there is the comparison's. -/
theorem answer_at {s x y r : Atom} (fact : Fact L definitions left right (form "compared" [s, x, y, r])) {p q : Pattern}
    (first : x = raw p) (second : y = raw q) : ∃ v : Bool, r = bit v ∧ Says L (.answer p q v) := by
  obtain ⟨p', q', v, -, hp, hq, hr, known⟩ := fact_compared fact
  obtain rfl := raw_injective (first.symm.trans hp)
  obtain rfl := raw_injective (second.symm.trans hq)
  exact ⟨v, hr, known⟩

theorem bit_yes {v : Bool} (same : Atom.symbol "yes" = bit v) : v = true := by cases v <;> simp [bit] at same ⊢

theorem bit_no {v : Bool} (same : Atom.symbol "no" = bit v) : v = false := by cases v <;> simp [bit] at same ⊢

/-- The label of a value's key is its constructor. -/
theorem value_label {c xs : Atom} {v : Val} (same : form "ap" [c, xs] = raw v.term) : c = str v.key.label := by
  cases v <;> simp at same <;> simp [Val.key, same]

theorem stack_halt {c : Atom} {fs : List Around} (same : form "ap" [c, .symbol "nil"] = raw (stackP fs)) :
    fs = [] ∧ c = str "CekHalt_Tm" := by
  cases fs with
  | nil => simpa [stackP] using same
  | cons g gs => cases g <;> simp [stackP] at same <;> exact absurd same.2 (by simp [form])

/-- Frames that differ in their first constructor. -/
theorem stacks_apart {c d xs ys : Atom} {fs gs : List Around} (first : form "ap" [c, xs] = raw (stackP fs))
    (second : form "ap" [d, ys] = raw (stackP gs)) (differs : c ≠ d) {a b h : Pattern} {k l : List (Frame Pattern Key)}
    (known : Says L (.spine a b h k l (frames fs) (frames gs))) : Says L (.differ a b h k l) := by
  cases fs with
  | nil =>
    cases gs with
    | nil =>
      simp [stackP] at first second
      exact absurd (first.1.trans second.1.symm) differs
    | cons g gs => exact told₁ (.spineShort (by simp [frames])) known
  | cons f fs =>
    cases gs with
    | nil => exact told₁ (.spineShort (by simp [frames])) known
    | cons g gs =>
      cases f <;> cases g <;> simp [stackP] at first second
      · exact absurd (first.1.trans second.1.symm) differs
      · exact told₁ (.spineClash (by simp [appKey, typeAppKey])) known
      · exact told₁ (.spineClash (by simp [appKey, typeAppKey])) known
      · exact absurd (first.1.trans second.1.symm) differs

theorem common_true (laws : Laws L definitions) : ∀ r ∈ common, ∀ value : String → Atom,
    (∀ check ∈ r.checks, Holds (substitute value check)) →
      (∀ a ∈ r.reads, Fact L definitions left right (substitute value a)) →
        ∀ a ∈ r.makes, Fact L definitions left right (substitute value a) := by
  simp only [common, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro value <;> simp
  -- a definition
  · intro fact
    obtain ⟨n, x, u, hn, hx, member⟩ := fact_holds fact
    simp at hx
    simp only [hn, hx]
    exact .waits (h := .apply "Named" [x]) (laws.defined member)
  -- a term and itself
  · intro fact
    obtain ⟨p, q, hs, hp, hq⟩ := fact_compare fact
    obtain rfl := raw_injective (hp.symm.trans hq)
    simp only [hs, hp]
    exact .compared (r := true) (told₁ (.same p) trivial)
  -- the awaited ends meet
  · intro fact first second
    obtain ⟨p, q, t, u, fs, gs, hs, hp, hq, hx, hy, known⟩ := fact_wait fact
    obtain ⟨f, hf, endF⟩ := ended_at first hx
    obtain ⟨g, hg, endG⟩ := ended_at second hy
    simp only [hs, hp, hq, hf, hg]
    exact .meet f g fun r answers => known _ _ endF endG r answers
  · intro fact first
    obtain ⟨p, q, t, fs, g, hs, hp, hq, hx, hw, known⟩ := fact_waitLeft fact
    obtain ⟨f, hf, endF⟩ := ended_at first hx
    simp only [hs, hp, hq, hf, hw]
    exact .meet f g fun r answers => known _ endF r answers
  · intro fact second
    obtain ⟨p, q, u, gs, f, hs, hp, hq, hv, hy, known⟩ := fact_waitRight fact
    obtain ⟨g, hg, endG⟩ := ended_at second hy
    simp only [hs, hp, hq, hv, hg]
    exact .meet f g fun r answers => known _ endG r answers
  -- two values of two constructors
  · intro differs fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨w, rfl, hw⟩ := done_value hg
    have keys : v.key ≠ w.key := fun same => differs (by rw [value_label hv, value_label hw, same])
    simp only [hs, hp, hq]
    exact .compared (r := false) (told₁ (.clash keys) known)
  -- parts
  · intro fact
    obtain ⟨p, q, ps, hs, hp, hq, hr, known⟩ := fact_pairs fact
    obtain rfl := pairList_nil hr
    simp only [hs, hp, hq]
    exact .compared (r := true) (told₁ .pairsEnd known)
  · intro fact
    obtain ⟨p, q, ps, hs, hp, hq, hr, known⟩ := fact_pairs fact
    obtain ⟨x, y, rest, rfl, ht, hx, hy, hrest⟩ := pairList_cons hr
    simp only [ht, hx, hy]
    exact .compare x y
  · intro fact answer
    obtain ⟨p, q, ps, hs, hp, hq, hr, known⟩ := fact_pairs fact
    obtain ⟨x, y, rest, rfl, ht, hx, hy, hrest⟩ := pairList_cons hr
    obtain ⟨v, hv, found⟩ := answer_at answer hx hy
    obtain rfl := bit_yes hv
    simp only [hs, hp, hq, hrest]
    exact .pairs rest (told .pairsYes (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨known, found⟩) _ (by simp))
  · intro fact answer
    obtain ⟨p, q, ps, hs, hp, hq, hr, known⟩ := fact_pairs fact
    obtain ⟨x, y, rest, rfl, ht, hx, hy, hrest⟩ := pairList_cons hr
    obtain ⟨v, hv, found⟩ := answer_at answer hx hy
    obtain rfl := bit_no hv
    simp only [hs, hp, hq]
    exact .compared (r := false) (told .pairsNo (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨known, found⟩) _ (by simp))
  -- one head: its frames
  · intro fact
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hg
    obtain rfl := raw_injective (hu.symm.trans hw)
    simp only [hs, hp, hq, hu, hk, hl]
    exact .spine (told₁ .head known)
  · intro fact
    obtain ⟨p, q, u, ks, ls, fs, gs, hs, hp, hq, hu, hk, hl, hf, hg, known⟩ := fact_spine fact
    obtain ⟨rfl, -⟩ := stack_halt hf
    obtain ⟨rfl, -⟩ := stack_halt hg
    simp only [hs, hp, hq]
    exact .compared (r := true) (told₁ .spineEnd known)
  · intro differs fact
    obtain ⟨p, q, u, ks, ls, fs, gs, hs, hp, hq, hu, hk, hl, hf, hg, known⟩ := fact_spine fact
    simp only [hs, hp, hq, hu, hk, hl]
    exact .differ (stacks_apart hf hg differs known)
  · intro fact
    obtain ⟨p, q, u, ks, ls, fs, gs, ps, hs, hp, hq, hu, hk, hl, hr, hf, hg, known⟩ := fact_along fact
    obtain rfl := pairList_nil hr
    simp only [hs, hp, hq, hu, hk, hl, hf, hg]
    exact .spine (told₁ .alongEnd known)
  · intro fact
    obtain ⟨p, q, u, ks, ls, fs, gs, ps, hs, hp, hq, hu, hk, hl, hr, hf, hg, known⟩ := fact_along fact
    obtain ⟨x, y, rest, rfl, ht, hx, hy, hrest⟩ := pairList_cons hr
    simp only [ht, hx, hy]
    exact .compare x y
  · intro fact answer
    obtain ⟨p, q, u, ks, ls, fs, gs, ps, hs, hp, hq, hu, hk, hl, hr, hf, hg, known⟩ := fact_along fact
    obtain ⟨x, y, rest, rfl, ht, hx, hy, hrest⟩ := pairList_cons hr
    obtain ⟨v, hv, found⟩ := answer_at answer hx hy
    obtain rfl := bit_yes hv
    simp only [hs, hp, hq, hu, hk, hl, hf, hg, hrest]
    exact .along rest (told .alongYes (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨known, found⟩) _ (by simp))
  · intro fact answer
    obtain ⟨p, q, u, ks, ls, fs, gs, ps, hs, hp, hq, hu, hk, hl, hr, hf, hg, known⟩ := fact_along fact
    obtain ⟨x, y, rest, rfl, ht, hx, hy, hrest⟩ := pairList_cons hr
    obtain ⟨v, hv, found⟩ := answer_at answer hx hy
    obtain rfl := bit_no hv
    simp only [hs, hp, hq, hu, hk, hl]
    exact .differ (told .alongNo (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨known, found⟩) _ (by simp))
  -- nothing waits
  · intro fact none
    obtain ⟨p, q, u, ks, ls, hs, hp, hq, hu, hk, hl, known⟩ := fact_differ fact
    simp only [hs, hp, hq]
    exact .compared (r := false) (told₁ (.differNo (entry_none none hu)) known)
  · intro differs fact first second
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨u, fs, rfl, hu, hk⟩ := stuck_head hf
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hg
    have ne : u ≠ w := fun same => differs (by rw [hu, hw, same])
    simp only [hs, hp, hq]
    exact .compared (r := false) (told₁ (.apart ne (entry_none first hu) (entry_none second hw)) known)
  · intro fact plain_ none
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨v, rfl, hv⟩ := done_value hf
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hg
    simp only [hs, hp, hq]
    exact .compared (r := false) (told₁ (.foldedRight (laws.noView (plain_value plain_ hv) _) (entry_none none hw)) known)
  · intro fact plain_ none
    obtain ⟨p, q, f, g, hs, hp, hq, hf, hg, known⟩ := fact_meet fact
    obtain ⟨w, gs, rfl, hw, hl⟩ := stuck_head hf
    obtain ⟨v, rfl, hv⟩ := done_value hg
    simp only [hs, hp, hq]
    exact .compared (r := false) (told₁ (.foldedLeft (laws.noView (plain_value plain_ hv) _) (entry_none none hw)) known)
  -- the verdict
  · intro fact answer
    obtain ⟨hs, hp, hq⟩ := fact_question fact
    obtain ⟨v, hv, found⟩ := answer_at answer hp hq
    simp only [hv]
    exact .verdict found

end Facts

end Mettapedia.Languages.Megalodon.ComparisonText
