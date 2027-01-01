module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PairedEdits

/-!
# Replacement of a binding rule and the depth of a distinguishing test

In the Truth, Quote, Bind, single binding arm and If fragment, a held
binding inserts one quote around the answer. A raw binding substitutes
the answer itself. The rules below use higher-order bodies on closed
data. They cover neither the rest of the dialect nor open unification.

For a sequence of identity bodies in either order, a truth test succeeds
exactly when the initial read and the raw reads have removed every
quote from True. This explains why two individually invisible edits can
be visible together even when neither rule is additive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.BindingEdits

inductive Datum where
  | bit (b : Bool)
  | quote (x : Datum)
  deriving DecidableEq

inductive Site where
  | sequence | arm
  deriving DecidableEq

inductive Term where
  | data (x : Datum)
  | bind (site : Site) (input : Term) (body : Datum → Term)
  | branch (test yes no : Term)

abbrev Policy := Site → Bool

def insert (raw : Bool) (x : Datum) := if raw then x else .quote x

def Datum.read : Datum → Datum
  | .bit b => .bit b
  | .quote x => x

def eval (p : Policy) : Term → Datum
  | .data x => x.read
  | .bind s input body => eval p (body (insert (p s) (eval p input)))
  | .branch test yes no =>
    if eval p test = .bit true then eval p yes else eval p no

/-- Big steps for the fragment. The bodies receive the substituted data
as a single argument. Only the chosen branch is evaluated. -/
inductive Derives (p : Policy) : Term → Datum → Prop
  | bit {b} : Derives p (.data (.bit b)) (.bit b)
  | quote {x} : Derives p (.data (.quote x)) x
  | held {s input body x y} (select : p s = false)
      (arg : Derives p input x) (use : Derives p (body (.quote x)) y) :
      Derives p (.bind s input body) y
  | raw {s input body x y} (select : p s = true)
      (arg : Derives p input x) (use : Derives p (body x) y) :
      Derives p (.bind s input body) y
  | yes {test a b y} (condition : Derives p test (.bit true)) (thenArm : Derives p a y) :
      Derives p (.branch test a b) y
  | no {test a b x y} (condition : Derives p test x) (apart : x ≠ .bit true)
      (elseArm : Derives p b y) : Derives p (.branch test a b) y

theorem derives_iff (p : Policy) (t : Term) (x : Datum) : Derives p t x ↔ eval p t = x := by
  constructor
  · intro step
    induction step with
    | bit | quote => rfl
    | held eq _ _ left right | raw eq _ _ left right =>
      simp only [eval,left,eq,insert] at *
      simpa using right
    | yes _ _ cond chosen => simp [eval,cond,chosen]
    | no _ apart _ cond chosen => simp [eval,cond,apart,chosen]
  · rintro rfl
    induction t with
    | data x => cases x <;> constructor
    | bind s input body ih jh =>
      rw [eval]
      cases h : p s with
      | false => exact .held h ih (jh _)
      | true => exact .raw h ih (jh _)
    | branch test yes no cond left right =>
      rw [eval]
      split
      · rename_i h
        rw [h] at cond
        exact .yes cond left
      · rename_i h
        exact .no cond h right

def quoted (b : Bool) : ℕ → Datum
  | 0 => .bit b
  | n+1 => .quote (quoted b n)

def chain : List Site → Term → Term
  | [], t => t
  | s :: ss, t => .bind s (chain ss t) Term.data

def cost (p : Policy) (ss : List Site) := (ss.filter p).length

theorem reads (p : Policy) (b : Bool) (n : ℕ) (ss : List Site) :
    eval p (chain ss (.data (quoted b n))) = quoted b (n - (1 + cost p ss)) := by
  have one (k : ℕ) : (quoted b k).read = quoted b (k - 1) := by cases k <;> rfl
  induction ss with
  | nil => simpa [chain,eval,cost] using one n
  | cons s ss ih =>
    rw [chain,eval,ih,eval]
    cases h : p s with
    | false => simp [insert,Datum.read,cost,h]
    | true =>
      simp only [insert,↓reduceIte,one]
      unfold cost
      simp only [List.filter_cons,h,↓reduceIte,List.length_cons]
      congr 1

def ask (ss : List Site) (n : ℕ) :=
  Term.branch (chain ss (.data (quoted true n))) (.data (.bit true)) (.data (.bit false))

theorem positive (p : Policy) (ss : List Site) (n : ℕ) :
    Derives p (ask ss n) (.bit true) ↔ n ≤ 1 + cost p ss := by
  rw [derives_iff,ask,eval,reads]
  cases h : n - (1 + cost p ss) with
  | zero => simp [eval,quoted,Datum.read]; omega
  | succ k => simp [eval,quoted,Datum.read]; omega

/-- A witness to the interaction for this specific observer. The two
edits may still be visible separately in an intermediate value. -/
def Together (ss : List Site) (n : ℕ) : Prop :=
  ¬ Derives (fun _ => false) (ask ss n) (.bit true) ∧
  ¬ Derives (fun x => decide (x = .sequence)) (ask ss n) (.bit true) ∧
  ¬ Derives (fun x => decide (x = .arm)) (ask ss n) (.bit true) ∧
    Derives (fun _ => true) (ask ss n) (.bit true)

theorem interaction (ss : List Site) (n : ℕ) :
    Together ss n ↔
      1 + max (ss.count .sequence) (ss.count .arm) < n ∧ n ≤ 1 + ss.length := by
  simp only [Together,positive, cost]
  have count (s : Site) : (ss.filter (fun x => decide (x = s))).length = ss.count s := by
    have e : (fun x => decide (x = s)) = (fun x => x == s) := by
      funext x
      cases x <;> cases s <;> rfl
    rw [e, List.count_eq_length_filter]
  rw [count,count]
  simp
  omega

theorem triple (n : ℕ) :
    Together [.sequence,.arm] n ↔ n = 3 := by
  rw [interaction]
  change 1 + max 1 1 < n ∧ n ≤ 1 + 2 ↔ _
  omega

end Mettapedia.GSLT.Compilation.AnswerSearch.BindingEdits
