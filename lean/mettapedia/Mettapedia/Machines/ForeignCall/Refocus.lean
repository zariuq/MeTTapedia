module

public import Mettapedia.Machines.ForeignCall.Terms

/-!
# Refocusing a closed request with any number of callers

The source constructs a new term around each answer occurrence. The
machine keeps a stack of saved callers and gives the same stack to
each alternative. Only a value reaching a caller fills its register.
Failure and absence bypass that return step.

See Biernacka, Charatonik and Zielińska, *Generalized Refocusing*
(FSCD 2017) and the kinded formulation in `Machines.Refocusing`.
Here one contraction can additionally yield a whole list of residuals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ForeignCall

variable {V Q W E : Type}

def emit (saved : List (Frame V Q)) (w : W) (v : V) : Pulse V W E (Job V Q) :=
  match saved with
  | [] => .answer v
  | f :: fs => .next w [] [⟨f.receive v,fs⟩]

/-- Park a residual under the original caller, before the next untried
choice. Only an exhausted, still unanswered question can run `miss`. -/
def receive (saved : List (Frame V Q)) (miss : Code V Q) (v : Visit V Q W E) :
    Pulse V W E (Job V Q) :=
  match v.reply with
  | .failure e => .failed v.world v.effects e
  | .page xs next =>
    let after := if xs.isEmpty then miss else Code.stop
    let tail := match next with
      | some q => [Job.mk (.foreign q after) saved]
      | none => if xs.isEmpty then [Job.mk miss saved] else []
    .next v.world v.effects ((xs.map (fun x => Job.mk (.returned x) saved)) ++ tail)

/-- Pushing a caller is internal to the current step. This structural
recursion charges no extra external call for crossing a binder. -/
def dispatch (host : Host V Q W E) (w : W) :
    Code V Q → List (Frame V Q) → Pulse V W E (Job V Q)
  | .returned v, fs => emit fs w v
  | .stop, _ => .next w [] []
  | .foreign q miss, fs => receive fs miss (host q w)
  | .split a b, fs => .next w [] [⟨a,fs⟩,⟨b,fs⟩]
  | .store p dst saved k, fs => dispatch host w p (⟨dst,saved,k⟩ :: fs)

def unpack : Pulse V W E (Job V Q) → Pulse V W E (Term V Q)
  | .answer v => .answer v
  | .next s es js => .next s es (js.map Job.readback)
  | .failed s es e => .failed s es e

variable (host : Host V Q W E) (w : W)

theorem plug_next (fs : List (Frame V Q)) (t : Term V Q)
    {s : W} {es : List E} {ts : List (Term V Q)}
    (h : Term.reduce host w t = .next s es ts) :
    Term.reduce host w (plug fs t) = .next s es (ts.map (plug fs)) := by
  induction fs generalizing t ts with
  | nil => simp [plug,h]
  | cons f fs ih =>
    have step : Term.reduce host w (f.plug t) = .next s es (ts.map f.plug) := by
      rw [Frame.plug,Term.reduce,h]
      rfl
    simpa [List.map_map,Function.comp_def,plug] using ih _ step

theorem plug_fail (fs : List (Frame V Q)) (t : Term V Q)
    {s : W} {es : List E} {e : E}
    (h : Term.reduce host w t = .failed s es e) :
    Term.reduce host w (plug fs t) = .failed s es e := by
  induction fs generalizing t with
  | nil => exact h
  | cons f _ ih =>
    apply ih (f.plug t)
    rw [Frame.plug,Term.reduce,h]

theorem plug_ready (fs : List (Frame V Q)) (v : V) :
    Term.reduce host w (plug fs (.ready v)) = unpack (emit fs w v) := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    have step : Term.reduce host w (f.plug (.ready v)) =
        .next w [] [decode (f.receive v)] := by
      rw [Frame.plug, Term.reduce, Term.reduce]
    exact plug_next host w fs _ step

theorem plug_visit (fs : List (Frame V Q)) (q : Q) (miss : Code V Q) :
    Term.reduce host w (plug fs (.request q (decode miss))) =
      unpack (receive fs miss (host q w)) := by
  generalize eq : host q w = visit
  cases visit with
  | mk s es reply =>
    cases reply with
    | failure e =>
      apply plug_fail
      simp [Term.reduce,eq,Term.expand]
    | page vs next =>
      have decomp : ∃ ts, Term.reduce host w (.request q (decode miss)) = .next s es ts ∧
          unpack (receive fs miss ⟨s,es,.page vs next⟩) = .next s es (ts.map (plug fs)) := by
        cases vs <;> cases next <;>
          simp [Term.reduce,eq,Term.expand,receive,unpack,Job.readback,decode,
            Function.comp_def,List.map_map]
      obtain ⟨ts,step,printed⟩ := decomp
      exact (plug_next host w fs _ step).trans printed.symm

theorem one (b : Code V Q) (fs : List (Frame V Q)) :
    Term.reduce host w (Job.readback ⟨b,fs⟩) = unpack (dispatch host w b fs) := by
  induction b generalizing fs with
  | returned v => exact plug_ready host w fs v
  | stop => exact plug_next host w fs .empty (s := w) (es := []) (ts := []) rfl
  | foreign q miss _ => exact plug_visit host w fs q miss
  | split a b _ _ =>
    exact plug_next host w fs (.either (decode a) (decode b))
      (s := w) (es := []) (ts := [decode a,decode b]) rfl
  | store p dst saved k prior _ =>
    exact prior (⟨dst,saved,k⟩ :: fs)

end Mettapedia.Machines.ForeignCall
