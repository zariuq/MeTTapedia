module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic

/-!
# Hygiene of process substitution

A substitution can introduce variables in a tuple or a channel as well as a
direct datum. Its images are kept apart from every live binder, including
the simultaneous bindings of a join. Renaming a declaration preserves
lexical lookup at every original variable, including repeated shadowing.
An opaque quotation receives no payload, so declarations under quotation
do not enter the set of live binders.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene

set_option autoImplicit false

theorem Plan.injective (a : Plan) : Function.Injective a.binder := by
  intro x y h
  simp only [Plan.binder] at h
  split_ifs at h <;> omega

private theorem below {xs : List Nat} {x : Nat} (h : x ∈ xs) :
    x < xs.foldr max 0 + 1 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | m
    · omega
    · have := ih m
      omega

theorem below_base {p : Proc} {x : Nat} (s : Subst) (h : x ∈ indices p) :
    x < (plan s p).base :=
  below (List.mem_append_left _ h)

theorem avoids_range (s : Subst) (p : Proc) (x : Nat) :
    (plan s p).binder x ∉ rangeVars s := by
  intro h
  have lt : (plan s p).binder x < (plan s p).base := below (List.mem_append_right _ h)
  simp only [Plan.binder] at lt h
  split at lt
  · omega
  · rename_i hn
    simp only [ite_eq_right hn] at h
    exact hn (.inl h)

/-- The first binding position of a variable is unchanged. For a free
variable the index stays beyond the end of the stack. -/
theorem Plan.lookup_preserved (a : Plan) (bound : List Nat) {x : Nat} (small : x < a.base) :
    (bound.map a.binder).idxOf (a.resolve bound x) = bound.idxOf x := by
  have test (y : Nat) (member : y ∈ bound) : a.binder y = a.resolve bound x ↔ y = x := by
    by_cases h : x ∈ bound
    · simp [Plan.resolve, h, a.injective.eq_iff]
    · simp only [Plan.resolve, ite_eq_right h]
      have ne : y ≠ x := fun e => h (e ▸ member)
      unfold Plan.binder
      split <;> omega
  generalize eq : a.resolve bound x = z at *
  clear eq small
  induction bound with
  | nil => simp
  | cons y ys ih =>
    have h := test y (by simp)
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih (fun v hv => test v (by simp [hv]))]
    simp only [beq_iff_eq,h]

theorem patVars_rename (f : Nat → Nat) (p : Pat) :
    patVars (renamePat f p) = (patVars p).map f := by
  induction p using Pat.rec (motive_2 := fun ps =>
    (ps.map (renamePat f)).foldr (fun q acc => patVars q ++ acc) [] =
      (ps.foldr (fun q acc => patVars q ++ acc) []).map f) with
  | tuple ps ih => simpa only [renamePat,patVars] using ih
  | cons p ps ih rest => simp [ih,rest]
  | _ => simp [renamePat,patVars]

theorem clauseVars_rename (a : Plan) (bound : List Nat) (cs : List JoinClause) :
    joinClausesVars (renameClauses a bound cs) = (joinClausesVars cs).map a.binder := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [renameClauses, List.map_cons, joinClausesVars, joinClauseVars, patVars_rename,
      List.map_append]
    exact congrArg (_ ++ ·) ih

theorem clauseVars_subst (s : Subst) (cs : List JoinClause) :
    joinClausesVars (substJoinClauses s cs) = joinClausesVars cs := by
  induction cs <;> simp_all [joinClausesVars, substJoinClauses, substJoinClause, joinClauseVars]

/-- Every binder that substitution traverses, in declaration order. -/
def live : Proc → List Nat
  | .nil | .send _ _ | .quote _ => []
  | .par ps => ps.flatMap live
  | .recv _ q p | .contract _ q p => patVars q ++ live p
  | .join cs p | .pjoin cs p => joinClausesVars cs ++ live p
  | .join2 _ q _ r p | .pjoin2 _ q _ r p => patVars q ++ patVars r ++ live p
  | .drop p => live p
  | .fresh x p => x :: live p

theorem live_prepare (a : Plan) (bound : List Nat) (p : Proc) :
    live (prepare a bound p) = (live p).map a.binder := by
  induction p using Proc.rec (motive_2 := fun ps => ∀ bound,
      (ps.map (prepare a bound)).flatMap live = (ps.flatMap live).map a.binder)
      generalizing bound with
  | cons _ _ ih rest => simp only [List.map_cons, List.flatMap_cons, ih, rest, List.map_append]
  | par ps ih => simpa only [prepare, live] using ih bound
  | _ => simp_all only [prepare, live, patVars_rename, clauseVars_rename, List.map_append,
                        List.map_cons, List.map_nil, List.flatMap_nil, forall_const]

theorem live_applyPrepared (s : Subst) (p : Proc) :
    live (applyPrepared s p) = live p := by
  induction p using Proc.rec (motive_2 := fun ps => ∀ s,
      (ps.map (applyPrepared s)).flatMap live = ps.flatMap live) generalizing s with
  | cons _ _ ih rest => simp only [List.map_cons, List.flatMap_cons, ih, rest]
  | par ps ih => simpa only [applyPrepared, live] using ih s
  | _ => simp_all only [applyPrepared, live, clauseVars_subst, List.map_nil,
                        List.flatMap_nil, forall_const]

/-- In the actual result no traversed binder can capture a variable
from the image of any substitution entry. -/
theorem substitution_apart (s : Subst) (p : Proc) {x : Nat} (decl : x ∈ live (substProc s p)) :
    x ∉ rangeVars s := by
  unfold substProc at decl
  rw [live_applyPrepared] at decl
  split at decl
  · rename_i h
    simp [List.isEmpty_iff.mp h]
  · rw [live_prepare] at decl
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp decl
    exact avoids_range s p y

theorem substitution_image_free (s : Subst) (p : Proc) {x y : Nat} {d : Data}
    (entry : (x,d) ∈ s) (occurs : y ∈ dataVars d) : y ∉ live (substProc s p) :=
  fun decl => substitution_apart s p decl (List.mem_flatMap.mpr ⟨(x,d),entry,occurs⟩)

/-- Closed images preserve the original computation exactly, including
the spelling of declarations. -/
theorem closed_images (s : Subst) (p : Proc) (closed : rangeVars s = []) :
    substProc s p = applyPrepared s p := by
  simp [substProc, closed]

/-! ## Scope of the repair on communication steps -/

theorem rangeVars_cons {x : Nat} {d : Data} {s : Subst} :
    rangeVars ((x,d)::s) = [] ↔ dataVars d = [] ∧ rangeVars s = [] := by
  simp [rangeVars]

theorem merge_closed {s t u : Subst} (hs : rangeVars s = []) (ht : rangeVars t = [])
    (h : mergeSubst s t = some u) : rangeVars u = [] := by
  induction s generalizing t with
  | nil => simpa [← Option.some.inj (show some t = some u from h)] using ht
  | cons pair tail ih =>
    obtain ⟨x,d⟩ := pair
    obtain ⟨hd,hrest⟩ := rangeVars_cons.mp hs
    simp only [mergeSubst, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨added,ha,hm⟩ := h
    apply ih hrest _ hm
    unfold extendConsistent at ha
    split at ha
    · cases ha
      exact rangeVars_cons.mpr ⟨hd,ht⟩
    · split at ha
      · cases ha
        exact ht
      · contradiction

theorem data_closed (d : Data) (hd : dataWF [] d = true) : dataVars d = [] := by
  induction d using Data.rec (motive_2 := fun ds => dataListWF [] ds = true → ds.flatMap dataVars = []) with
  | name n => cases n <;> simp_all [dataWF, nameWF, nameVars, dataVars]
  | atom _ | var _ => simp_all [dataWF, dataVars]
  | tuple ds ih => simp only [dataVars]; exact ih (by simpa [dataWF] using hd)
  | cons _ _ ih rest =>
    simp only [dataListWF, Bool.and_eq_true] at *
    rename_i h
    simp only [List.flatMap_cons, ih h.1, rest h.2, List.append_nil]
  | nil => rfl

mutual
theorem match_closed : ∀ {q : Pat} {d : Data} {s : Subst},
    dataWF [] d = true → matchPat q d = some s → rangeVars s = []
  | .wild, _, _, _, h => by simp [matchPat] at h; rw [h]; rfl
  | .bind _, d, _, hd, h => by
    simp only [matchPat, Option.some.injEq] at h
    subst h
    exact rangeVars_cons.mpr ⟨data_closed d hd,rfl⟩
  | .atom x, .atom y, _, _, h => by
    by_cases same : x = y
    · simp [matchPat,same] at h
      rw [h]; rfl
    · simp [matchPat,same] at h
  | .tuple ps, .tuple ds, s, hd, h => by
    apply matches_closed (ps := ps) (ds := ds)
    · simpa [dataWF] using hd
    · simpa [matchPat] using h
  | .atom _, .var _, _, _, h | .atom _, .tuple _, _, _, h | .atom _, .name _, _, _, h
  | .tuple _, .atom _, _, _, h | .tuple _, .var _, _, _, h | .tuple _, .name _, _, _, h => by
    simp [matchPat] at h

theorem matches_closed : ∀ {ps : List Pat} {ds : List Data} {s : Subst},
    dataListWF [] ds = true → matchPats ps ds = some s → rangeVars s = []
  | [], [], _, _, h => by simp [matchPats] at h; rw [h]; rfl
  | p :: ps, d :: ds, _, hd, h => by
    simp only [dataListWF, Bool.and_eq_true] at hd
    simp only [matchPats, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁,h₁,s₂,h₂,hm⟩ := h
    exact merge_closed (match_closed (q := p) hd.1 h₁) (matches_closed (ps := ps) hd.2 h₂) hm
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [matchPats] at h
end

theorem join_closed {cs : List JoinClause} {messages : List (Name × Data)} {s : Subst}
    (hd : ∀ msg ∈ messages, dataWF [] msg.2 = true)
    (h : matchJoinMessages cs messages = some s) : rangeVars s = [] := by
  induction cs generalizing messages s with
  | nil =>
    cases messages with
    | nil => simp [matchJoinMessages] at h; rw [h]; rfl
    | cons => simp [matchJoinMessages] at h
  | cons c cs ih =>
    cases messages with
    | nil => simp [matchJoinMessages] at h
    | cons msg rest =>
      obtain ⟨ch,d⟩ := msg
      simp only [matchJoinMessages] at h
      split at h
      · simp only [Bind.bind, Option.bind_eq_some_iff] at h
        obtain ⟨s₁,h₁,s₂,h₂,hm⟩ := h
        exact merge_closed (match_closed (q := c.pattern) (d := d) (hd (ch,d) (by simp)) h₁)
          (ih (fun m mem => hd m (by simp [mem])) h₂) hm
      · contradiction

theorem receive_closed {q : Pat} {d : Data} {s : Subst} (body : Proc)
    (hd : dataWF [] d = true) (h : matchPat q d = some s) :
    substProc s body = applyPrepared s body :=
  closed_images s body (match_closed hd h)

theorem join_messages_closed {cs : List JoinClause} {messages : List (Name × Data)} {s : Subst}
    (body : Proc) (hd : ∀ msg ∈ messages, dataWF [] msg.2 = true)
    (h : matchJoinMessages cs messages = some s) :
    substProc s body = applyPrepared s body :=
  closed_images s body (join_closed hd h)
end Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene
