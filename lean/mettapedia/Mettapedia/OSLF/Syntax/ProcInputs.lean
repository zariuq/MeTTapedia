module

public import Mettapedia.OSLF.Syntax.ProcValuation

/-!
# Simultaneous input patterns

The first occurrence of a binding name supplies its position. Repeated
occurrences impose the same equality test after a change of spelling.
Channel operands keep their order and use the surrounding context.
Only the final argument receives the group of fresh variables.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene

def testsOf (cs : List JoinClause) : List Pat :=
  cs.map fun c => renamePat (fun x => (joinClausesVars cs).idxOf x) c.pattern

theorem test_width (cs : List JoinClause) :
    ((testsOf cs).flatMap patVars).length = (joinClausesVars cs).length := by
  suffices general : ∀ (ps : List JoinClause) (f : ℕ → ℕ),
      ((ps.map fun c => renamePat f c.pattern).flatMap patVars).length =
        (joinClausesVars ps).length from general cs _
  intro ps f
  induction ps with
  | nil => rfl
  | cons c ps ih =>
    simp only [List.map_cons,List.flatMap_cons,patVars_rename,List.length_append,
      List.length_map,joinClausesVars,joinClauseVars,ih]

theorem test_count (cs : List JoinClause) : (testsOf cs).length = cs.length := List.length_map _

theorem pattern_comp (f g : ℕ → ℕ) (p : Pat) :
    renamePat g (renamePat f p) = renamePat (g ∘ f) p := by
  induction p using Pat.rec (motive_2 := fun ps =>
      (ps.map (renamePat f)).map (renamePat g) = ps.map (renamePat (g ∘ f))) with
  | tuple ps ih => rw [renamePat,renamePat,renamePat,ih]
  | cons p ps ih rest => simp only [List.map_cons,ih,rest]
  | nil => rfl
  | _ => simp [renamePat]

theorem tests_rename (a : Plan) (bound : List ℕ) (cs : List JoinClause) :
    testsOf (renameClauses a bound cs) = testsOf cs := by
  have positions : (fun x => ((joinClausesVars cs).map a.binder).idxOf x) ∘ a.binder =
      (fun x => (joinClausesVars cs).idxOf x) := by
    funext x
    change ((joinClausesVars cs).map a.binder).idxOf (a.binder x) = _
    generalize joinClausesVars cs = xs
    induction xs with
    | nil => rfl
    | cons y ys ih => simp [List.idxOf_cons,a.injective.eq_iff,ih]
  rw [testsOf,clauseVars_rename]
  simp only [renameClauses,List.map_map,Function.comp_def,pattern_comp]
  exact List.map_congr_left (fun c _ => congrArg (fun f => renamePat f c.pattern) positions)

theorem tests_subst (s : Subst) (cs : List JoinClause) :
    testsOf (substJoinClauses s cs) = testsOf cs := by
  rw [testsOf,clauseVars_subst,testsOf]
  generalize joinClausesVars cs = xs
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [substJoinClauses,substJoinClause,List.map_cons,ih]

variable {Γ Δ : Ctx psig} {m : ℕ}

def Valuation.channels (v : Valuation Γ) : List JoinClause → Option (List (N Γ))
  | [] => some []
  | c :: cs => do
    let n ← v.name c.channel
    let ns ← v.channels cs
    return n :: ns

theorem Valuation.channels_width (v : Valuation Γ) {cs : List JoinClause} {ns : List (N Γ)}
    (ok : v.channels cs = some ns) : ns.length = cs.length := by
  induction cs generalizing ns with
  | nil => cases ok; rfl
  | cons c cs ih =>
    simp only [channels,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,_,tail,rfl⟩ := ok
    rw [List.length_cons,List.length_cons,ih tail]

theorem Valuation.channels_map (v : Valuation Γ) (σ : Sub psig Γ Δ) (cs : List JoinClause) :
    (v.map σ).channels cs = (v.channels cs).map (List.map (bind σ)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [channels,channels,name_map,ih]
    cases v.name c.channel <;> cases v.channels cs <;> rfl

abbrev Prepared (Γ : Ctx psig) (m : ℕ) :=
  Σ n : ℕ, Args psig (List.replicate n ([],PSrt.nm) ++ [(List.replicate m PSrt.dat,PSrt.pr)]) Γ

def addChannel (x : N Γ) (t : Prepared Γ m) : Prepared Γ m := ⟨t.1+1,.cons x t.2⟩

def prepareInput (body : P (locals m Γ)) : List (N Γ) → Prepared Γ m
  | [] => ⟨0,.cons body .nil⟩
  | t :: ts => addChannel t (prepareInput body ts)

theorem prepare_width (body : P (locals m Γ)) (ns : List (N Γ)) :
    (prepareInput body ns).1 = ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact congrArg Nat.succ ih

def bindPrepared (σ : Sub psig Γ Δ) (r : Prepared Γ m) : Prepared Δ m :=
  ⟨r.1,bindArgs σ r.2⟩

theorem prepare_bind (σ : Sub psig Γ Δ) (body : P (locals m Γ)) (ns : List (N Γ)) :
    bindPrepared σ (prepareInput body ns) =
      prepareInput (bind (liftSub σ (List.replicate m PSrt.dat)) body) (ns.map (bind σ)) := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,prepareInput,prepareInput,← ih]
    rfl

def buildInput (kind : InputKind) (ps : List Pat) (r : Prepared Γ m) : Option (P Γ) :=
  if h : ps.length = r.1 ∧ (ps.flatMap patVars).length = m then
    some (.op (.listen kind ⟨ps,h.1,h.2⟩) r.2)
  else none

theorem buildInput_bind (σ : Sub psig Γ Δ) (kind : InputKind) (ps : List Pat) (r : Prepared Γ m) :
    buildInput kind ps (bindPrepared σ r) = (buildInput kind ps r).map (bind σ) := by
  unfold buildInput bindPrepared
  split <;> rfl

def listen (kind : InputKind) (ps : List Pat) (ns : Option (List (N Γ)))
    (body : Option (P (locals m Γ))) : Option (P Γ) := do
  let channels ← ns
  let continuation ← body
  buildInput kind ps (prepareInput continuation channels)

theorem listen_bind (σ : Sub psig Γ Δ) (kind : InputKind) (ps : List Pat)
    (ns : Option (List (N Γ))) (body : Option (P (locals m Γ))) :
    listen (m := m) kind ps (ns.map (List.map (bind σ)))
        (body.map (bind (liftSub σ (List.replicate m PSrt.dat)))) =
      (listen (m := m) kind ps ns body).map (bind σ) := by
  cases ns with
  | none => rfl
  | some xs =>
    cases body with
    | none => rfl
    | some b =>
      simp only [listen,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [← prepare_bind,buildInput_bind]

theorem listen_congr {n : ℕ} (kind : InputKind) {ps qs : List Pat}
    {xs ys : Option (List (N Γ))} {a : Option (P (locals m Γ))} {b : Option (P (locals n Γ))}
    (width : m = n) (patterns : ps = qs) (channels : xs = ys) (body : HEq a b) :
    listen (m := m) kind ps xs a = listen (m := n) kind qs ys b := by
  subst n
  rw [patterns,channels,eq_of_heq body]

end Mettapedia.OSLF.Binding.ProcMigration
