module

public import Mettapedia.OSLF.Syntax.ProcAsBindingSignature
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.SubstitutionShadowing

/-!
# Named receiver communication agrees with intrinsic substitution

On the data-passing fragment of the binding-signature presentation, the
executable substitution commutes with the translation, at every environment
and under arbitrarily nested receivers. At a receiver the agreement on
variables lifts by `liftSub`. Its genuinely new case is an old variable:
when its image is open, the freshened name does not bind it and the
translation of the image is weakened by one position.
-/

@[expose] public section

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene

set_option autoImplicit false

/-- This is the data-passing fragment. A general channel variable has a
separate dynamic name check in the named model. -/
inductive DataPassing : Proc → Prop
  | nil : DataPassing .nil
  | par {p q} : DataPassing p → DataPassing q → DataPassing (.par [p,q])
  | send (ch : String) (d : Data) : DataPassing (.send (.free ch) d)
  | recv (ch : String) (x : Nat) {body} :
      DataPassing body → DataPassing (.recv (.free ch) (.bind x) body)

/-- A named substitution and a sorted one agree on variables in scope. -/
def Represents (s : Subst) (src dst : List Nat) (σ : Sub psig (ctxOf src) (ctxOf dst)) : Prop :=
  ∀ x v, lookupEnv src x = some v → toData dst (substData s (.var x)) = some (σ .dat v)

private theorem weaken_data {env : List Nat} {d : Data} {x : Nat} {u : Term psig (ctxOf env) PSrt.dat}
    (h : toData env d = some u) (fresh : x ∉ dataVars d) :
    toData (x :: env) d = some (weaken (t := PSrt.dat) u) := by
  cases d with
  | atom a => simp only [toData,Option.some.injEq] at h; subst u; rfl
  | tuple => simp [toData] at h
  | name n =>
    cases n <;> simp only [toData, Option.some.injEq] at h
    · subst u; rfl
    all_goals contradiction
  | var y =>
    simp only [toData, Option.map_eq_some_iff] at h
    obtain ⟨v,hv,rfl⟩ := h
    have ne : x ≠ y := by simpa [dataVars] using fresh
    simp only [toData, lookupEnv, ite_eq_right ne, hv, Option.map_some]
    rfl

private def stamp : Option Plan → Nat → Nat
  | none => id
  | some a => a.binder

private def spell (a : Option Plan) (bound : List Nat) (x : Nat) : Nat :=
  if x ∈ bound then stamp a x else x

private def surface : Option Plan → List Nat → Proc → Proc
  | none, _, p => p
  | some a, bound, p => prepare a bound p

private def Small (a : Option Plan) (x : Nat) : Prop :=
  ∀ p, a = some p → x < p.base

private def Agrees (a : Option Plan) (bound : List Nat) (s : Subst)
    (src dst : List Nat) (σ : Sub psig (ctxOf src) (ctxOf dst)) : Prop :=
  ∀ x v, Small a x → lookupEnv src x = some v →
    toData dst (substData s (.var (spell a bound x))) = some (σ .dat v)

private theorem under {s : Subst} {src dst bound : List Nat} {a : Option Plan}
    {σ : Sub psig (ctxOf src) (ctxOf dst)} (agrees : Agrees a bound s src dst σ)
    (x : Nat) (fresh : stamp a x ∉ rangeVars s) :
    Agrees a (x :: bound) (eraseVar (stamp a x) s) (x :: src) (stamp a x :: dst)
      (liftSub σ [PSrt.dat]) := by
  intro y v small hv
  rw [lookupEnv] at hv
  by_cases eq : x = y
  · subst y
    simp only [↓reduceIte,Option.some.injEq] at hv
    subst v
    simp only [spell, List.mem_cons, true_or, ↓reduceIte, substData, lookup_erase, toData, lookupEnv]
    rfl
  · simp only [ite_eq_right eq, Option.map_eq_some_iff] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have ne : stamp a x ≠ spell a bound y := by
      cases a with
      | none => simpa [stamp,spell] using eq
      | some a =>
        have lt := small a rfl
        simp only [stamp,spell]
        split
        · exact fun h => eq (a.injective h)
        · unfold Plan.binder; split <;> omega
    have old : spell a (x :: bound) y = spell a bound y := by simp [spell, Ne.symm eq]
    rw [old, substData, lookup_erase, ite_eq_right ne, ← substData]
    apply weaken_data (agrees y w small hw)
    rw [substData]
    cases h : lookup (spell a bound y) s with
    | none => simpa [dataVars] using ne
    | some d => exact fun m => fresh (List.mem_flatMap.mpr ⟨(_,d),lookup_support h,m⟩)

private theorem agree_data {s : Subst} {src dst bound : List Nat} {a : Option Plan}
    {σ : Sub psig (ctxOf src) (ctxOf dst)} (agrees : Agrees a bound s src dst σ)
    (d : Data) (small : ∀ x ∈ dataVars d, Small a x)
    {u : Term psig (ctxOf src) PSrt.dat} (h : toData src d = some u) :
    toData dst (substData s (renameData (spell a bound) d)) = some (bind σ u) := by
  cases d with
  | atom v =>
    simp only [toData,Option.some.injEq] at h
    subst u
    rw [renameData, substData]
    rfl
  | tuple => simp [toData] at h
  | name n =>
    cases n <;> simp only [toData, Option.some.injEq] at h
    · subst u
      rw [renameData, substData]
      rfl
    all_goals contradiction
  | var x =>
    simp only [toData, Option.map_eq_some_iff] at h
    obtain ⟨v,hv,rfl⟩ := h
    rw [renameData]
    exact agrees x v (small x (by simp [dataVars])) hv

private theorem commutes {p : Proc} (shape : DataPassing p)
    {s : Subst} {a : Option Plan} {bound src dst : List Nat}
    {σ : Sub psig (ctxOf src) (ctxOf dst)}
    (small : ∀ x ∈ indices p, Small a x) (fresh : ∀ x, stamp a x ∉ rangeVars s)
    (agrees : Agrees a bound s src dst σ)
    {u : Term psig (ctxOf src) PSrt.pr} (h : toProc src p = some u) :
    toProc dst (applyPrepared s (surface a bound p)) = some (bind σ u) := by
  induction shape generalizing s bound src dst with
  | nil =>
    simp only [toProc, Option.some.injEq] at h
    subst u
    cases a <;> simp [surface,prepare,applyPrepared,toProc,bind,bindArgs]
  | send ch d =>
    have prep : surface a bound (.send (.free ch) d) =
        .send (.free ch) (renameData (spell a bound) d) := by
      cases a with
      | none =>
        have id' : spell none bound = id := by funext x; simp [spell, stamp]
        rw [id',renameData_id]
        rfl
      | some a => rw [surface, prepare]; rfl
    simp only [toProc,toName] at h
    cases hd : toData src d with
    | none => rw [hd] at h; contradiction
    | some v =>
      rw [hd] at h
      cases h
      have sub := agree_data agrees d (fun x mem => small x (by simp [indices,mem])) hd
      rw [prep,applyPrepared,toProc,sub]
      rfl
  | @par p q _ _ ihp ihq =>
    have prep : surface a bound (.par [p,q]) = .par [surface a bound p,surface a bound q] := by
      cases a <;> simp [surface, prepare]
    rw [toProc] at h
    cases hp : toProc src p with
    | none => rw [hp] at h; contradiction
    | some v =>
      cases hq : toProc src q with
      | none => rw [hp,hq] at h; contradiction
      | some w =>
        rw [hp,hq] at h
        cases h
        have l := ihp (fun x m => small x (by simp [indices,m])) fresh agrees hp
        have r := ihq (fun x m => small x (by simp [indices,m])) fresh agrees hq
        rw [prep,applyPrepared,List.map_cons,List.map_cons,List.map_nil,toProc,l,r]
        rfl
  | @recv ch x body _ ih =>
    have prep : surface a bound (.recv (.free ch) (.bind x) body) =
        .recv (.free ch) (.bind (stamp a x)) (surface a (x::bound) body) := by
      cases a <;> simp [surface, prepare, renameName, renamePat, patVars, stamp]
    simp only [toProc,toName] at h
    cases hp : toProc (x::src) body with
    | none => rw [hp] at h; contradiction
    | some v =>
      rw [hp] at h
      cases h
      have next := ih (fun y m => small y (by simp [indices,m]))
        (fun y z => fresh y (range_erase s (stamp a x) z)) (under agrees x (fresh x)) hp
      simp only [prep, applyPrepared, patVars, eraseVars, List.foldl_cons, List.foldl_nil, toProc, next]
      rfl

/-- On every translated data-passing process the actual executable substitution
has the intrinsic action. The assignment condition concerns variables only. -/
theorem substProc_commutes {p : Proc} (shape : DataPassing p)
    {s : Subst} {src dst : List Nat} {σ : Sub psig (ctxOf src) (ctxOf dst)}
    (rep : Represents s src dst σ)
    {u : Term psig (ctxOf src) PSrt.pr} (h : toProc src p = some u) :
    toProc dst (substProc s p) = some (bind σ u) := by
  unfold substProc
  split
  · rename_i closed
    apply commutes shape (a := none) (bound := []) _ _ _ h
    · simp [Small]
    · simp [List.isEmpty_iff.mp closed]
    · intro x v _ hx
      exact rep x v hx
  · apply commutes shape (a := some (plan s p)) (bound := []) _ _ _ h
    · intro x hx a eq
      cases eq
      exact below_base s hx
    · exact avoids_range s p
    · intro x v _ hx
      exact rep x v hx

private theorem lookup_member {env : List Nat} {x : Nat} {v : Var (ctxOf env) PSrt.dat}
    (h : lookupEnv env x = some v) : x ∈ env := by
  induction env with
  | nil => contradiction
  | cons y ys ih =>
    rw [lookupEnv] at h
    split at h
    · rename_i eq; simp [eq]
    · obtain ⟨_,hv,_⟩ := Option.map_eq_some_iff.mp h
      exact List.mem_cons_of_mem _ (ih hv)

private theorem data_scoped {env : List Nat} {d : Data} {u : Term psig (ctxOf env) PSrt.dat}
    (h : toData env d = some u) : dataWF env d = true := by
  cases d with
  | atom => simp [dataWF]
  | var =>
    obtain ⟨_,hv,_⟩ := Option.map_eq_some_iff.mp h
    simp [dataWF, lookup_member hv]
  | name n => cases n <;> simp_all [toData,dataWF,nameWF]
  | tuple => simp [toData] at h

private theorem name_scoped {env : List Nat} {n : Name} {u : Term psig (ctxOf env) PSrt.nm}
    (h : toName env n = some u) : nameWF env n = true := by
  cases n with
  | free => simp [nameWF]
  | fresh => simp [toName] at h
  | var =>
    rw [toName] at h
    obtain ⟨_,hv,_⟩ := Option.map_eq_some_iff.mp h
    exact data_scoped hv

theorem translated_wf {env : List Nat} {p : Proc} {u : Term psig (ctxOf env) PSrt.pr}
    (h : toProc env p = some u) : procWF env p = true := by
  fun_induction toProc env p <;> try contradiction
  all_goals simp_all [procWF, procListWF, patWF, patVars]
  · constructor
    · apply name_scoped; assumption
    · apply data_scoped; assumption
  · apply name_scoped; assumption

/-- Communication on a translated receiver with an arbitrary translated
closed message computes precisely the instantiation of its intrinsic body.
The successful scope check is a conclusion. -/
theorem delivery_correspondence {x : Nat} {body : Proc} (shape : DataPassing body)
    {b : Term psig (ctxOf [x]) PSrt.pr} (hb : toProc [x] body = some b)
    {message : Data} {d : Term psig (ctxOf []) PSrt.dat} (hd : toData [] message = some d)
    (channel : String) :
    ∃ result, firstStep (.par [.send (.free channel) message, .recv (.free channel) (.bind x) body]) =
        some result ∧
      Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Step (.par [.send (.free channel) message, .recv (.free channel) (.bind x) body]) result ∧
      toProc [] result = some (inst b d) := by
  have rep : Represents [(x,message)] [x] [] (extend d) := by
    intro y v hv
    have eq : y = x := by simpa using lookup_member hv
    subst y
    simp only [lookupEnv, ↓reduceIte, Option.some.injEq] at hv
    subst v
    simpa [substData,lookup,extend] using hd
  have image := substProc_commutes shape rep hb
  have checked := translated_wf image
  have step : firstStep (.par [.send (.free channel) message, .recv (.free channel) (.bind x) body]) =
      some (substProc [(x,message)] body) := by
    simp [firstStep_recv, nameEq, matchPat, checkedSubstProc, checked]
  exact ⟨_,step,firstStep_sound step,image⟩

/-- The channel restriction has content. A datum can translate and be
delivered to a data slot yet fail the named channel's dynamic name test.
An unconditional use of the same intrinsic instantiation would instead
produce a closed syntax tree headed by `nameOf`. -/
theorem atom_is_not_channel :
    let body := Proc.send (.var 0) (.atom "v")
    let message := Data.atom "a"
    (toProc [0] body).isSome = true ∧ (toData [] message).isSome = true ∧
    firstStep (.par [.send ch message, .recv ch (.bind 0) body]) = none := by
  simp [toProc,toName,toData,lookupEnv,firstStep_recv,ch,nameEq,matchPat,checkedSubstProc,substProc_send,
    substName,lookup,procWF,nameWF]

end Mettapedia.OSLF.Binding.ProcMigration
