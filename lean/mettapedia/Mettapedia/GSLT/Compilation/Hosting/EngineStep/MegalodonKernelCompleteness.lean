module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelConversion

/-!
# Derivations of the kernel's computation rules

The converse of the soundness of the kernel text's computation part: every step, reduction and
conversion of the kernel model's terms between translated plain terms is derived by the text's rules
(`derive_step`, `derive_reduces`, `derive_conv`).

* Rule builders (`build_*`): an instance of each computation rule, from derivations of its premises.
* Plain terms (`Plain`): no unknowns and no `@apply` or `@text` heads; they fill rule slots, and
  substitution keeps them plain.
* The sorted translation is injective (`toTm_injective`), and a translated term is closed under its
  binders (`lc_of_toTm`).
* Binder bodies: a body step is read at one fresh atom and closed back over it (`closeFresh`,
  `open_closeFresh`); injectivity then gives the same step at every fresh atom the rules'
  `(fresh ...)` premises quantify over (`derive_body`).
* Conditions: the sorted reading (the collapsed one identifies `Base` indices), plain terms, and an
  entry of the theory for every unfolded definition (`DerivesEntries`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelCompleteness

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelConversion
open Mettapedia.Languages.Megalodon.RuleModuleBindings (UNat Name Tp Tm)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.JoinConversion (TmStep TmReduces TmJoin tmStep_reduct)
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness (tmInst_tmShift_cancel)

/-! ## The computation rules of the kernel text -/

namespace Syntax
abbrev ap (f : String) (xs : List TTerm) : TTerm := .app f xs
abbrev l (i : Nat) : TTerm := .loc i
abbrev bv (i : Nat) : TTerm := .bvar i
abbrev pa (p : String) (xs : List TTerm) : PaperPrem := .atom p xs
abbrev pf (x : Nat) (bs : List PaperPrem) : PaperPrem := .fresh x bs
abbrev ri (nm : String) (ls : List String) (ps : List PaperPrem) (cs : List TTerm) : PaperRule :=
  ⟨.infer, nm, ls, ps, cs⟩
end Syntax

section Rules
open Syntax

def rHeadBeta : PaperRule := ri "head/beta" ["$A", "$b", "$u"] [] [ap "head-step" [ap "App" [ap "Lam" [l 0, .lam (ap "@apply" [l 1, bv 0])], l 2], ap "@apply" [l 1, l 2]]]
def rHeadTbeta : PaperRule := ri "head/tbeta" ["$b", "$A"] [] [ap "head-step" [ap "TypeApp" [ap "TypeLam" [.lam (ap "@apply" [l 0, bv 0])], l 1], ap "@apply" [l 0, l 1]]]
def rHeadUnfold : PaperRule := ri "head/unfold" ["$c", "$k", "$b"] [pa "entry" [ap "Named" [l 0], ap "body" [l 1, l 2]]] [ap "head-step" [ap "Named" [l 0], l 2]]
def rHeadApp : PaperRule := ri "head/app" ["$f", "$g", "$u"] [pa "head-step" [l 0, l 1]] [ap "head-step" [ap "App" [l 0, l 2], ap "App" [l 1, l 2]]]
def rHeadTapp : PaperRule := ri "head/tapp" ["$f", "$g", "$A"] [pa "head-step" [l 0, l 1]] [ap "head-step" [ap "TypeApp" [l 0, l 2], ap "TypeApp" [l 1, l 2]]]
def rWhnfImp : PaperRule := ri "whnf/imp" ["$p", "$q"] [] [ap "whnf" [ap "Imp" [l 0, l 1], ap "Imp" [l 0, l 1]]]
def rWhnfAll : PaperRule := ri "whnf/all" ["$A", "$b"] [] [ap "whnf" [ap "All" [l 0, .lam (ap "@apply" [l 1, bv 0])], ap "All" [l 0, .lam (ap "@apply" [l 1, bv 0])]]]
def rWhnfTall : PaperRule := ri "whnf/tall" ["$b"] [] [ap "whnf" [ap "TypeAll" [.lam (ap "@apply" [l 0, bv 0])], ap "TypeAll" [.lam (ap "@apply" [l 0, bv 0])]]]
def rWhnfStep : PaperRule := ri "whnf/step" ["$m", "$n", "$v"] [pa "head-step" [l 0, l 1], pa "whnf" [l 1, l 2]] [ap "whnf" [l 0, l 2]]
def rStepHead : PaperRule := ri "step/head" ["$m", "$n"] [pa "head-step" [l 0, l 1]] [ap "step" [l 0, l 1]]
def rStepEta : PaperRule := ri "step/eta" ["$A", "$f"] [] [ap "step" [ap "Lam" [l 0, .lam (ap "App" [l 1, bv 0])], l 1]]
def rStepTeta : PaperRule := ri "step/teta" ["$f"] [] [ap "step" [ap "TypeLam" [.lam (ap "TypeApp" [l 0, bv 0])], l 0]]
def rStepAppFn : PaperRule := ri "step/app-fn" ["$f", "$g", "$u"] [pa "step" [l 0, l 1]] [ap "step" [ap "App" [l 0, l 2], ap "App" [l 1, l 2]]]
def rStepAppArg : PaperRule := ri "step/app-arg" ["$u", "$v", "$f"] [pa "step" [l 0, l 1]] [ap "step" [ap "App" [l 2, l 0], ap "App" [l 2, l 1]]]
def rStepLam : PaperRule := ri "step/lam" ["", "$b", "$c", "$A"] [pf 0 [pa "step" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]] [ap "step" [ap "Lam" [l 3, .lam (ap "@apply" [l 1, bv 0])], ap "Lam" [l 3, .lam (ap "@apply" [l 2, bv 0])]]]
def rStepImpL : PaperRule := ri "step/imp-l" ["$p", "$r", "$q"] [pa "step" [l 0, l 1]] [ap "step" [ap "Imp" [l 0, l 2], ap "Imp" [l 1, l 2]]]
def rStepImpR : PaperRule := ri "step/imp-r" ["$q", "$r", "$p"] [pa "step" [l 0, l 1]] [ap "step" [ap "Imp" [l 2, l 0], ap "Imp" [l 2, l 1]]]
def rStepAll : PaperRule := ri "step/all" ["", "$b", "$c", "$A"] [pf 0 [pa "step" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]] [ap "step" [ap "All" [l 3, .lam (ap "@apply" [l 1, bv 0])], ap "All" [l 3, .lam (ap "@apply" [l 2, bv 0])]]]
def rStepTapp : PaperRule := ri "step/tapp" ["$f", "$g", "$A"] [pa "step" [l 0, l 1]] [ap "step" [ap "TypeApp" [l 0, l 2], ap "TypeApp" [l 1, l 2]]]
def rStepTlam : PaperRule := ri "step/tlam" ["", "$b", "$c"] [pf 0 [pa "step" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]] [ap "step" [ap "TypeLam" [.lam (ap "@apply" [l 1, bv 0])], ap "TypeLam" [.lam (ap "@apply" [l 2, bv 0])]]]
def rStepTall : PaperRule := ri "step/tall" ["", "$b", "$c"] [pf 0 [pa "step" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]] [ap "step" [ap "TypeAll" [.lam (ap "@apply" [l 1, bv 0])], ap "TypeAll" [.lam (ap "@apply" [l 2, bv 0])]]]
def rRedRefl : PaperRule := ri "red/refl" ["$m"] [] [ap "reduces" [l 0, l 0]]
def rRedStep : PaperRule := ri "red/step" ["$m", "$n", "$v"] [pa "step" [l 0, l 1], pa "reduces" [l 1, l 2]] [ap "reduces" [l 0, l 2]]
def rConvJoin : PaperRule := ri "conv/join" ["$a", "$c", "$b"] [pa "reduces" [l 0, l 1], pa "reduces" [l 2, l 1]] [ap "conv" [l 0, l 2]]

end Rules

/-! ## Plain terms fill rule slots -/

mutual
/-- No `@apply` or `@text` head anywhere. -/
def noSpecial : TTerm → Bool
  | .lam b => noSpecial b
  | .app f args => f != "@apply" && f != "@text" && noSpecialList args
  | _ => true

def noSpecialList : List TTerm → Bool
  | [] => true
  | t :: ts => noSpecial t && noSpecialList ts
end

/-- **A plain term**: no unknowns and no `@apply` or `@text` head. -/
def Plain (t : TTerm) : Prop := noMeta t = true ∧ noSpecial t = true

mutual
theorem hoIsNormal_of_noSpecial : ∀ (t : TTerm), noSpecial t = true → hoIsNormal t = true
  | .lam b, h => by
      simp only [noSpecial] at h
      simp only [hoIsNormal]
      exact hoIsNormal_of_noSpecial b h
  | .app f args, h => by
      simp only [noSpecial, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      simp only [hoIsNormal, Bool.and_eq_true]
      refine ⟨hoIsNormalList_of_noSpecialList args h.2, ?_⟩
      simp [h.1.1, h.1.2]
  | .code _, _ | .str _, _ | .name _, _ | .var _, _ | .loc _, _ | .fresh _, _ | .bvar _, _ => by
      simp [hoIsNormal]
theorem hoIsNormalList_of_noSpecialList :
    ∀ (ts : List TTerm), noSpecialList ts = true → hoIsNormalList ts = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [noSpecialList, Bool.and_eq_true] at h
      simp only [hoIsNormalList, Bool.and_eq_true]
      exact ⟨hoIsNormal_of_noSpecial t h.1, hoIsNormalList_of_noSpecialList ts h.2⟩
end

mutual
theorem hoHasText_of_noSpecial : ∀ (t : TTerm), noSpecial t = true → hoHasText t = false
  | .lam b, h => by
      simp only [noSpecial] at h
      simp only [hoHasText]
      exact hoHasText_of_noSpecial b h
  | .app f args, h => by
      simp only [noSpecial, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      simp only [hoHasText, Bool.or_eq_false_iff]
      exact ⟨by simp [h.1.2], hoHasTextList_of_noSpecialList args h.2⟩
  | .code _, _ | .str _, _ | .name _, _ | .var _, _ | .loc _, _ | .fresh _, _ | .bvar _, _ => by
      simp [hoHasText]
theorem hoHasTextList_of_noSpecialList :
    ∀ (ts : List TTerm), noSpecialList ts = true → hoHasTextList ts = false
  | [], _ => rfl
  | t :: ts, h => by
      simp only [noSpecialList, Bool.and_eq_true] at h
      simp only [hoHasTextList, Bool.or_eq_false_iff]
      exact ⟨hoHasText_of_noSpecial t h.1, hoHasTextList_of_noSpecialList ts h.2⟩
end

/-- A frontier above every generative name of the given terms. -/
def frontier (vs : List TTerm) : Nat := (vs.flatMap namesOf).foldr max 0 + 1

theorem namesBelow_frontier {vs : List TTerm} {v : TTerm} (mem : v ∈ vs) {bound : Nat}
    (above : frontier vs ≤ bound) : namesBelow bound v := by
  intro n hn
  have hin : n ∈ vs.flatMap namesOf := List.mem_flatMap.mpr ⟨v, mem, hn⟩
  have hle : ∀ (xs : List Nat), n ∈ xs → n ≤ xs.foldr max 0 := by
    intro xs
    induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
        intro h
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp h with rfl | h
        · exact le_max_left _ _
        · exact le_trans (ih h) (le_max_right _ _)
  have := hle _ hin
  unfold frontier at above
  omega

/-- The solution that fills slot `i` with `vs[i]`. -/
def slots (vs : List TTerm) : HOSolution := fun
  | .vLocal i => vs[i]?
  | _ => none

theorem slots_loc (vs : List TTerm) (i : Nat) : slots vs (.vLocal i) = vs[i]? := rfl

/-- Slots filled with locally closed plain terms below the frontier are a well-formed solution. -/
theorem solWf_slots {n bound : Nat} {vs : List TTerm} (hn : n ≤ vs.length)
    (lc : ∀ v ∈ vs, locallyClosed 0 v = true) (plain : ∀ v ∈ vs, Plain v)
    (above : frontier vs ≤ bound) : solWf n bound (slots vs) := by
  intro i hi
  have hlt : i < vs.length := by omega
  refine ⟨vs[i], by simp [slots_loc, hlt], lc _ (List.getElem_mem hlt),
    (plain _ (List.getElem_mem hlt)).1, namesBelow_frontier (List.getElem_mem hlt) above,
    hoIsNormal_of_noSpecial _ (plain _ (List.getElem_mem hlt)).2,
    hoHasText_of_noSpecial _ (plain _ (List.getElem_mem hlt)).2⟩

/-! ## Theories that contain the rules -/

/-- **A theory contains the instances of a rule.** -/
def HasRule (T : ScopedInst String TTerm → Prop) (store : TTerm → Prop) (famHead : String → String)
    (r : PaperRule) : Prop :=
  ∀ inst, InferInst store famHead r inst → T inst

variable {T : ScopedInst String TTerm → Prop} {store : TTerm → Prop} {famHead : String → String}
  {Γ : List (String × TTerm)}

/-- A rule instance whose premises are derived is derived. -/
theorem derive_instance {r : PaperRule} (hT : HasRule T store famHead r) {c : TTerm}
    {τ : HOSolution} {bound : Nat} {prems : List (ScopedPrem String TTerm)}
    (kind : r.kind = .infer) (concls : r.concls = [c]) (sol : solWf r.nlocals bound τ)
    (inst : PremListInst store famHead r.isWild bound τ r.prems prems)
    (derived : ∀ p ∈ prems, SPremDerivable T Γ p) {j : TTerm} (concl : hoSW τ 0 c = j) :
    SDerivable T Γ j := by
  subst concl
  exact SDerivable.rule (r := ⟨prems, hoSW τ 0 c⟩) (hT _ ⟨c, τ, bound, kind, concls, sol, inst, rfl⟩) derived

/-! ## Builders: rules without binder slots -/

theorem build_redRefl (hT : HasRule T store famHead rRedRefl) {M : TTerm}
    (lc : locallyClosed 0 M = true) (plain : Plain M) :
    SDerivable T Γ (.app "reduces" [M, M]) := by
  refine derive_instance (τ := slots [M]) (bound := frontier [M]) hT rfl rfl
    (solWf_slots (by simp [rRedRefl, PaperRule.nlocals]) (by simpa using lc) (by simpa using plain) le_rfl)
    .nil (fun _ h => by cases h) ?_
  simp [hoSW_app_ite, hoSW_loc_of_some (show slots [M] (.vLocal 0) = some M from rfl)]

theorem build_redStep (hT : HasRule T store famHead rRedStep) {M N V : TTerm}
    (lc : ∀ v ∈ [M, N, V], locallyClosed 0 v = true) (plain : ∀ v ∈ [M, N, V], Plain v)
    (d1 : SDerivable T Γ (.app "step" [M, N])) (d2 : SDerivable T Γ (.app "reduces" [N, V])) :
    SDerivable T Γ (.app "reduces" [M, V]) := by
  have h0 : slots [M, N, V] (.vLocal 0) = some M := rfl
  have h1 : slots [M, N, V] (.vLocal 1) = some N := rfl
  have h2 : slots [M, N, V] (.vLocal 2) = some V := rfl
  refine derive_instance (τ := slots [M, N, V]) (bound := frontier [M, N, V]) hT rfl rfl
    (solWf_slots (by simp [rRedStep, PaperRule.nlocals]) lc plain le_rfl)
    (.cons .atom (.cons .atom .nil)) (fun p hp => ?_) ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      List.map_cons, List.map_nil, hoSW_loc_of_some h0, hoSW_loc_of_some h1,
      hoSW_loc_of_some h2] at hp
    rcases hp with rfl | rfl
    · exact .req d1
    · exact .req d2
  · simp [hoSW_app_ite, hoSW_loc_of_some h0, hoSW_loc_of_some h2]

theorem build_convJoin (hT : HasRule T store famHead rConvJoin) {A C B : TTerm}
    (lc : ∀ v ∈ [A, C, B], locallyClosed 0 v = true) (plain : ∀ v ∈ [A, C, B], Plain v)
    (d1 : SDerivable T Γ (.app "reduces" [A, C])) (d2 : SDerivable T Γ (.app "reduces" [B, C])) :
    SDerivable T Γ (.app "conv" [A, B]) := by
  have h0 : slots [A, C, B] (.vLocal 0) = some A := rfl
  have h1 : slots [A, C, B] (.vLocal 1) = some C := rfl
  have h2 : slots [A, C, B] (.vLocal 2) = some B := rfl
  refine derive_instance (τ := slots [A, C, B]) (bound := frontier [A, C, B]) hT rfl rfl
    (solWf_slots (by simp [rConvJoin, PaperRule.nlocals]) lc plain le_rfl)
    (.cons .atom (.cons .atom .nil)) (fun p hp => ?_) ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      List.map_cons, List.map_nil, hoSW_loc_of_some h0, hoSW_loc_of_some h1,
      hoSW_loc_of_some h2] at hp
    rcases hp with rfl | rfl
    · exact .req d1
    · exact .req d2
  · simp [hoSW_app_ite, hoSW_loc_of_some h0, hoSW_loc_of_some h2]

theorem build_stepHead (hT : HasRule T store famHead rStepHead) {M N : TTerm}
    (lc : ∀ v ∈ [M, N], locallyClosed 0 v = true) (plain : ∀ v ∈ [M, N], Plain v)
    (d : SDerivable T Γ (.app "head-step" [M, N])) :
    SDerivable T Γ (.app "step" [M, N]) := by
  have h0 : slots [M, N] (.vLocal 0) = some M := rfl
  have h1 : slots [M, N] (.vLocal 1) = some N := rfl
  refine derive_instance (τ := slots [M, N]) (bound := frontier [M, N]) hT rfl rfl
    (solWf_slots (by simp [rStepHead, PaperRule.nlocals]) lc plain le_rfl)
    (.cons .atom .nil) (fun p hp => ?_) ?_
  · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false, List.map_cons,
      List.map_nil, hoSW_loc_of_some h0, hoSW_loc_of_some h1] at hp
    subst hp
    exact .req d
  · simp [hoSW_app_ite, hoSW_loc_of_some h0, hoSW_loc_of_some h1]

/-- A congruence rule with one premise and three plain slots: the premise relates slots 0 and 1. -/
theorem build_three (r : PaperRule) (hT : HasRule T store famHead r) (pred : String)
    (kind : r.kind = .infer) (len : r.nlocals ≤ 3)
    (prems : r.prems = [.atom pred [.loc 0, .loc 1]]) {c : TTerm} (concls : r.concls = [c])
    {X Y Z : TTerm} (lc : ∀ v ∈ [X, Y, Z], locallyClosed 0 v = true)
    (plain : ∀ v ∈ [X, Y, Z], Plain v)
    (d : SDerivable T Γ (.app pred [X, Y])) {j : TTerm} (concl : hoSW (slots [X, Y, Z]) 0 c = j) :
    SDerivable T Γ j := by
  have h0 : slots [X, Y, Z] (.vLocal 0) = some X := rfl
  have h1 : slots [X, Y, Z] (.vLocal 1) = some Y := rfl
  refine derive_instance (τ := slots [X, Y, Z]) (bound := frontier [X, Y, Z]) hT kind concls
    (solWf_slots (by simpa using len) lc plain le_rfl)
    (by rw [prems]; exact .cons .atom .nil) (fun p hp => ?_) concl
  simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false, List.map_cons,
    List.map_nil, hoSW_loc_of_some h0, hoSW_loc_of_some h1] at hp
  subst hp
  exact .req d

theorem build_stepAppFn (hT : HasRule T store famHead rStepAppFn) {F G U : TTerm}
    (lc : ∀ v ∈ [F, G, U], locallyClosed 0 v = true) (plain : ∀ v ∈ [F, G, U], Plain v)
    (d : SDerivable T Γ (.app "step" [F, G])) :
    SDerivable T Γ (.app "step" [.app "App" [F, U], .app "App" [G, U]]) :=
  build_three rStepAppFn hT "step" rfl (by decide) rfl rfl lc plain d (by
    simp [hoSW_app_ite, hoSW_loc_of_some (show slots [F, G, U] (.vLocal 0) = some F from rfl),
      hoSW_loc_of_some (show slots [F, G, U] (.vLocal 1) = some G from rfl),
      hoSW_loc_of_some (show slots [F, G, U] (.vLocal 2) = some U from rfl)])

theorem build_stepAppArg (hT : HasRule T store famHead rStepAppArg) {U V F : TTerm}
    (lc : ∀ v ∈ [U, V, F], locallyClosed 0 v = true) (plain : ∀ v ∈ [U, V, F], Plain v)
    (d : SDerivable T Γ (.app "step" [U, V])) :
    SDerivable T Γ (.app "step" [.app "App" [F, U], .app "App" [F, V]]) :=
  build_three rStepAppArg hT "step" rfl (by decide) rfl rfl lc plain d (by
    simp [hoSW_app_ite, hoSW_loc_of_some (show slots [U, V, F] (.vLocal 0) = some U from rfl),
      hoSW_loc_of_some (show slots [U, V, F] (.vLocal 1) = some V from rfl),
      hoSW_loc_of_some (show slots [U, V, F] (.vLocal 2) = some F from rfl)])

theorem build_stepImpL (hT : HasRule T store famHead rStepImpL) {P R Q : TTerm}
    (lc : ∀ v ∈ [P, R, Q], locallyClosed 0 v = true) (plain : ∀ v ∈ [P, R, Q], Plain v)
    (d : SDerivable T Γ (.app "step" [P, R])) :
    SDerivable T Γ (.app "step" [.app "Imp" [P, Q], .app "Imp" [R, Q]]) :=
  build_three rStepImpL hT "step" rfl (by decide) rfl rfl lc plain d (by
    simp [hoSW_app_ite, hoSW_loc_of_some (show slots [P, R, Q] (.vLocal 0) = some P from rfl),
      hoSW_loc_of_some (show slots [P, R, Q] (.vLocal 1) = some R from rfl),
      hoSW_loc_of_some (show slots [P, R, Q] (.vLocal 2) = some Q from rfl)])

theorem build_stepImpR (hT : HasRule T store famHead rStepImpR) {Q R P : TTerm}
    (lc : ∀ v ∈ [Q, R, P], locallyClosed 0 v = true) (plain : ∀ v ∈ [Q, R, P], Plain v)
    (d : SDerivable T Γ (.app "step" [Q, R])) :
    SDerivable T Γ (.app "step" [.app "Imp" [P, Q], .app "Imp" [P, R]]) :=
  build_three rStepImpR hT "step" rfl (by decide) rfl rfl lc plain d (by
    simp [hoSW_app_ite, hoSW_loc_of_some (show slots [Q, R, P] (.vLocal 0) = some Q from rfl),
      hoSW_loc_of_some (show slots [Q, R, P] (.vLocal 1) = some R from rfl),
      hoSW_loc_of_some (show slots [Q, R, P] (.vLocal 2) = some P from rfl)])

theorem build_stepTapp (hT : HasRule T store famHead rStepTapp) {F G A : TTerm}
    (lc : ∀ v ∈ [F, G, A], locallyClosed 0 v = true) (plain : ∀ v ∈ [F, G, A], Plain v)
    (d : SDerivable T Γ (.app "step" [F, G])) :
    SDerivable T Γ (.app "step" [.app "TypeApp" [F, A], .app "TypeApp" [G, A]]) :=
  build_three rStepTapp hT "step" rfl (by decide) rfl rfl lc plain d (by
    simp [hoSW_app_ite, hoSW_loc_of_some (show slots [F, G, A] (.vLocal 0) = some F from rfl),
      hoSW_loc_of_some (show slots [F, G, A] (.vLocal 1) = some G from rfl),
      hoSW_loc_of_some (show slots [F, G, A] (.vLocal 2) = some A from rfl)])

theorem build_headApp (hT : HasRule T store famHead rHeadApp) {F G U : TTerm}
    (lc : ∀ v ∈ [F, G, U], locallyClosed 0 v = true) (plain : ∀ v ∈ [F, G, U], Plain v)
    (d : SDerivable T Γ (.app "head-step" [F, G])) :
    SDerivable T Γ (.app "head-step" [.app "App" [F, U], .app "App" [G, U]]) :=
  build_three rHeadApp hT "head-step" rfl (by decide) rfl rfl lc plain d (by
    simp [hoSW_app_ite, hoSW_loc_of_some (show slots [F, G, U] (.vLocal 0) = some F from rfl),
      hoSW_loc_of_some (show slots [F, G, U] (.vLocal 1) = some G from rfl),
      hoSW_loc_of_some (show slots [F, G, U] (.vLocal 2) = some U from rfl)])

theorem build_headTapp (hT : HasRule T store famHead rHeadTapp) {F G A : TTerm}
    (lc : ∀ v ∈ [F, G, A], locallyClosed 0 v = true) (plain : ∀ v ∈ [F, G, A], Plain v)
    (d : SDerivable T Γ (.app "head-step" [F, G])) :
    SDerivable T Γ (.app "head-step" [.app "TypeApp" [F, A], .app "TypeApp" [G, A]]) :=
  build_three rHeadTapp hT "head-step" rfl (by decide) rfl rfl lc plain d (by
    simp [hoSW_app_ite, hoSW_loc_of_some (show slots [F, G, A] (.vLocal 0) = some F from rfl),
      hoSW_loc_of_some (show slots [F, G, A] (.vLocal 1) = some G from rfl),
      hoSW_loc_of_some (show slots [F, G, A] (.vLocal 2) = some A from rfl)])

theorem build_headBeta (hT : HasRule T store famHead rHeadBeta) {A B U : TTerm}
    (lc : ∀ v ∈ [A, .lam B, U], locallyClosed 0 v = true) (plain : ∀ v ∈ [A, .lam B, U], Plain v) :
    SDerivable T Γ (.app "head-step" [.app "App" [.app "Lam" [A, .lam B], U],
      hoSubst (hoInstMap 0 U) B]) := by
  have h0 : slots [A, .lam B, U] (.vLocal 0) = some A := rfl
  have h1 : slots [A, .lam B, U] (.vLocal 1) = some (.lam B) := rfl
  have h2 : slots [A, .lam B, U] (.vLocal 2) = some U := rfl
  refine derive_instance (τ := slots [A, .lam B, U]) (bound := frontier [A, .lam B, U]) hT rfl rfl
    (solWf_slots (by simp [rHeadBeta, PaperRule.nlocals]) lc plain le_rfl) .nil
    (fun _ h => by cases h) ?_
  have hbeta : hoSW (slots [A, .lam B, U]) 0 (.app "@apply" [.loc 1, .loc 2]) =
      hoSubst (hoInstMap 0 U) B := by
    rw [hoSW_beta1 h1, hoSW_loc_of_some h2]
    exact hoSubst_congr (fun j => (hoInstMap_zero U j).symm) B
  simp only [Syntax.ap, Syntax.l, Syntax.bv]
  rw [hoSW_app_ite]
  simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, hbeta]
  rw [hoSW_app_ite]
  simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
    hoSW_loc_of_some h2]
  rw [hoSW_app_ite]
  simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
    hoSW_loc_of_some h0, hoSW_eta_lam h1]

theorem build_headTbeta (hT : HasRule T store famHead rHeadTbeta) {B A : TTerm}
    (lc : ∀ v ∈ [.lam B, A], locallyClosed 0 v = true) (plain : ∀ v ∈ [.lam B, A], Plain v) :
    SDerivable T Γ (.app "head-step" [.app "TypeApp" [.app "TypeLam" [.lam B], A],
      hoSubst (hoInstMap 0 A) B]) := by
  have h0 : slots [.lam B, A] (.vLocal 0) = some (.lam B) := rfl
  have h1 : slots [.lam B, A] (.vLocal 1) = some A := rfl
  refine derive_instance (τ := slots [.lam B, A]) (bound := frontier [.lam B, A]) hT rfl rfl
    (solWf_slots (by simp [rHeadTbeta, PaperRule.nlocals]) lc plain le_rfl) .nil
    (fun _ h => by cases h) ?_
  have hbeta : hoSW (slots [.lam B, A]) 0 (.app "@apply" [.loc 0, .loc 1]) =
      hoSubst (hoInstMap 0 A) B := by
    rw [hoSW_beta1 h0, hoSW_loc_of_some h1]
    exact hoSubst_congr (fun j => (hoInstMap_zero A j).symm) B
  simp only [Syntax.ap, Syntax.l, Syntax.bv]
  rw [hoSW_app_ite]
  simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, hbeta]
  rw [hoSW_app_ite]
  simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
    hoSW_loc_of_some h1]
  rw [hoSW_app_ite]
  simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
    hoSW_eta_lam h0]

theorem build_headUnfold (hT : HasRule T store famHead rHeadUnfold) {c k B : TTerm}
    (lc : ∀ v ∈ [c, k, B], locallyClosed 0 v = true) (plain : ∀ v ∈ [c, k, B], Plain v)
    (d : SDerivable T Γ (.app "entry" [.app "Named" [c], .app "body" [k, B]])) :
    SDerivable T Γ (.app "head-step" [.app "Named" [c], B]) := by
  have h0 : slots [c, k, B] (.vLocal 0) = some c := rfl
  have h1 : slots [c, k, B] (.vLocal 1) = some k := rfl
  have h2 : slots [c, k, B] (.vLocal 2) = some B := rfl
  refine derive_instance (τ := slots [c, k, B]) (bound := frontier [c, k, B]) hT rfl rfl
    (solWf_slots (by simp [rHeadUnfold, PaperRule.nlocals]) lc plain le_rfl)
    (.cons .atom .nil) (fun p hp => ?_) ?_
  · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false, List.map_cons,
      List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hoSW_loc_of_some h0, hoSW_loc_of_some h1, hoSW_loc_of_some h2] at hp
    subst hp
    exact .req d
  · simp [hoSW_app_ite, hoSW_loc_of_some h0, hoSW_loc_of_some h2]

theorem build_stepEta (hT : HasRule T store famHead rStepEta) {A F : TTerm}
    (lc : ∀ v ∈ [A, F], locallyClosed 0 v = true) (plain : ∀ v ∈ [A, F], Plain v) :
    SDerivable T Γ (.app "step" [.app "Lam" [A, .lam (.app "App" [F, .bvar 0])], F]) := by
  have h0 : slots [A, F] (.vLocal 0) = some A := rfl
  have h1 : slots [A, F] (.vLocal 1) = some F := rfl
  refine derive_instance (τ := slots [A, F]) (bound := frontier [A, F]) hT rfl rfl
    (solWf_slots (by simp [rStepEta, PaperRule.nlocals]) lc plain le_rfl) .nil
    (fun _ h => by cases h) ?_
  simp [hoSW_app_ite, hoSW_loc_of_some h0, hoSW_loc_of_some h1,
    hoSW_lam_slot_bvar "App" h1 (lc F (by simp)) (by decide)]

theorem build_stepTeta (hT : HasRule T store famHead rStepTeta) {F : TTerm}
    (lc : locallyClosed 0 F = true) (plain : Plain F) :
    SDerivable T Γ (.app "step" [.app "TypeLam" [.lam (.app "TypeApp" [F, .bvar 0])], F]) := by
  have h0 : slots [F] (.vLocal 0) = some F := rfl
  refine derive_instance (τ := slots [F]) (bound := frontier [F]) hT rfl rfl
    (solWf_slots (by simp [rStepTeta, PaperRule.nlocals]) (by simpa using lc) (by simpa using plain)
      le_rfl) .nil (fun _ h => by cases h) ?_
  simp [hoSW_app_ite, hoSW_loc_of_some h0, hoSW_lam_slot_bvar "TypeApp" h0 lc (by decide)]

theorem build_whnfImp (hT : HasRule T store famHead rWhnfImp) {P Q : TTerm}
    (lc : ∀ v ∈ [P, Q], locallyClosed 0 v = true) (plain : ∀ v ∈ [P, Q], Plain v) :
    SDerivable T Γ (.app "whnf" [.app "Imp" [P, Q], .app "Imp" [P, Q]]) := by
  have h0 : slots [P, Q] (.vLocal 0) = some P := rfl
  have h1 : slots [P, Q] (.vLocal 1) = some Q := rfl
  refine derive_instance (τ := slots [P, Q]) (bound := frontier [P, Q]) hT rfl rfl
    (solWf_slots (by simp [rWhnfImp, PaperRule.nlocals]) lc plain le_rfl) .nil
    (fun _ h => by cases h) ?_
  simp [hoSW_app_ite, hoSW_loc_of_some h0, hoSW_loc_of_some h1]

theorem build_whnfAll (hT : HasRule T store famHead rWhnfAll) {A B : TTerm}
    (lc : ∀ v ∈ [A, .lam B], locallyClosed 0 v = true) (plain : ∀ v ∈ [A, .lam B], Plain v) :
    SDerivable T Γ (.app "whnf" [.app "All" [A, .lam B], .app "All" [A, .lam B]]) := by
  have h0 : slots [A, .lam B] (.vLocal 0) = some A := rfl
  have h1 : slots [A, .lam B] (.vLocal 1) = some (.lam B) := rfl
  refine derive_instance (τ := slots [A, .lam B]) (bound := frontier [A, .lam B]) hT rfl rfl
    (solWf_slots (by simp [rWhnfAll, PaperRule.nlocals]) lc plain le_rfl) .nil
    (fun _ h => by cases h) ?_
  simp [hoSW_app_ite, hoSW_loc_of_some h0, hoSW_eta_lam h1]

theorem build_whnfTall (hT : HasRule T store famHead rWhnfTall) {B : TTerm}
    (lc : locallyClosed 0 (.lam B) = true) (plain : Plain (.lam B)) :
    SDerivable T Γ (.app "whnf" [.app "TypeAll" [.lam B], .app "TypeAll" [.lam B]]) := by
  have h0 : slots [.lam B] (.vLocal 0) = some (.lam B) := rfl
  refine derive_instance (τ := slots [.lam B]) (bound := frontier [.lam B]) hT rfl rfl
    (solWf_slots (by simp [rWhnfTall, PaperRule.nlocals]) (by simpa using lc) (by simpa using plain)
      le_rfl) .nil (fun _ h => by cases h) ?_
  simp [hoSW_app_ite, hoSW_eta_lam h0]

theorem build_whnfStep (hT : HasRule T store famHead rWhnfStep) {M N V : TTerm}
    (lc : ∀ v ∈ [M, N, V], locallyClosed 0 v = true) (plain : ∀ v ∈ [M, N, V], Plain v)
    (d1 : SDerivable T Γ (.app "head-step" [M, N])) (d2 : SDerivable T Γ (.app "whnf" [N, V])) :
    SDerivable T Γ (.app "whnf" [M, V]) := by
  have h0 : slots [M, N, V] (.vLocal 0) = some M := rfl
  have h1 : slots [M, N, V] (.vLocal 1) = some N := rfl
  have h2 : slots [M, N, V] (.vLocal 2) = some V := rfl
  refine derive_instance (τ := slots [M, N, V]) (bound := frontier [M, N, V]) hT rfl rfl
    (solWf_slots (by simp [rWhnfStep, PaperRule.nlocals]) lc plain le_rfl)
    (.cons .atom (.cons .atom .nil)) (fun p hp => ?_) ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      List.map_cons, List.map_nil, hoSW_loc_of_some h0, hoSW_loc_of_some h1,
      hoSW_loc_of_some h2] at hp
    rcases hp with rfl | rfl
    · exact .req d1
    · exact .req d2
  · simp [hoSW_app_ite, hoSW_loc_of_some h0, hoSW_loc_of_some h2]

/-! ## Builders: congruences under a binder -/

/-- The value of a fresh slot before the fresh premise opens it. -/
def dummySlot : TTerm := .app "Prop" []

theorem dummySlot_lc : locallyClosed 0 dummySlot = true := rfl
theorem dummySlot_plain : Plain dummySlot := ⟨rfl, rfl⟩

/-- A fresh premise with one atom: its instance asks the atom at every fresh atom. -/
theorem fresh1_inst {wild : Nat → Bool} {bound x : Nat} {τ : HOSolution} {body : List PaperPrem}
    {child : Nat → ScopedPrem String TTerm}
    (h : ∀ k, bound ≤ k →
      PremListInst store famHead wild (k + 1) (updLoc τ x (freshAtom k)) body [child k]) :
    PremInst store famHead wild bound τ (.fresh x body) [.all child] := by
  change PremInst store famHead wild bound τ (.fresh x body)
    (List.ofFn (fun _ : Fin 1 => ScopedPrem.all child))
  exact .fresh (count := 1) (children := fun k _ => child k) h

/-- A congruence rule under a binder: slot 0 is the fresh atom, slots 1 and 2 hold the two bodies,
and its premise relates the bodies opened at every fresh atom. -/
theorem build_binder (r : PaperRule) (hT : HasRule T store famHead r) (pred : String)
    (kind : r.kind = .infer)
    (prems : r.prems = [.fresh 0 [.atom pred [.app "@apply" [.loc 1, .loc 0],
      .app "@apply" [.loc 2, .loc 0]]]])
    {c : TTerm} (concls : r.concls = [c]) {vs : List TTerm} (len : r.nlocals ≤ vs.length)
    (lc : ∀ v ∈ vs, locallyClosed 0 v = true) (plain : ∀ v ∈ vs, Plain v)
    {B C : TTerm} (hB : vs[1]? = some (.lam B)) (hC : vs[2]? = some (.lam C))
    {bound : Nat} (above : frontier vs ≤ bound)
    (d : ∀ k, bound ≤ k → SDerivable T Γ (.app pred [hoSubst (hoInstMap 0 (freshAtom k)) B,
      hoSubst (hoInstMap 0 (freshAtom k)) C]))
    {j : TTerm} (concl : hoSW (slots vs) 0 c = j) :
    SDerivable T Γ j := by
  refine derive_instance (τ := slots vs) (bound := bound) hT kind concls
    (solWf_slots len lc plain above)
    (by rw [prems]; exact .cons (fresh1_inst fun k _ => .cons .atom .nil) .nil) (fun p hp => ?_)
    concl
  simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  refine .all (List.range bound) fun k hk => .req ?_
  have hk' : bound ≤ k := by simpa using hk
  simp only [List.map_cons, List.map_nil]
  rw [hoSW_open_slot (by decide) (show slots vs (.vLocal 1) = some (.lam B) from hB),
    hoSW_open_slot (by decide) (show slots vs (.vLocal 2) = some (.lam C) from hC)]
  exact d k hk'

theorem build_stepLam (hT : HasRule T store famHead rStepLam) {A B C : TTerm}
    (lc : ∀ v ∈ [dummySlot, .lam B, .lam C, A], locallyClosed 0 v = true)
    (plain : ∀ v ∈ [dummySlot, .lam B, .lam C, A], Plain v) {bound : Nat}
    (above : frontier [dummySlot, .lam B, .lam C, A] ≤ bound)
    (d : ∀ k, bound ≤ k → SDerivable T Γ (.app "step" [hoSubst (hoInstMap 0 (freshAtom k)) B,
      hoSubst (hoInstMap 0 (freshAtom k)) C])) :
    SDerivable T Γ (.app "step" [.app "Lam" [A, .lam B], .app "Lam" [A, .lam C]]) :=
  build_binder rStepLam hT "step" rfl rfl rfl (by simp [rStepLam, PaperRule.nlocals]) lc plain rfl rfl
    above d (by
      simp [hoSW_app_ite,
        hoSW_loc_of_some (show slots [dummySlot, .lam B, .lam C, A] (.vLocal 3) = some A from rfl),
        hoSW_eta_lam (show slots [dummySlot, .lam B, .lam C, A] (.vLocal 1) = some (.lam B) from rfl),
        hoSW_eta_lam (show slots [dummySlot, .lam B, .lam C, A] (.vLocal 2) = some (.lam C) from rfl)])

theorem build_stepAll (hT : HasRule T store famHead rStepAll) {A B C : TTerm}
    (lc : ∀ v ∈ [dummySlot, .lam B, .lam C, A], locallyClosed 0 v = true)
    (plain : ∀ v ∈ [dummySlot, .lam B, .lam C, A], Plain v) {bound : Nat}
    (above : frontier [dummySlot, .lam B, .lam C, A] ≤ bound)
    (d : ∀ k, bound ≤ k → SDerivable T Γ (.app "step" [hoSubst (hoInstMap 0 (freshAtom k)) B,
      hoSubst (hoInstMap 0 (freshAtom k)) C])) :
    SDerivable T Γ (.app "step" [.app "All" [A, .lam B], .app "All" [A, .lam C]]) :=
  build_binder rStepAll hT "step" rfl rfl rfl (by simp [rStepAll, PaperRule.nlocals]) lc plain rfl rfl
    above d (by
      simp [hoSW_app_ite,
        hoSW_loc_of_some (show slots [dummySlot, .lam B, .lam C, A] (.vLocal 3) = some A from rfl),
        hoSW_eta_lam (show slots [dummySlot, .lam B, .lam C, A] (.vLocal 1) = some (.lam B) from rfl),
        hoSW_eta_lam (show slots [dummySlot, .lam B, .lam C, A] (.vLocal 2) = some (.lam C) from rfl)])

theorem build_stepTlam (hT : HasRule T store famHead rStepTlam) {B C : TTerm}
    (lc : ∀ v ∈ [dummySlot, .lam B, .lam C], locallyClosed 0 v = true)
    (plain : ∀ v ∈ [dummySlot, .lam B, .lam C], Plain v) {bound : Nat}
    (above : frontier [dummySlot, .lam B, .lam C] ≤ bound)
    (d : ∀ k, bound ≤ k → SDerivable T Γ (.app "step" [hoSubst (hoInstMap 0 (freshAtom k)) B,
      hoSubst (hoInstMap 0 (freshAtom k)) C])) :
    SDerivable T Γ (.app "step" [.app "TypeLam" [.lam B], .app "TypeLam" [.lam C]]) :=
  build_binder rStepTlam hT "step" rfl rfl rfl (by simp [rStepTlam, PaperRule.nlocals]) lc plain rfl rfl
    above d (by
      simp [hoSW_app_ite,
        hoSW_eta_lam (show slots [dummySlot, .lam B, .lam C] (.vLocal 1) = some (.lam B) from rfl),
        hoSW_eta_lam (show slots [dummySlot, .lam B, .lam C] (.vLocal 2) = some (.lam C) from rfl)])

theorem build_stepTall (hT : HasRule T store famHead rStepTall) {B C : TTerm}
    (lc : ∀ v ∈ [dummySlot, .lam B, .lam C], locallyClosed 0 v = true)
    (plain : ∀ v ∈ [dummySlot, .lam B, .lam C], Plain v) {bound : Nat}
    (above : frontier [dummySlot, .lam B, .lam C] ≤ bound)
    (d : ∀ k, bound ≤ k → SDerivable T Γ (.app "step" [hoSubst (hoInstMap 0 (freshAtom k)) B,
      hoSubst (hoInstMap 0 (freshAtom k)) C])) :
    SDerivable T Γ (.app "step" [.app "TypeAll" [.lam B], .app "TypeAll" [.lam C]]) :=
  build_binder rStepTall hT "step" rfl rfl rfl (by simp [rStepTall, PaperRule.nlocals]) lc plain rfl rfl
    above d (by
      simp [hoSW_app_ite,
        hoSW_eta_lam (show slots [dummySlot, .lam B, .lam C] (.vLocal 1) = some (.lam B) from rfl),
        hoSW_eta_lam (show slots [dummySlot, .lam B, .lam C] (.vLocal 2) = some (.lam C) from rfl)])

/-! ## Opening and abstracting at a fresh atom -/

theorem freshAtom_lc (k : Nat) : locallyClosed 0 (freshAtom k) = true := rfl

/-- The term is the fresh atom `k`. -/
def isFreshAt (k : Nat) : TTerm → Bool
  | .app "fv" [.app "lv" [.name j]] => j == k
  | _ => false

theorem isFreshAt_iff {k : Nat} {t : TTerm} : isFreshAt k t = true ↔ t = freshAtom k := by
  constructor
  · intro h
    unfold isFreshAt at h
    split at h
    · simp only [beq_iff_eq] at h
      subst h
      rfl
    · cases h
  · rintro rfl
    simp [isFreshAt, freshAtom]

mutual
/-- **Closing a binder at the fresh atom `k`**: below `d` binders each occurrence of the atom becomes
the variable bound `d` binders out. -/
def closeFresh (k d : Nat) : TTerm → TTerm
  | .lam b => .lam (closeFresh k (d + 1) b)
  | .app f args => if isFreshAt k (.app f args) then .bvar d else .app f (closeFreshList k d args)
  | t => t

def closeFreshList (k d : Nat) : List TTerm → List TTerm
  | [] => []
  | t :: ts => closeFresh k d t :: closeFreshList k d ts
end

mutual
/-- **Opening undoes closing** on a term whose variables are bound inside it. -/
theorem open_closeFresh (k : Nat) :
    ∀ (d : Nat) (t : TTerm), locallyClosed d t = true →
      hoSubst (hoInstMap d (freshAtom k)) (closeFresh k d t) = t
  | d, .bvar i, h => by
      simp only [locallyClosed, decide_eq_true_eq] at h
      simp [closeFresh, hoSubst, hoInstMap, h]
  | d, .lam b, h => by
      simp only [locallyClosed] at h
      simp only [closeFresh, hoSubst]
      rw [hoSubst_congr (fun j => hoUpS_hoInstMap (freshAtom_lc k) j) _, open_closeFresh k (d + 1) b h]
  | d, .app f args, h => by
      simp only [locallyClosed] at h
      simp only [closeFresh]
      split
      · next fresh =>
          rw [isFreshAt_iff.mp fresh]
          simp [hoSubst, hoInstMap]
      · simp only [hoSubst]
        rw [open_closeFreshList k d args h]
  | _, .code _, _ | _, .str _, _ | _, .name _, _ | _, .var _, _ | _, .loc _, _ | _, .fresh _, _ => rfl
theorem open_closeFreshList (k : Nat) :
    ∀ (d : Nat) (ts : List TTerm), locallyClosedList d ts = true →
      hoSubstList (hoInstMap d (freshAtom k)) (closeFreshList k d ts) = ts
  | _, [], _ => rfl
  | d, t :: ts, h => by
      simp only [locallyClosedList, Bool.and_eq_true] at h
      simp only [closeFreshList, hoSubstList]
      rw [open_closeFresh k d t h.1, open_closeFreshList k d ts h.2]
end

mutual
theorem closeFresh_lc (k : Nat) :
    ∀ (d : Nat) (t : TTerm), locallyClosed d t = true → locallyClosed (d + 1) (closeFresh k d t) = true
  | d, .bvar i, h => by
      simp only [locallyClosed, decide_eq_true_eq] at h
      simp only [closeFresh, locallyClosed, decide_eq_true_eq]
      omega
  | d, .lam b, h => by
      simp only [locallyClosed] at h
      simp only [closeFresh, locallyClosed]
      exact closeFresh_lc k (d + 1) b h
  | d, .app f args, h => by
      simp only [locallyClosed] at h
      simp only [closeFresh]
      split
      · simp [locallyClosed]
      · simp only [locallyClosed]
        exact closeFreshList_lc k d args h
  | _, .code _, _ | _, .str _, _ | _, .name _, _ | _, .var _, _ | _, .loc _, _ | _, .fresh _, _ => rfl
theorem closeFreshList_lc (k : Nat) :
    ∀ (d : Nat) (ts : List TTerm), locallyClosedList d ts = true →
      locallyClosedList (d + 1) (closeFreshList k d ts) = true
  | _, [], _ => rfl
  | d, t :: ts, h => by
      simp only [locallyClosedList, Bool.and_eq_true] at h
      simp only [closeFreshList, locallyClosedList, Bool.and_eq_true]
      exact ⟨closeFresh_lc k d t h.1, closeFreshList_lc k d ts h.2⟩
end

mutual
theorem closeFresh_noMeta (k : Nat) :
    ∀ (d : Nat) (t : TTerm), noMeta t = true → noMeta (closeFresh k d t) = true
  | d, .lam b, h => by
      simp only [noMeta] at h
      simp only [closeFresh, noMeta]
      exact closeFresh_noMeta k (d + 1) b h
  | d, .app f args, h => by
      simp only [noMeta] at h
      simp only [closeFresh]
      split
      · rfl
      · simp only [noMeta]
        exact closeFreshList_noMeta k d args h
  | _, .bvar _, _ | _, .code _, _ | _, .str _, _ | _, .name _, _ => rfl
  | _, .var _, h | _, .loc _, h | _, .fresh _, h => by simp [noMeta] at h
theorem closeFreshList_noMeta (k : Nat) :
    ∀ (d : Nat) (ts : List TTerm), noMetaList ts = true → noMetaList (closeFreshList k d ts) = true
  | _, [], _ => rfl
  | d, t :: ts, h => by
      simp only [noMetaList, Bool.and_eq_true] at h
      simp only [closeFreshList, noMetaList, Bool.and_eq_true]
      exact ⟨closeFresh_noMeta k d t h.1, closeFreshList_noMeta k d ts h.2⟩
end

mutual
theorem closeFresh_noSpecial (k : Nat) :
    ∀ (d : Nat) (t : TTerm), noSpecial t = true → noSpecial (closeFresh k d t) = true
  | d, .lam b, h => by
      simp only [noSpecial] at h
      simp only [closeFresh, noSpecial]
      exact closeFresh_noSpecial k (d + 1) b h
  | d, .app f args, h => by
      simp only [noSpecial, Bool.and_eq_true] at h
      simp only [closeFresh]
      split
      · rfl
      · simp only [noSpecial, Bool.and_eq_true]
        exact ⟨h.1, closeFreshList_noSpecial k d args h.2⟩
  | _, .bvar _, _ | _, .code _, _ | _, .str _, _ | _, .name _, _ | _, .var _, _ | _, .loc _, _
  | _, .fresh _, _ => rfl
theorem closeFreshList_noSpecial (k : Nat) :
    ∀ (d : Nat) (ts : List TTerm), noSpecialList ts = true →
      noSpecialList (closeFreshList k d ts) = true
  | _, [], _ => rfl
  | d, t :: ts, h => by
      simp only [noSpecialList, Bool.and_eq_true] at h
      simp only [closeFreshList, noSpecialList, Bool.and_eq_true]
      exact ⟨closeFresh_noSpecial k d t h.1, closeFreshList_noSpecial k d ts h.2⟩
end

theorem closeFresh_plain (k d : Nat) {t : TTerm} (plain : Plain t) : Plain (closeFresh k d t) :=
  ⟨closeFresh_noMeta k d t plain.1, closeFresh_noSpecial k d t plain.2⟩

/-! ## Reading a translation back to its term -/

section Inversion

variable {bp : BasePolicy} {bs : List BKind} {ds gs : List Nat}

theorem toTm_eq_app {X : TTerm} {f u : Tm} (h : toTm bp bs ds gs X = some (.app f u)) :
    ∃ F U, X = .app "App" [F, U] ∧ toTm bp bs ds gs F = some f ∧ toTm bp bs ds gs U = some u := by
  match X, h with
  | .bvar _, h => simp [toTm] at h
  | .app fn args, h =>
      unfold toTm at h
      split at h
      · simp at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next F U =>
          cases hF : toTm bp bs ds gs F <;> cases hU : toTm bp bs ds gs U <;> simp [hF, hU] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨F, U, rfl, hF, hU⟩
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next p q => cases h₁ : toTm bp bs ds gs p <;> cases h₂ : toTm bp bs ds gs q <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next fn a => cases h₁ : toTm bp bs ds gs fn <;> cases h₂ : toTp bp bs ds a <;> simp [h₁, h₂] at h
      · simp at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTm] at h

theorem toTm_eq_imp {X : TTerm} {p q : Tm} (h : toTm bp bs ds gs X = some (.imp p q)) :
    ∃ P Q, X = .app "Imp" [P, Q] ∧ toTm bp bs ds gs P = some p ∧ toTm bp bs ds gs Q = some q := by
  match X, h with
  | .bvar _, h => simp [toTm] at h
  | .app fn args, h =>
      unfold toTm at h
      split at h
      · simp at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next F U => cases h₁ : toTm bp bs ds gs F <;> cases h₂ : toTm bp bs ds gs U <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next P Q =>
          cases hP : toTm bp bs ds gs P <;> cases hQ : toTm bp bs ds gs Q <;> simp [hP, hQ] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨P, Q, rfl, hP, hQ⟩
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next fn a => cases h₁ : toTm bp bs ds gs fn <;> cases h₂ : toTp bp bs ds a <;> simp [h₁, h₂] at h
      · simp at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTm] at h

theorem toTm_eq_lam {X : TTerm} {a : Tp} {b : Tm} (h : toTm bp bs ds gs X = some (.lam a b)) :
    ∃ A B, X = .app "Lam" [A, .lam B] ∧ toTp bp bs ds A = some a ∧
      toTm bp (.tm :: bs) ds gs B = some b := by
  match X, h with
  | .bvar _, h => simp [toTm] at h
  | .app fn args, h =>
      unfold toTm at h
      split at h
      · simp at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next F U => cases h₁ : toTm bp bs ds gs F <;> cases h₂ : toTm bp bs ds gs U <;> simp [h₁, h₂] at h
      · next A B =>
          cases hA : toTp bp bs ds A <;> cases hB : toTm bp (.tm :: bs) ds gs B <;> simp [hA, hB] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨A, B, rfl, hA, hB⟩
      · next p q => cases h₁ : toTm bp bs ds gs p <;> cases h₂ : toTm bp bs ds gs q <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next fn a => cases h₁ : toTm bp bs ds gs fn <;> cases h₂ : toTp bp bs ds a <;> simp [h₁, h₂] at h
      · simp at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTm] at h

theorem toTm_eq_all {X : TTerm} {a : Tp} {b : Tm} (h : toTm bp bs ds gs X = some (.all a b)) :
    ∃ A B, X = .app "All" [A, .lam B] ∧ toTp bp bs ds A = some a ∧
      toTm bp (.tm :: bs) ds gs B = some b := by
  match X, h with
  | .bvar _, h => simp [toTm] at h
  | .app fn args, h =>
      unfold toTm at h
      split at h
      · simp at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next F U => cases h₁ : toTm bp bs ds gs F <;> cases h₂ : toTm bp bs ds gs U <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next p q => cases h₁ : toTm bp bs ds gs p <;> cases h₂ : toTm bp bs ds gs q <;> simp [h₁, h₂] at h
      · next A B =>
          cases hA : toTp bp bs ds A <;> cases hB : toTm bp (.tm :: bs) ds gs B <;> simp [hA, hB] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨A, B, rfl, hA, hB⟩
      · next fn a => cases h₁ : toTm bp bs ds gs fn <;> cases h₂ : toTp bp bs ds a <;> simp [h₁, h₂] at h
      · simp at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTm] at h

theorem toTm_eq_typeApp {X : TTerm} {f : Tm} {a : Tp} (h : toTm bp bs ds gs X = some (.typeApp f a)) :
    ∃ F A, X = .app "TypeApp" [F, A] ∧ toTm bp bs ds gs F = some f ∧ toTp bp bs ds A = some a := by
  match X, h with
  | .bvar _, h => simp [toTm] at h
  | .app fn args, h =>
      unfold toTm at h
      split at h
      · simp at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next F U => cases h₁ : toTm bp bs ds gs F <;> cases h₂ : toTm bp bs ds gs U <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next p q => cases h₁ : toTm bp bs ds gs p <;> cases h₂ : toTm bp bs ds gs q <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next F A =>
          cases hF : toTm bp bs ds gs F <;> cases hA : toTp bp bs ds A <;> simp [hF, hA] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨F, A, rfl, hF, hA⟩
      · simp at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTm] at h

theorem toTm_eq_typeLam {X : TTerm} {b : Tm} (h : toTm bp bs ds gs X = some (.typeLam b)) :
    ∃ B, X = .app "TypeLam" [.lam B] ∧ toTm bp (.tp :: bs) ds gs B = some b := by
  match X, h with
  | .bvar _, h => simp [toTm] at h
  | .app fn args, h =>
      unfold toTm at h
      split at h
      · simp at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next F U => cases h₁ : toTm bp bs ds gs F <;> cases h₂ : toTm bp bs ds gs U <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next p q => cases h₁ : toTm bp bs ds gs p <;> cases h₂ : toTm bp bs ds gs q <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next fn a => cases h₁ : toTm bp bs ds gs fn <;> cases h₂ : toTp bp bs ds a <;> simp [h₁, h₂] at h
      · next B =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb, same⟩ := h
          cases same
          exact ⟨B, rfl, hb⟩
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTm] at h

theorem toTm_eq_typeAll {X : TTerm} {b : Tm} (h : toTm bp bs ds gs X = some (.typeAll b)) :
    ∃ B, X = .app "TypeAll" [.lam B] ∧ toTm bp (.tp :: bs) ds gs B = some b := by
  match X, h with
  | .bvar _, h => simp [toTm] at h
  | .app fn args, h =>
      unfold toTm at h
      split at h
      · simp at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next F U => cases h₁ : toTm bp bs ds gs F <;> cases h₂ : toTm bp bs ds gs U <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next p q => cases h₁ : toTm bp bs ds gs p <;> cases h₂ : toTm bp bs ds gs q <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next fn a => cases h₁ : toTm bp bs ds gs fn <;> cases h₂ : toTp bp bs ds a <;> simp [h₁, h₂] at h
      · simp at h
      · next B =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb, same⟩ := h
          cases same
          exact ⟨B, rfl, hb⟩
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTm] at h

theorem toTm_eq_named {X : TTerm} {n : Name} (h : toTm bp bs ds gs X = some (.named n)) :
    ∃ c, X = .app "Named" [c] ∧ isGroundIdx c = true ∧ encName c = n := by
  match X, h with
  | .bvar _, h => simp [toTm] at h
  | .app fn args, h =>
      unfold toTm at h
      split at h
      · simp at h
      · split at h <;> simp at h
      · next c =>
          split at h
          · next ground =>
              simp only [Option.some.injEq, Tm.named.injEq] at h
              exact ⟨c, rfl, ground, h⟩
          · cases h
      · next F U => cases h₁ : toTm bp bs ds gs F <;> cases h₂ : toTm bp bs ds gs U <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next p q => cases h₁ : toTm bp bs ds gs p <;> cases h₂ : toTm bp bs ds gs q <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next fn a => cases h₁ : toTm bp bs ds gs fn <;> cases h₂ : toTp bp bs ds a <;> simp [h₁, h₂] at h
      · simp at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTm] at h

theorem toTm_eq_db {X : TTerm} {i : UNat} (h : toTm bp bs ds gs X = some (.db i)) :
    (∃ j c, X = .bvar j ∧ lookupBVar .tm bs j = some c ∧ i = UNat.ofNat c) ∨
    (∃ k p, X = freshAtom k ∧ idxOf? k gs = some p ∧ i = UNat.ofNat (countKind .tm bs + p)) := by
  match X, h with
  | .bvar j, h =>
      simp only [toTm, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, same⟩ := h
      cases same
      exact .inl ⟨j, c, rfl, hc, rfl⟩
  | .app fn args, h =>
      unfold toTm at h
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, same⟩ := h
          cases same
          exact .inr ⟨k, p, rfl, hp, rfl⟩
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next F U => cases h₁ : toTm bp bs ds gs F <;> cases h₂ : toTm bp bs ds gs U <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next p q => cases h₁ : toTm bp bs ds gs p <;> cases h₂ : toTm bp bs ds gs q <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next fn a => cases h₁ : toTm bp bs ds gs fn <;> cases h₂ : toTp bp bs ds a <;> simp [h₁, h₂] at h
      · simp at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTm] at h

theorem toTm_eq_prim {X : TTerm} {i : UNat} (h : toTm bp bs ds gs X = some (.prim i)) :
    ∃ c, X = .app "Prim" [c] ∧ isGroundIdx c = true ∧ encIdx c = i := by
  match X, h with
  | .bvar _, h => simp [toTm] at h
  | .app fn args, h =>
      unfold toTm at h
      split at h
      · simp at h
      · next c =>
          split at h
          · next ground =>
              simp only [Option.some.injEq, Tm.prim.injEq] at h
              exact ⟨c, rfl, ground, h⟩
          · cases h
      · split at h <;> simp at h
      · next F U => cases h₁ : toTm bp bs ds gs F <;> cases h₂ : toTm bp bs ds gs U <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next p q => cases h₁ : toTm bp bs ds gs p <;> cases h₂ : toTm bp bs ds gs q <;> simp [h₁, h₂] at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTm bp (.tm :: bs) ds gs b <;> simp [h₁, h₂] at h
      · next fn a => cases h₁ : toTm bp bs ds gs fn <;> cases h₂ : toTp bp bs ds a <;> simp [h₁, h₂] at h
      · simp at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTm] at h

theorem toTp_eq_var {X : TTerm} {v : UNat} (h : toTp bp bs ds X = some (.var v)) :
    (∃ j c, X = .bvar j ∧ lookupBVar .tp bs j = some c ∧ v = UNat.ofNat c) ∨
    (∃ k p, X = freshAtom k ∧ idxOf? k ds = some p ∧ v = UNat.ofNat (countKind .tp bs + p)) := by
  match X, h with
  | .bvar j, h =>
      simp only [toTp, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, same⟩ := h
      cases same
      exact .inl ⟨j, c, rfl, hc, rfl⟩
  | .app fn args, h =>
      unfold toTp at h
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, same⟩ := h
          cases same
          exact .inr ⟨k, p, rfl, hp, rfl⟩
      · cases h
      · split at h <;> simp at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTp bp bs ds b <;> simp [h₁, h₂] at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTp] at h

theorem toTp_eq_prop {X : TTerm} (h : toTp bp bs ds X = some .prop) : X = .app "Prop" [] := by
  match X, h with
  | .bvar _, h => simp [toTp] at h
  | .app fn args, h =>
      unfold toTp at h
      split at h
      · simp at h
      · rfl
      · split at h <;> simp at h
      · next a b => cases h₁ : toTp bp bs ds a <;> cases h₂ : toTp bp bs ds b <;> simp [h₁, h₂] at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTp] at h

theorem toTp_eq_base_sorted {X : TTerm} {i : UNat} (h : toTp .sorted bs ds X = some (.base i)) :
    ∃ c, X = .app "Base" [c] ∧ isGroundIdx c = true ∧ encIdx c = i := by
  match X, h with
  | .bvar _, h => simp [toTp] at h
  | .app fn args, h =>
      unfold toTp at h
      split at h
      · simp at h
      · cases h
      · next c =>
          split at h
          · next ok =>
              simp only [Option.some.injEq, Tp.base.injEq] at h
              exact ⟨c, rfl, ok, h⟩
          · cases h
      · next a b =>
          cases h₁ : toTp .sorted bs ds a <;> cases h₂ : toTp .sorted bs ds b <;> simp [h₁, h₂] at h
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTp] at h

theorem toTp_eq_arr {X : TTerm} {a b : Tp} (h : toTp bp bs ds X = some (.arr a b)) :
    ∃ A B, X = .app "Arr" [A, B] ∧ toTp bp bs ds A = some a ∧ toTp bp bs ds B = some b := by
  match X, h with
  | .bvar _, h => simp [toTp] at h
  | .app fn args, h =>
      unfold toTp at h
      split at h
      · simp at h
      · cases h
      · split at h <;> simp at h
      · next A B =>
          cases h₁ : toTp bp bs ds A <;> cases h₂ : toTp bp bs ds B <;> simp [h₁, h₂] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨A, B, rfl, h₁, h₂⟩
      · simp at h
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTp] at h

theorem toTp_eq_all {X : TTerm} {b : Tp} (h : toTp bp bs ds X = some (.all b)) :
    ∃ B, X = .app "Forall" [.lam B] ∧ toTp bp (.tp :: bs) ds B = some b := by
  match X, h with
  | .bvar _, h => simp [toTp] at h
  | .app fn args, h =>
      unfold toTp at h
      split at h
      · simp at h
      · cases h
      · split at h <;> simp at h
      · next A B => cases h₁ : toTp bp bs ds A <;> cases h₂ : toTp bp bs ds B <;> simp [h₁, h₂] at h
      · next B =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb, same⟩ := h
          cases same
          exact ⟨B, rfl, hb⟩
      · cases h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h | .lam _, h =>
      simp [toTp] at h

end Inversion

/-! ## The sorted translation is injective -/

theorem lookupBVar_inj {k : BKind} : ∀ {bs : List BKind} {i j c : Nat},
    lookupBVar k bs i = some c → lookupBVar k bs j = some c → i = j
  | [], _, _, _, h, _ => by cases h
  | _ :: _, 0, 0, _, _, _ => rfl
  | b :: bs, 0, j + 1, c, h1, h2 => by
      simp only [lookupBVar] at h1 h2
      split at h1
      · cases h1
        simp only [Option.map_eq_some_iff] at h2
        obtain ⟨c0, _, hc⟩ := h2
        split at hc <;> omega
      · cases h1
  | b :: bs, i + 1, 0, c, h1, h2 => by
      simp only [lookupBVar] at h1 h2
      split at h2
      · cases h2
        simp only [Option.map_eq_some_iff] at h1
        obtain ⟨c0, _, hc⟩ := h1
        split at hc <;> omega
      · cases h2
  | b :: bs, i + 1, j + 1, c, h1, h2 => by
      simp only [lookupBVar, Option.map_eq_some_iff] at h1 h2
      obtain ⟨c1, h1', e1⟩ := h1
      obtain ⟨c2, h2', e2⟩ := h2
      have : c1 = c2 := by omega
      subst this
      exact congrArg (· + 1) (lookupBVar_inj h1' h2')

theorem idxOf?_inj : ∀ {xs : List Nat} {x y p : Nat},
    idxOf? x xs = some p → idxOf? y xs = some p → x = y
  | [], _, _, _, h, _ => by cases h
  | z :: zs, x, y, p, h1, h2 => by
      simp only [idxOf?] at h1 h2
      split at h1 <;> split at h2
      · next hx hy =>
          simp only [beq_iff_eq] at hx hy
          exact hx.symm.trans hy
      · next hx hy =>
          cases h1
          simp at h2
      · next hx hy =>
          cases h2
          simp at h1
      · simp only [Option.map_eq_some_iff] at h1 h2
        obtain ⟨p1, h1', e1⟩ := h1
        obtain ⟨p2, h2', e2⟩ := h2
        have : p1 = p2 := by omega
        subst this
        exact idxOf?_inj h1' h2'

/-- **The sorted translation of types is injective.** -/
theorem toTp_injective : ∀ {bs : List BKind} {ds : List Nat} {a : Tp} {X Y : TTerm},
    toTp .sorted bs ds X = some a → toTp .sorted bs ds Y = some a → X = Y
  | bs, ds, .var v, X, Y, hX, hY => by
      rcases toTp_eq_var hX with ⟨i, c, rfl, hi, rfl⟩ | ⟨k, p, rfl, hk, rfl⟩ <;>
        rcases toTp_eq_var hY with ⟨j, c', rfl, hj, he⟩ | ⟨k', p', rfl, hk', he⟩
      · have := UNat.ofNat_injective he
        subst this
        rw [lookupBVar_inj hi hj]
      · have hlt := lookupBVar_lt hi
        have := UNat.ofNat_injective he
        omega
      · have hlt := lookupBVar_lt hj
        have := UNat.ofNat_injective he
        omega
      · have : p = p' := by have := UNat.ofNat_injective he; omega
        subst this
        rw [idxOf?_inj hk hk']
  | _, _, .prop, X, Y, hX, hY => (toTp_eq_prop hX).trans (toTp_eq_prop hY).symm
  | _, _, .base i, X, Y, hX, hY => by
      obtain ⟨c, rfl, -, hc⟩ := toTp_eq_base_sorted hX
      obtain ⟨c', rfl, -, hc'⟩ := toTp_eq_base_sorted hY
      rw [encIdx_inj (hc.trans hc'.symm)]
  | _, _, .arr a b, X, Y, hX, hY => by
      obtain ⟨A, B, rfl, hA, hB⟩ := toTp_eq_arr hX
      obtain ⟨A', B', rfl, hA', hB'⟩ := toTp_eq_arr hY
      rw [toTp_injective hA hA', toTp_injective hB hB']
  | _, _, .all b, X, Y, hX, hY => by
      obtain ⟨B, rfl, hB⟩ := toTp_eq_all hX
      obtain ⟨B', rfl, hB'⟩ := toTp_eq_all hY
      rw [toTp_injective hB hB']

/-- **The sorted translation of terms is injective.** -/
theorem toTm_injective : ∀ {bs : List BKind} {ds gs : List Nat} {m : Tm} {X Y : TTerm},
    toTm .sorted bs ds gs X = some m → toTm .sorted bs ds gs Y = some m → X = Y
  | bs, ds, gs, .db v, X, Y, hX, hY => by
      rcases toTm_eq_db hX with ⟨i, c, rfl, hi, rfl⟩ | ⟨k, p, rfl, hk, rfl⟩ <;>
        rcases toTm_eq_db hY with ⟨j, c', rfl, hj, he⟩ | ⟨k', p', rfl, hk', he⟩
      · have := UNat.ofNat_injective he
        subst this
        rw [lookupBVar_inj hi hj]
      · have hlt := lookupBVar_lt hi
        have := UNat.ofNat_injective he
        omega
      · have hlt := lookupBVar_lt hj
        have := UNat.ofNat_injective he
        omega
      · have : p = p' := by have := UNat.ofNat_injective he; omega
        subst this
        rw [idxOf?_inj hk hk']
  | _, _, _, .named n, X, Y, hX, hY => by
      obtain ⟨c, rfl, -, hc⟩ := toTm_eq_named hX
      obtain ⟨c', rfl, -, hc'⟩ := toTm_eq_named hY
      rw [encName_inj (hc.trans hc'.symm)]
  | _, _, _, .prim i, X, Y, hX, hY => by
      obtain ⟨c, rfl, -, hc⟩ := toTm_eq_prim hX
      obtain ⟨c', rfl, -, hc'⟩ := toTm_eq_prim hY
      rw [encIdx_inj (hc.trans hc'.symm)]
  | _, _, _, .app f u, X, Y, hX, hY => by
      obtain ⟨F, U, rfl, hF, hU⟩ := toTm_eq_app hX
      obtain ⟨F', U', rfl, hF', hU'⟩ := toTm_eq_app hY
      rw [toTm_injective hF hF', toTm_injective hU hU']
  | _, _, _, .lam a b, X, Y, hX, hY => by
      obtain ⟨A, B, rfl, hA, hB⟩ := toTm_eq_lam hX
      obtain ⟨A', B', rfl, hA', hB'⟩ := toTm_eq_lam hY
      rw [toTp_injective hA hA', toTm_injective hB hB']
  | _, _, _, .imp p q, X, Y, hX, hY => by
      obtain ⟨P, Q, rfl, hP, hQ⟩ := toTm_eq_imp hX
      obtain ⟨P', Q', rfl, hP', hQ'⟩ := toTm_eq_imp hY
      rw [toTm_injective hP hP', toTm_injective hQ hQ']
  | _, _, _, .all a b, X, Y, hX, hY => by
      obtain ⟨A, B, rfl, hA, hB⟩ := toTm_eq_all hX
      obtain ⟨A', B', rfl, hA', hB'⟩ := toTm_eq_all hY
      rw [toTp_injective hA hA', toTm_injective hB hB']
  | _, _, _, .typeApp f a, X, Y, hX, hY => by
      obtain ⟨F, A, rfl, hF, hA⟩ := toTm_eq_typeApp hX
      obtain ⟨F', A', rfl, hF', hA'⟩ := toTm_eq_typeApp hY
      rw [toTm_injective hF hF', toTp_injective hA hA']
  | _, _, _, .typeLam b, X, Y, hX, hY => by
      obtain ⟨B, rfl, hB⟩ := toTm_eq_typeLam hX
      obtain ⟨B', rfl, hB'⟩ := toTm_eq_typeLam hY
      rw [toTm_injective hB hB']
  | _, _, _, .typeAll b, X, Y, hX, hY => by
      obtain ⟨B, rfl, hB⟩ := toTm_eq_typeAll hX
      obtain ⟨B', rfl, hB'⟩ := toTm_eq_typeAll hY
      rw [toTm_injective hB hB']

/-! ## Plain closed terms under substitution and subterms -/

mutual
theorem plain_hoSubst_inst {U : TTerm} (plainU : Plain U) (lcU : locallyClosed 0 U = true) :
    ∀ (d : Nat) (B : TTerm), Plain B → Plain (hoSubst (hoInstMap d U) B)
  | d, .bvar i, _ => by
      simp only [hoSubst, hoInstMap]
      split
      · exact ⟨rfl, rfl⟩
      · split
        · exact plainU
        · exact ⟨rfl, rfl⟩
  | d, .lam b, h => by
      simp only [hoSubst]
      rw [hoSubst_congr (fun j => hoUpS_hoInstMap lcU j) b]
      exact ⟨by simpa [noMeta] using (plain_hoSubst_inst plainU lcU (d + 1) b ⟨h.1, h.2⟩).1,
        by simpa [noSpecial] using (plain_hoSubst_inst plainU lcU (d + 1) b ⟨h.1, h.2⟩).2⟩
  | d, .app f args, h => by
      simp only [Plain, noMeta, noSpecial, Bool.and_eq_true] at h
      have ih := plainList_hoSubst_inst plainU lcU d args h.1 h.2.2
      simp only [hoSubst, Plain, noMeta, noSpecial, Bool.and_eq_true]
      exact ⟨ih.1, ⟨h.2.1, ih.2⟩⟩
  | _, .code _, h | _, .str _, h | _, .name _, h | _, .var _, h | _, .loc _, h | _, .fresh _, h => h
theorem plainList_hoSubst_inst {U : TTerm} (plainU : Plain U) (lcU : locallyClosed 0 U = true) :
    ∀ (d : Nat) (ts : List TTerm), noMetaList ts = true → noSpecialList ts = true →
      noMetaList (hoSubstList (hoInstMap d U) ts) = true ∧
        noSpecialList (hoSubstList (hoInstMap d U) ts) = true
  | _, [], _, _ => ⟨rfl, rfl⟩
  | d, t :: ts, h1, h2 => by
      simp only [noMetaList, noSpecialList, Bool.and_eq_true] at h1 h2
      have ht := plain_hoSubst_inst plainU lcU d t ⟨h1.1, h2.1⟩
      have hts := plainList_hoSubst_inst plainU lcU d ts h1.2 h2.2
      simp only [hoSubstList, noMetaList, noSpecialList, Bool.and_eq_true]
      exact ⟨⟨ht.1, hts.1⟩, ⟨ht.2, hts.2⟩⟩
end

mutual
theorem lc_hoSubst_inst {U : TTerm} (lcU : locallyClosed 0 U = true) :
    ∀ (d : Nat) (B : TTerm), locallyClosed (d + 1) B = true →
      locallyClosed d (hoSubst (hoInstMap d U) B) = true
  | d, .bvar i, h => by
      simp only [locallyClosed, decide_eq_true_eq] at h
      simp only [hoSubst, hoInstMap]
      split
      · next hi => simp [locallyClosed, hi]
      · split
        · exact locallyClosed_mono (Nat.zero_le _) U lcU
        · simp only [locallyClosed, decide_eq_true_eq]
          omega
  | d, .lam b, h => by
      simp only [locallyClosed] at h
      simp only [hoSubst, locallyClosed]
      rw [hoSubst_congr (fun j => hoUpS_hoInstMap lcU j) b]
      exact lc_hoSubst_inst lcU (d + 1) b h
  | d, .app f args, h => by
      simp only [locallyClosed] at h
      simp only [hoSubst, locallyClosed]
      exact lcList_hoSubst_inst lcU d args h
  | _, .code _, _ | _, .str _, _ | _, .name _, _ | _, .var _, _ | _, .loc _, _ | _, .fresh _, _ => rfl
theorem lcList_hoSubst_inst {U : TTerm} (lcU : locallyClosed 0 U = true) :
    ∀ (d : Nat) (ts : List TTerm), locallyClosedList (d + 1) ts = true →
      locallyClosedList d (hoSubstList (hoInstMap d U) ts) = true
  | _, [], _ => rfl
  | d, t :: ts, h => by
      simp only [locallyClosedList, Bool.and_eq_true] at h
      simp only [hoSubstList, locallyClosedList, Bool.and_eq_true]
      exact ⟨lc_hoSubst_inst lcU d t h.1, lcList_hoSubst_inst lcU d ts h.2⟩
end

theorem plain_app2 {f : String} {X Y : TTerm} (h : Plain (.app f [X, Y])) : Plain X ∧ Plain Y := by
  simp only [Plain, noMeta, noMetaList, noSpecial, noSpecialList, Bool.and_eq_true, Bool.and_true] at h
  exact ⟨⟨h.1.1, h.2.2.1⟩, ⟨h.1.2, h.2.2.2⟩⟩

theorem plain_app1 {f : String} {X : TTerm} (h : Plain (.app f [X])) : Plain X := by
  simp only [Plain, noMeta, noMetaList, noSpecial, noSpecialList, Bool.and_eq_true, Bool.and_true] at h
  exact ⟨h.1, h.2.2⟩

theorem plain_mk2 {f : String} (hf : f ≠ "@apply" ∧ f ≠ "@text") {X Y : TTerm} (hX : Plain X)
    (hY : Plain Y) : Plain (.app f [X, Y]) := by
  simp only [Plain, noMeta, noMetaList, noSpecial, noSpecialList, Bool.and_eq_true, Bool.and_true,
    bne_iff_ne, ne_eq]
  exact ⟨⟨hX.1, hY.1⟩, ⟨⟨hf.1, hf.2⟩, hX.2, hY.2⟩⟩

theorem plain_mk1 {f : String} (hf : f ≠ "@apply" ∧ f ≠ "@text") {X : TTerm} (hX : Plain X) :
    Plain (.app f [X]) := by
  simp only [Plain, noMeta, noMetaList, noSpecial, noSpecialList, Bool.and_eq_true, Bool.and_true,
    bne_iff_ne, ne_eq]
  exact ⟨hX.1, ⟨hf.1, hf.2⟩, hX.2⟩

theorem plain_lam {B : TTerm} : Plain (.lam B) ↔ Plain B := Iff.rfl

theorem lc_app2 {d : Nat} {f : String} {X Y : TTerm} :
    locallyClosed d (.app f [X, Y]) = true ↔ locallyClosed d X = true ∧ locallyClosed d Y = true := by
  simp [locallyClosed, locallyClosedList]

theorem lc_app1 {d : Nat} {f : String} {X : TTerm} :
    locallyClosed d (.app f [X]) = true ↔ locallyClosed d X = true := by
  simp [locallyClosed, locallyClosedList]

theorem lc_lam {d : Nat} {B : TTerm} : locallyClosed d (.lam B) = true ↔ locallyClosed (d + 1) B = true :=
  Iff.rfl

theorem tmTInst_tmTShift_cancel (d : Nat) (t : Tp) (m : Tm) : tmTInst d t (tmTShift d 1 m) = m := by
  induction m generalizing d with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmTShift, tmTInst, ihf, ihx]
  | lam a b ih => simp [tmTShift, tmTInst, ih, tpInst_tpShift_cancel]
  | imp p q ihp ihq => simp [tmTShift, tmTInst, ihp, ihq]
  | all a b ih => simp [tmTShift, tmTInst, ih, tpInst_tpShift_cancel]
  | typeApp f a ih => simp [tmTShift, tmTInst, ih, tpInst_tpShift_cancel]
  | typeLam b ih => simp [tmTShift, tmTInst, ih]
  | typeAll b ih => simp [tmTShift, tmTInst, ih]

/-! ## Closing removes the atom from a translated term -/

mutual
theorem namesOf_closeFresh_sub (k : Nat) :
    ∀ (d : Nat) (t : TTerm) (n : Nat), n ∈ namesOf (closeFresh k d t) → n ∈ namesOf t
  | d, .lam b, n, h => by
      simp only [closeFresh, namesOf] at h ⊢
      exact namesOf_closeFresh_sub k (d + 1) b n h
  | d, .app f args, n, h => by
      simp only [closeFresh] at h
      split at h
      · simp [namesOf] at h
      · simp only [namesOf] at h ⊢
        exact namesOfList_closeFreshList_sub k d args n h
  | _, .bvar _, _, h | _, .code _, _, h | _, .str _, _, h | _, .name _, _, h | _, .var _, _, h
  | _, .loc _, _, h | _, .fresh _, _, h => by simpa [closeFresh] using h
theorem namesOfList_closeFreshList_sub (k : Nat) :
    ∀ (d : Nat) (ts : List TTerm) (n : Nat), n ∈ namesOfList (closeFreshList k d ts) → n ∈ namesOfList ts
  | _, [], _, h => h
  | d, t :: ts, n, h => by
      simp only [closeFreshList, namesOfList, List.mem_append] at h ⊢
      rcases h with h | h
      · exact .inl (namesOf_closeFresh_sub k d t n h)
      · exact .inr (namesOfList_closeFreshList_sub k d ts n h)
end

theorem not_mem_closeFresh_ground {k d : Nat} {c : TTerm} (ground : isGroundIdx c = true) :
    ∀ n, n ∉ namesOf (closeFresh k d c) := by
  intro n h
  have hn := namesOf_closeFresh_sub k d c n h
  simp only [isGroundIdx, Bool.and_eq_true, List.isEmpty_iff] at ground
  rw [ground.2] at hn
  cases hn

theorem closeFresh_freshAtom (k d j : Nat) :
    closeFresh k d (freshAtom j) = if j = k then .bvar d else freshAtom j := by
  by_cases h : j = k
  · subst h
    have hf : isFreshAt j (freshAtom j) = true := isFreshAt_iff.mpr rfl
    simp only [freshAtom] at hf ⊢
    simp only [closeFresh, hf, ↓reduceIte]
  · simp [freshAtom, closeFresh, h, closeFreshList, isFreshAt]

theorem closeFresh_app2 (k d : Nat) (f : String) (X Y : TTerm) :
    closeFresh k d (.app f [X, Y]) = .app f [closeFresh k d X, closeFresh k d Y] := by
  have : isFreshAt k (.app f [X, Y]) = false := by
    cases e : isFreshAt k (.app f [X, Y])
    · rfl
    · have := isFreshAt_iff.mp e
      simp [freshAtom] at this
  simp [closeFresh, this, closeFreshList]

theorem closeFresh_app1 (k d : Nat) {f : String} (hf : f ≠ "fv") (X : TTerm) :
    closeFresh k d (.app f [X]) = .app f [closeFresh k d X] := by
  have : isFreshAt k (.app f [X]) = false := by
    cases e : isFreshAt k (.app f [X])
    · rfl
    · have := isFreshAt_iff.mp e
      simp only [freshAtom, TCalcSpec.Term.app.injEq] at this
      exact absurd this.1 hf
  simp [closeFresh, this, closeFreshList]

theorem closeFresh_names_tp (k : Nat) : ∀ {bs : List BKind} {ds : List Nat} {a : Tp} {t : TTerm} {d : Nat},
    toTp .sorted bs ds t = some a → k ∉ namesOf (closeFresh k d t)
  | bs, ds, .var v, t, d, h => by
      rcases toTp_eq_var h with ⟨j, c, rfl, -, -⟩ | ⟨j, p, rfl, -, -⟩
      · simp [closeFresh, namesOf]
      · rw [closeFresh_freshAtom]
        split
        · simp [namesOf]
        · next hj => simp [freshAtom, namesOf, namesOfList, Ne.symm hj]
  | _, _, .prop, t, d, h => by
      rw [toTp_eq_prop h]
      simp [closeFresh, isFreshAt, closeFreshList, namesOf, namesOfList]
  | _, _, .base i, t, d, h => by
      obtain ⟨c, rfl, ground, -⟩ := toTp_eq_base_sorted h
      rw [closeFresh_app1 k d (by decide)]
      simp only [namesOf, namesOfList, List.append_nil]
      exact not_mem_closeFresh_ground ground k
  | _, _, .arr a b, t, d, h => by
      obtain ⟨A, B, rfl, hA, hB⟩ := toTp_eq_arr h
      rw [closeFresh_app2 k d]
      simp only [namesOf, namesOfList, List.append_nil, List.mem_append, not_or]
      exact ⟨closeFresh_names_tp k hA, closeFresh_names_tp k hB⟩
  | _, _, .all b, t, d, h => by
      obtain ⟨B, rfl, hB⟩ := toTp_eq_all h
      rw [closeFresh_app1 k d (by decide)]
      simp only [namesOf, namesOfList, List.append_nil, closeFresh]
      exact closeFresh_names_tp k hB

theorem closeFresh_names_tm (k : Nat) : ∀ {bs : List BKind} {ds gs : List Nat} {m : Tm} {t : TTerm}
    {d : Nat}, toTm .sorted bs ds gs t = some m → k ∉ namesOf (closeFresh k d t)
  | bs, ds, gs, .db v, t, d, h => by
      rcases toTm_eq_db h with ⟨j, c, rfl, -, -⟩ | ⟨j, p, rfl, -, -⟩
      · simp [closeFresh, namesOf]
      · rw [closeFresh_freshAtom]
        split
        · simp [namesOf]
        · next hj => simp [freshAtom, namesOf, namesOfList, Ne.symm hj]
  | _, _, _, .named n, t, d, h => by
      obtain ⟨c, rfl, ground, -⟩ := toTm_eq_named h
      rw [closeFresh_app1 k d (by decide)]
      simp only [namesOf, namesOfList, List.append_nil]
      exact not_mem_closeFresh_ground ground k
  | _, _, _, .prim i, t, d, h => by
      obtain ⟨c, rfl, ground, -⟩ := toTm_eq_prim h
      rw [closeFresh_app1 k d (by decide)]
      simp only [namesOf, namesOfList, List.append_nil]
      exact not_mem_closeFresh_ground ground k
  | _, _, _, .app f u, t, d, h => by
      obtain ⟨F, U, rfl, hF, hU⟩ := toTm_eq_app h
      rw [closeFresh_app2 k d]
      simp only [namesOf, namesOfList, List.append_nil, List.mem_append, not_or]
      exact ⟨closeFresh_names_tm k hF, closeFresh_names_tm k hU⟩
  | _, _, _, .lam a b, t, d, h => by
      obtain ⟨A, B, rfl, hA, hB⟩ := toTm_eq_lam h
      rw [closeFresh_app2 k d]
      simp only [namesOf, namesOfList, List.append_nil, List.mem_append, not_or, closeFresh]
      exact ⟨closeFresh_names_tp k hA, closeFresh_names_tm k hB⟩
  | _, _, _, .imp p q, t, d, h => by
      obtain ⟨P, Q, rfl, hP, hQ⟩ := toTm_eq_imp h
      rw [closeFresh_app2 k d]
      simp only [namesOf, namesOfList, List.append_nil, List.mem_append, not_or]
      exact ⟨closeFresh_names_tm k hP, closeFresh_names_tm k hQ⟩
  | _, _, _, .all a b, t, d, h => by
      obtain ⟨A, B, rfl, hA, hB⟩ := toTm_eq_all h
      rw [closeFresh_app2 k d]
      simp only [namesOf, namesOfList, List.append_nil, List.mem_append, not_or, closeFresh]
      exact ⟨closeFresh_names_tp k hA, closeFresh_names_tm k hB⟩
  | _, _, _, .typeApp f a, t, d, h => by
      obtain ⟨F, A, rfl, hF, hA⟩ := toTm_eq_typeApp h
      rw [closeFresh_app2 k d]
      simp only [namesOf, namesOfList, List.append_nil, List.mem_append, not_or]
      exact ⟨closeFresh_names_tm k hF, closeFresh_names_tp k hA⟩
  | _, _, _, .typeLam b, t, d, h => by
      obtain ⟨B, rfl, hB⟩ := toTm_eq_typeLam h
      rw [closeFresh_app1 k d (by decide)]
      simp only [namesOf, namesOfList, List.append_nil, closeFresh]
      exact closeFresh_names_tm k hB
  | _, _, _, .typeAll b, t, d, h => by
      obtain ⟨B, rfl, hB⟩ := toTm_eq_typeAll h
      rw [closeFresh_app1 k d (by decide)]
      simp only [namesOf, namesOfList, List.append_nil, closeFresh]
      exact closeFresh_names_tm k hB

/-! ## Translated terms are closed under their binders -/

theorem lookupBVar_index_lt {k : BKind} : ∀ {bs : List BKind} {i c : Nat},
    lookupBVar k bs i = some c → i < bs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => by simp
  | _ :: _, _ + 1, _, h => by
      simp only [lookupBVar, Option.map_eq_some_iff] at h
      obtain ⟨_, hc, -⟩ := h
      simpa using lookupBVar_index_lt hc

theorem lc_of_ground {d : Nat} {c : TTerm} (ground : isGroundIdx c = true) :
    locallyClosed d c = true := by
  simp only [isGroundIdx, Bool.and_eq_true] at ground
  exact locallyClosed_mono (Nat.zero_le _) c ground.1.1

/-- A type translated under a binder stack is closed under it. -/
theorem lc_of_toTp : ∀ {bs : List BKind} {ds : List Nat} {a : Tp} {t : TTerm},
    toTp .sorted bs ds t = some a → locallyClosed bs.length t = true
  | _, _, .var _, _, h => by
      rcases toTp_eq_var h with ⟨_, _, rfl, hj, -⟩ | ⟨k, _, rfl, -, -⟩
      · simpa [locallyClosed] using lookupBVar_index_lt hj
      · exact locallyClosed_mono (Nat.zero_le _) _ (freshAtom_lc k)
  | _, _, .prop, _, h => by
      rw [toTp_eq_prop h]
      simp [locallyClosed, locallyClosedList]
  | _, _, .base _, _, h => by
      obtain ⟨_, rfl, ground, -⟩ := toTp_eq_base_sorted h
      exact lc_app1.mpr (lc_of_ground ground)
  | _, _, .arr _ _, _, h => by
      obtain ⟨_, _, rfl, hA, hB⟩ := toTp_eq_arr h
      exact lc_app2.mpr ⟨lc_of_toTp hA, lc_of_toTp hB⟩
  | _, _, .all _, _, h => by
      obtain ⟨_, rfl, hB⟩ := toTp_eq_all h
      exact lc_app1.mpr (lc_lam.mpr (by simpa using lc_of_toTp hB))

/-- A term translated under a binder stack is closed under it. -/
theorem lc_of_toTm : ∀ {bs : List BKind} {ds gs : List Nat} {m : Tm} {t : TTerm},
    toTm .sorted bs ds gs t = some m → locallyClosed bs.length t = true
  | _, _, _, .db _, _, h => by
      rcases toTm_eq_db h with ⟨_, _, rfl, hj, -⟩ | ⟨k, _, rfl, -, -⟩
      · simpa [locallyClosed] using lookupBVar_index_lt hj
      · exact locallyClosed_mono (Nat.zero_le _) _ (freshAtom_lc k)
  | _, _, _, .named _, _, h => by
      obtain ⟨_, rfl, ground, -⟩ := toTm_eq_named h
      exact lc_app1.mpr (lc_of_ground ground)
  | _, _, _, .prim _, _, h => by
      obtain ⟨_, rfl, ground, -⟩ := toTm_eq_prim h
      exact lc_app1.mpr (lc_of_ground ground)
  | _, _, _, .app _ _, _, h => by
      obtain ⟨_, _, rfl, hF, hU⟩ := toTm_eq_app h
      exact lc_app2.mpr ⟨lc_of_toTm hF, lc_of_toTm hU⟩
  | _, _, _, .lam _ _, _, h => by
      obtain ⟨_, _, rfl, hA, hB⟩ := toTm_eq_lam h
      exact lc_app2.mpr ⟨lc_of_toTp hA, lc_lam.mpr (by simpa using lc_of_toTm hB)⟩
  | _, _, _, .imp _ _, _, h => by
      obtain ⟨_, _, rfl, hP, hQ⟩ := toTm_eq_imp h
      exact lc_app2.mpr ⟨lc_of_toTm hP, lc_of_toTm hQ⟩
  | _, _, _, .all _ _, _, h => by
      obtain ⟨_, _, rfl, hA, hB⟩ := toTm_eq_all h
      exact lc_app2.mpr ⟨lc_of_toTp hA, lc_lam.mpr (by simpa using lc_of_toTm hB)⟩
  | _, _, _, .typeApp _ _, _, h => by
      obtain ⟨_, _, rfl, hF, hA⟩ := toTm_eq_typeApp h
      exact lc_app2.mpr ⟨lc_of_toTm hF, lc_of_toTp hA⟩
  | _, _, _, .typeLam _, _, h => by
      obtain ⟨_, rfl, hB⟩ := toTm_eq_typeLam h
      exact lc_app1.mpr (lc_lam.mpr (by simpa using lc_of_toTm hB))
  | _, _, _, .typeAll _, _, h => by
      obtain ⟨_, rfl, hB⟩ := toTm_eq_typeAll h
      exact lc_app1.mpr (lc_lam.mpr (by simpa using lc_of_toTm hB))

theorem lc0_of_toTm {ds gs : List Nat} {m : Tm} {t : TTerm} (h : toTm .sorted [] ds gs t = some m) :
    locallyClosed 0 t = true :=
  lc_of_toTm h

/-! ## Rule derivations simulate the term-level computation -/

theorem all2 {P : TTerm → Prop} {a b : TTerm} (ha : P a) (hb : P b) : ∀ v ∈ [a, b], P v := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> assumption

theorem all3 {P : TTerm → Prop} {a b c : TTerm} (ha : P a) (hb : P b) (hc : P c) :
    ∀ v ∈ [a, b, c], P v := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

theorem all4 {P : TTerm → Prop} {a b c d : TTerm} (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    ∀ v ∈ [a, b, c, d], P v := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> assumption

/-- A number above every number of the list. -/
def aboveAll (xs : List Nat) : Nat := xs.foldr max 0 + 1

theorem not_mem_of_aboveAll {xs : List Nat} {k : Nat} (h : aboveAll xs ≤ k) : k ∉ xs := by
  intro mem
  have hle : ∀ (ys : List Nat), k ∈ ys → k ≤ ys.foldr max 0 := by
    intro ys
    induction ys with
    | nil => intro h; cases h
    | cons y ys ih =>
        intro h
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp h with rfl | h
        · exact le_max_left _ _
        · exact le_trans (ih h) (le_max_right _ _)
  have := hle xs mem
  unfold aboveAll at h
  omega

theorem not_mem_of_frontier {vs : List TTerm} {v : TTerm} (mem : v ∈ vs) {k : Nat}
    (h : frontier vs ≤ k) : k ∉ namesOf v :=
  not_mem_of_namesBelow (namesBelow_frontier mem le_rfl) h

/-- **The theory derives the kernel's computation rules.** -/
structure Derives (T : ScopedInst String TTerm → Prop) (store : TTerm → Prop)
    (famHead : String → String) : Prop where
  headBeta : HasRule T store famHead rHeadBeta
  headTbeta : HasRule T store famHead rHeadTbeta
  headUnfold : HasRule T store famHead rHeadUnfold
  headApp : HasRule T store famHead rHeadApp
  headTapp : HasRule T store famHead rHeadTapp
  whnfImp : HasRule T store famHead rWhnfImp
  whnfAll : HasRule T store famHead rWhnfAll
  whnfTall : HasRule T store famHead rWhnfTall
  whnfStep : HasRule T store famHead rWhnfStep
  stepHead : HasRule T store famHead rStepHead
  stepEta : HasRule T store famHead rStepEta
  stepTeta : HasRule T store famHead rStepTeta
  stepAppFn : HasRule T store famHead rStepAppFn
  stepAppArg : HasRule T store famHead rStepAppArg
  stepLam : HasRule T store famHead rStepLam
  stepImpL : HasRule T store famHead rStepImpL
  stepImpR : HasRule T store famHead rStepImpR
  stepAll : HasRule T store famHead rStepAll
  stepTapp : HasRule T store famHead rStepTapp
  stepTlam : HasRule T store famHead rStepTlam
  stepTall : HasRule T store famHead rStepTall
  redRefl : HasRule T store famHead rRedRefl
  redStep : HasRule T store famHead rRedStep
  convJoin : HasRule T store famHead rConvJoin

/-- **The theory derives an entry for every definition of the trie**, with a plain body that
translates to the definition. -/
def DerivesEntries (T : ScopedInst String TTerm → Prop) (tt : TermTrie) : Prop :=
  ∀ n a b, ttGetFn tt n = .defn a b → ∃ c k B, encName c = n ∧
    toTm .sorted [] [] [] B = some b ∧ locallyClosed 0 k = true ∧ Plain k ∧ Plain B ∧
    ∀ Γ, SDerivable T Γ (.app "entry" [.app "Named" [c], .app "body" [k, B]])

variable (D : Derives T store famHead) {tt : TermTrie}

include D in
/-- **Head steps are derived**: every head step of a translated plain term is a derived `head-step`
judgment to a translated plain term. -/
theorem derive_headStep (entries : DerivesEntries T tt) :
    ∀ {m n : Tm}, HeadStep tt m n → ∀ {ds gs : List Nat} {M : TTerm},
      toTm .sorted [] ds gs M = some m → tmBindClosed m = true → Plain M →
      ∃ N, toTm .sorted [] ds gs N = some n ∧ Plain N ∧ SDerivable T Γ (.app "head-step" [M, N]) := by
  intro m n step
  induction step with
  | @beta a b x t inst =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      rw [tmInst_iff] at inst
      subst inst
      obtain ⟨L, U, rfl, hL, hU⟩ := toTm_eq_app hM
      obtain ⟨A, B, rfl, hA, hB⟩ := toTm_eq_lam hL
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨lcL, lcU⟩ := lc_app2.mp lc
      obtain ⟨lcA, lcB⟩ := lc_app2.mp lcL
      obtain ⟨plainL, plainU⟩ := plain_app2 plain
      obtain ⟨plainA, plainB⟩ := plain_app2 plainL
      exact ⟨hoSubst (hoInstMap 0 U) B, toTm_subst_tm .sorted B [] ds gs U x b rfl bc.1 lcB lcU hU hB,
        plain_hoSubst_inst plainU lcU 0 B plainB,
        build_headBeta D.headBeta (all3 lcA lcB lcU) (all3 plainA plainB plainU)⟩
  | @tbeta b t a inst =>
      intro ds gs M hM _ plain
      have lc := lc0_of_toTm hM
      rw [tmTInst_iff] at inst
      subst inst
      obtain ⟨L, A, rfl, hL, hA⟩ := toTm_eq_typeApp hM
      obtain ⟨B, rfl, hB⟩ := toTm_eq_typeLam hL
      obtain ⟨lcL, lcA⟩ := lc_app2.mp lc
      have lcB := lc_app1.mp lcL
      obtain ⟨plainL, plainA⟩ := plain_app2 plain
      have plainB := plain_app1 plainL
      exact ⟨hoSubst (hoInstMap 0 A) B, toTm_subst_tp .sorted B [] ds gs A a b lcB lcA hA hB,
        plain_hoSubst_inst plainA lcA 0 B plainB,
        build_headTbeta D.headTbeta (all2 lcB lcA) (all2 plainB plainA)⟩
  | @delta n rk a b get =>
      intro ds gs M hM _ plain
      have lc := lc0_of_toTm hM
      have hget : ttGetFn tt n = .defn a b := ttGetFn_of_ttGetRankedFn (ttGetRanked_iff.mp get).symm
      obtain ⟨c, rfl, -, hc⟩ := toTm_eq_named hM
      obtain ⟨c', k, B, hc', hB, lck, plaink, plainB, entry⟩ := entries _ a b hget
      have lcB := lc0_of_toTm hB
      obtain rfl : c' = c := encName_inj (hc'.trans hc.symm)
      exact ⟨B, toTm_context_weaken hB, plainB,
        build_headUnfold D.headUnfold (all3 (lc_app1.mp lc) lck lcB) (all3 (plain_app1 plain) plaink plainB)
          (entry Γ)⟩
  | @app f f' x _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨F, U, rfl, hF, hU⟩ := toTm_eq_app hM
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨lcF, lcU⟩ := lc_app2.mp lc
      obtain ⟨plainF, plainU⟩ := plain_app2 plain
      obtain ⟨F', hF', plainF', d⟩ := ih hF bc.1 plainF
      have lcF' := lc0_of_toTm hF'
      exact ⟨.app "App" [F', U], toTm_app_iff.mpr ⟨_, _, hF', hU, rfl⟩,
        plain_mk2 (by decide) plainF' plainU,
        build_headApp D.headApp (all3 lcF lcF' lcU) (all3 plainF plainF' plainU) d⟩
  | @typeApp f f' a _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨F, A, rfl, hF, hA⟩ := toTm_eq_typeApp hM
      obtain ⟨lcF, lcA⟩ := lc_app2.mp lc
      obtain ⟨plainF, plainA⟩ := plain_app2 plain
      obtain ⟨F', hF', plainF', d⟩ := ih hF bc plainF
      have lcF' := lc0_of_toTm hF'
      exact ⟨.app "TypeApp" [F', A], toTm_typeApp_iff.mpr ⟨_, _, hF', hA, rfl⟩,
        plain_mk2 (by decide) plainF' plainA,
        build_headTapp D.headTapp (all3 lcF lcF' lcA) (all3 plainF plainF' plainA) d⟩

/-- The body of a binder: a step of the body read under the binder, derived at every fresh atom
above the opened bodies and the contexts. -/
theorem derive_body {b c : Tm}
    (ih : ∀ {ds gs : List Nat} {M : TTerm}, toTm .sorted [] ds gs M = some b → tmBindClosed b = true →
      Plain M → ∃ N, toTm .sorted [] ds gs N = some c ∧ Plain N ∧ SDerivable T Γ (.app "step" [M, N]))
    (k0 : BKind) {ds gs : List Nat} {B : TTerm} (hB : toTm .sorted [k0] ds gs B = some b)
    (bcb : tmBindClosed b = true) (plainB : Plain B) :
    ∃ C, toTm .sorted [k0] ds gs C = some c ∧ Plain C ∧
      ∀ k, frontier [.lam B, .lam C] ≤ k → aboveAll (ds ++ gs) ≤ k →
        SDerivable T Γ (.app "step" [hoSubst (hoInstMap 0 (freshAtom k)) B,
          hoSubst (hoInstMap 0 (freshAtom k)) C]) := by
  have lcB : locallyClosed 1 B = true := lc_of_toTm hB
  -- one fresh atom closes the reduct back under the binder
  let kk := max (frontier [.lam B]) (aboveAll (ds ++ gs))
  have hkkB : kk ∉ namesOf B := not_mem_of_frontier (vs := [.lam B]) (v := .lam B) (by simp) (le_max_left _ _)
  have hkkdg := not_mem_of_aboveAll (le_max_right (frontier [.lam B]) (aboveAll (ds ++ gs)))
  have hkkd : kk ∉ ds := fun h => hkkdg (List.mem_append_left _ h)
  have hkkg : kk ∉ gs := fun h => hkkdg (List.mem_append_right _ h)
  have oB := toTm_open .sorted B k0 [] ds gs kk lcB hkkB hkkd hkkg
  obtain ⟨N0, hN0, plainN0, -⟩ := ih (oB.trans hB) bcb
    (plain_hoSubst_inst ⟨rfl, rfl⟩ (freshAtom_lc kk) 0 B plainB)
  have lcN0 := lc0_of_toTm hN0
  let C := closeFresh kk 0 N0
  have lcC : locallyClosed 1 C = true := closeFresh_lc kk 0 N0 lcN0
  have openC : hoSubst (hoInstMap 0 (freshAtom kk)) C = N0 := open_closeFresh kk 0 N0 lcN0
  have hkkC : kk ∉ namesOf C := closeFresh_names_tm kk hN0
  have hC : toTm .sorted [k0] ds gs C = some c := by
    have oC := toTm_open .sorted C k0 [] ds gs kk lcC hkkC hkkd hkkg
    simp only [List.nil_append] at oC
    rw [← oC]
    simpa [openC] using hN0
  refine ⟨C, hC, closeFresh_plain kk 0 plainN0, fun k hk hkdg => ?_⟩
  have hkB : k ∉ namesOf B := not_mem_of_frontier (vs := [.lam B, .lam C]) (v := .lam B) (by simp) hk
  have hkC : k ∉ namesOf C := not_mem_of_frontier (vs := [.lam B, .lam C]) (v := .lam C) (by simp) hk
  have hkd : k ∉ ds := fun h => not_mem_of_aboveAll hkdg (List.mem_append_left _ h)
  have hkg : k ∉ gs := fun h => not_mem_of_aboveAll hkdg (List.mem_append_right _ h)
  have oBk := toTm_open .sorted B k0 [] ds gs k lcB hkB hkd hkg
  have oCk := toTm_open .sorted C k0 [] ds gs k lcC hkC hkd hkg
  obtain ⟨Nk, hNk, -, dk⟩ := ih (oBk.trans hB) bcb
    (plain_hoSubst_inst ⟨rfl, rfl⟩ (freshAtom_lc k) 0 B plainB)
  have same : Nk = hoSubst (hoInstMap 0 (freshAtom k)) C := toTm_injective hNk (oCk.trans hC)
  rw [← same]
  exact dk

include D in
/-- **Steps are derived**: every step of a translated plain term is a derived `step` judgment to a
translated plain term. -/
theorem derive_step (entries : DerivesEntries T tt) :
    ∀ {m n : Tm}, TmStep tt m n → ∀ {ds gs : List Nat} {M : TTerm},
      toTm .sorted [] ds gs M = some m → tmBindClosed m = true → Plain M →
      ∃ N, toTm .sorted [] ds gs N = some n ∧ Plain N ∧ SDerivable T Γ (.app "step" [M, N]) := by
  intro m n step
  induction step with
  | head st =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨N, hN, plainN, d⟩ := derive_headStep D entries st hM bc plain
      have lcN := lc0_of_toTm hN
      exact ⟨N, hN, plainN, build_stepHead D.stepHead (all2 lc lcN) (all2 plain plainN) d⟩
  | @eta a f =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨A, Body, rfl, hA, hBody⟩ := toTm_eq_lam hM
      obtain ⟨F1, Z, rfl, hF1, hZ⟩ := toTm_eq_app hBody
      have hZ0 : Z = .bvar 0 := by
        rcases toTm_eq_db hZ with ⟨j, c, rfl, hj, hc⟩ | ⟨k, p, rfl, -, hc⟩
        · have c0 : c = 0 := by
            have := congrArg UNat.toNat hc
            simp only [UNat.toNat_ofNat] at this
            exact this.symm
          subst c0
          rw [lookupBVar_inj hj (show lookupBVar .tm [.tm] 0 = some 0 from rfl)]
        · have := congrArg UNat.toNat hc
          simp [countKind] at this
          omega
      subst hZ0
      obtain ⟨lcA, lcBody⟩ := lc_app2.mp lc
      have lcF1 : locallyClosed 1 F1 = true := (lc_app2.mp (lc_lam.mp lcBody)).1
      obtain ⟨plainA, plainBody⟩ := plain_app2 plain
      have plainF1 := (plain_app2 (plain_lam.mp plainBody)).1
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      have hX : toTm .sorted [] ds gs (.app "Prim" [.app "Prop" []]) =
          some (.prim (encIdx (.app "Prop" []))) := by
        simp [toTm, isGroundIdx, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf,
          namesOfList]
      have hF0 := toTm_subst_tm .sorted F1 [] ds gs (.app "Prim" [.app "Prop" []]) _ (tmShift 0 1 f) rfl
        bc.1 lcF1 rfl hX hF1
      simp only [List.length_nil, countKind, tmInst_tmShift_cancel] at hF0
      have lcF0 := lc_hoSubst_inst (U := .app "Prim" [.app "Prop" []]) rfl 0 F1 lcF1
      have lift := toTm_lift_bstack_tmOnly .sorted _ [] [.tm] ds gs f rfl lcF0 hF0
      rw [show countKind .tm ([] : List BKind) = 0 from rfl,
        show countKind .tm [BKind.tm] = 1 from rfl, List.nil_append] at lift
      have same : F1 = hoSubst (hoInstMap 0 (.app "Prim" [.app "Prop" []])) F1 := toTm_injective hF1 lift
      rw [← same] at hF0 lcF0
      exact ⟨F1, hF0, plainF1, build_stepEta D.stepEta (all2 lcA lcF0) (all2 plainA plainF1)⟩
  | @teta f =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨Body, rfl, hBody⟩ := toTm_eq_typeLam hM
      obtain ⟨F1, Z, rfl, hF1, hZ⟩ := toTm_eq_typeApp hBody
      have hZ0 : Z = .bvar 0 := by
        rcases toTp_eq_var hZ with ⟨j, c, rfl, hj, hc⟩ | ⟨k, p, rfl, -, hc⟩
        · have c0 : c = 0 := by
            have := congrArg UNat.toNat hc
            simp only [UNat.toNat_ofNat] at this
            exact this.symm
          subst c0
          rw [lookupBVar_inj hj (show lookupBVar .tp [.tp] 0 = some 0 from rfl)]
        · have := congrArg UNat.toNat hc
          simp [countKind] at this
          omega
      subst hZ0
      have lcBody := lc_app1.mp lc
      have lcF1 : locallyClosed 1 F1 = true := (lc_app2.mp (lc_lam.mp lcBody)).1
      have plainBody := plain_app1 plain
      have plainF1 := (plain_app2 (plain_lam.mp plainBody)).1
      have hX : toTp .sorted [] ds (.app "Prop" []) = some .prop := by simp [toTp]
      have hF0 := toTm_subst_tp .sorted F1 [] ds gs (.app "Prop" []) .prop (tmTShift 0 1 f) lcF1 rfl hX hF1
      simp only [List.length_nil, countKind, tmTInst_tmTShift_cancel] at hF0
      have lcF0 := lc_hoSubst_inst (U := .app "Prop" []) rfl 0 F1 lcF1
      have lift := toTm_lift_bstack_tpOnly _ [] [.tp] ds gs f rfl lcF0 hF0
      rw [show countKind .tp ([] : List BKind) = 0 from rfl,
        show countKind .tp [BKind.tp] = 1 from rfl, List.nil_append] at lift
      have same : F1 = hoSubst (hoInstMap 0 (.app "Prop" [])) F1 := toTm_injective hF1 lift
      rw [← same] at hF0 lcF0
      exact ⟨F1, hF0, plainF1, build_stepTeta D.stepTeta lcF0 plainF1⟩
  | @appFn f g x _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨F, U, rfl, hF, hU⟩ := toTm_eq_app hM
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨lcF, lcU⟩ := lc_app2.mp lc
      obtain ⟨plainF, plainU⟩ := plain_app2 plain
      obtain ⟨G, hG, plainG, d⟩ := ih hF bc.1 plainF
      have lcG := lc0_of_toTm hG
      exact ⟨.app "App" [G, U], toTm_app_iff.mpr ⟨_, _, hG, hU, rfl⟩,
        plain_mk2 (by decide) plainG plainU,
        build_stepAppFn D.stepAppFn (all3 lcF lcG lcU) (all3 plainF plainG plainU) d⟩
  | @appArg f x y _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨F, U, rfl, hF, hU⟩ := toTm_eq_app hM
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨lcF, lcU⟩ := lc_app2.mp lc
      obtain ⟨plainF, plainU⟩ := plain_app2 plain
      obtain ⟨V, hV, plainV, d⟩ := ih hU bc.2 plainU
      have lcV := lc0_of_toTm hV
      exact ⟨.app "App" [F, V], toTm_app_iff.mpr ⟨_, _, hF, hV, rfl⟩,
        plain_mk2 (by decide) plainF plainV,
        build_stepAppArg D.stepAppArg (all3 lcU lcV lcF) (all3 plainU plainV plainF) d⟩
  | @lam a b c _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨A, B, rfl, hA, hB⟩ := toTm_eq_lam hM
      obtain ⟨lcA, lcB⟩ := lc_app2.mp lc
      obtain ⟨plainA, plainB⟩ := plain_app2 plain
      obtain ⟨C, hC, plainC, derive⟩ := derive_body ih .tm hB bc plainB
      have lcC : locallyClosed 1 C = true := lc_of_toTm hC
      exact ⟨.app "Lam" [A, .lam C], toTm_lam_iff.mpr ⟨_, _, hA, hC, rfl⟩,
        plain_mk2 (by decide) plainA plainC,
        build_stepLam D.stepLam (all4 dummySlot_lc lcB lcC lcA) (all4 dummySlot_plain plainB plainC plainA)
          (bound := max (frontier [dummySlot, .lam B, .lam C, A])
            (max (frontier [.lam B, .lam C]) (aboveAll (ds ++ gs)))) (le_max_left _ _)
          (fun k hk => derive k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))⟩
  | @impL p q r _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨P, Q, rfl, hP, hQ⟩ := toTm_eq_imp hM
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨lcP, lcQ⟩ := lc_app2.mp lc
      obtain ⟨plainP, plainQ⟩ := plain_app2 plain
      obtain ⟨R, hR, plainR, d⟩ := ih hP bc.1 plainP
      have lcR := lc0_of_toTm hR
      exact ⟨.app "Imp" [R, Q], toTm_imp_iff.mpr ⟨_, _, hR, hQ, rfl⟩,
        plain_mk2 (by decide) plainR plainQ,
        build_stepImpL D.stepImpL (all3 lcP lcR lcQ) (all3 plainP plainR plainQ) d⟩
  | @impR p q r _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨P, Q, rfl, hP, hQ⟩ := toTm_eq_imp hM
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨lcP, lcQ⟩ := lc_app2.mp lc
      obtain ⟨plainP, plainQ⟩ := plain_app2 plain
      obtain ⟨R, hR, plainR, d⟩ := ih hQ bc.2 plainQ
      have lcR := lc0_of_toTm hR
      exact ⟨.app "Imp" [P, R], toTm_imp_iff.mpr ⟨_, _, hP, hR, rfl⟩,
        plain_mk2 (by decide) plainP plainR,
        build_stepImpR D.stepImpR (all3 lcQ lcR lcP) (all3 plainQ plainR plainP) d⟩
  | @all a b c _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨A, B, rfl, hA, hB⟩ := toTm_eq_all hM
      obtain ⟨lcA, lcB⟩ := lc_app2.mp lc
      obtain ⟨plainA, plainB⟩ := plain_app2 plain
      obtain ⟨C, hC, plainC, derive⟩ := derive_body ih .tm hB bc plainB
      have lcC : locallyClosed 1 C = true := lc_of_toTm hC
      exact ⟨.app "All" [A, .lam C], toTm_all_iff.mpr ⟨_, _, hA, hC, rfl⟩,
        plain_mk2 (by decide) plainA plainC,
        build_stepAll D.stepAll (all4 dummySlot_lc lcB lcC lcA) (all4 dummySlot_plain plainB plainC plainA)
          (bound := max (frontier [dummySlot, .lam B, .lam C, A])
            (max (frontier [.lam B, .lam C]) (aboveAll (ds ++ gs)))) (le_max_left _ _)
          (fun k hk => derive k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))⟩
  | @typeApp f g a _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨F, A, rfl, hF, hA⟩ := toTm_eq_typeApp hM
      obtain ⟨lcF, lcA⟩ := lc_app2.mp lc
      obtain ⟨plainF, plainA⟩ := plain_app2 plain
      obtain ⟨G, hG, plainG, d⟩ := ih hF bc plainF
      have lcG := lc0_of_toTm hG
      exact ⟨.app "TypeApp" [G, A], toTm_typeApp_iff.mpr ⟨_, _, hG, hA, rfl⟩,
        plain_mk2 (by decide) plainG plainA,
        build_stepTapp D.stepTapp (all3 lcF lcG lcA) (all3 plainF plainG plainA) d⟩
  | @typeLam b c _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨B, rfl, hB⟩ := toTm_eq_typeLam hM
      have lcB := lc_app1.mp lc
      have plainB := plain_app1 plain
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨C, hC, plainC, derive⟩ := derive_body ih .tp hB bc.2 plainB
      have lcC : locallyClosed 1 C = true := lc_of_toTm hC
      exact ⟨.app "TypeLam" [.lam C], toTm_typeLam_iff.mpr ⟨_, hC, rfl⟩,
        plain_mk1 (by decide) plainC,
        build_stepTlam D.stepTlam (all3 dummySlot_lc lcB lcC) (all3 dummySlot_plain plainB plainC)
          (bound := max (frontier [dummySlot, .lam B, .lam C])
            (max (frontier [.lam B, .lam C]) (aboveAll (ds ++ gs)))) (le_max_left _ _)
          (fun k hk => derive k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))⟩
  | @typeAll b c _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨B, rfl, hB⟩ := toTm_eq_typeAll hM
      have lcB := lc_app1.mp lc
      have plainB := plain_app1 plain
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨C, hC, plainC, derive⟩ := derive_body ih .tp hB bc.2 plainB
      have lcC : locallyClosed 1 C = true := lc_of_toTm hC
      exact ⟨.app "TypeAll" [.lam C], toTm_typeAll_iff.mpr ⟨_, hC, rfl⟩,
        plain_mk1 (by decide) plainC,
        build_stepTall D.stepTall (all3 dummySlot_lc lcB lcC) (all3 dummySlot_plain plainB plainC)
          (bound := max (frontier [dummySlot, .lam B, .lam C])
            (max (frontier [.lam B, .lam C]) (aboveAll (ds ++ gs)))) (le_max_left _ _)
          (fun k hk => derive k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))⟩

include D in
/-- **Reductions are derived.** -/
theorem derive_reduces (entries : DerivesEntries T tt) (closed : ClosedProtDefs tt) {m n : Tm}
    (red : TmReduces tt m n) :
    ∀ {ds gs : List Nat} {M : TTerm},
      toTm .sorted [] ds gs M = some m → tmBindClosed m = true → Plain M →
      ∃ N, toTm .sorted [] ds gs N = some n ∧ Plain N ∧ SDerivable T Γ (.app "reduces" [M, N]) := by
  induction red using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro ds gs M hM _ plain
      have lc := lc0_of_toTm hM
      exact ⟨M, hM, plain, build_redRefl D.redRefl lc plain⟩
  | head st _ ih =>
      intro ds gs M hM bc plain
      have lc := lc0_of_toTm hM
      obtain ⟨M1, hM1, plain1, d1⟩ := derive_step D entries st hM bc plain
      have lc1 := lc0_of_toTm hM1
      obtain ⟨bc1, -, -⟩ := tmStep_reduct closed st bc
      obtain ⟨N, hN, plainN, d2⟩ := ih hM1 bc1 plain1
      have lcN := lc0_of_toTm hN
      exact ⟨N, hN, plainN,
        build_redStep D.redStep (all3 lc lc1 lcN) (all3 plain plain1 plainN) d1 d2⟩

include D in
/-- **Conversion by the rules is derived**: two translated plain terms whose translations reduce to
one term are related by a derived `conv` judgment. -/
theorem derive_conv (entries : DerivesEntries T tt) (closed : ClosedProtDefs tt) {a b : Tm}
    (join : TmJoin tt a b) {ds gs : List Nat} {P Q : TTerm}
    (hP : toTm .sorted [] ds gs P = some a) (hQ : toTm .sorted [] ds gs Q = some b)
    (bcP : tmBindClosed a = true) (bcQ : tmBindClosed b = true) (plainP : Plain P) (plainQ : Plain Q) :
    SDerivable T Γ (.app "conv" [P, Q]) := by
  obtain ⟨c, ac, bc'⟩ := join
  obtain ⟨N1, hN1, plainN1, d1⟩ := derive_reduces D entries closed ac hP bcP plainP
  obtain ⟨N2, hN2, -, d2⟩ := derive_reduces D entries closed bc' hQ bcQ plainQ
  obtain rfl : N1 = N2 := toTm_injective hN1 hN2
  exact build_convJoin D.convJoin (all3 (lc0_of_toTm hP) (lc0_of_toTm hN1) (lc0_of_toTm hQ))
    (all3 plainP plainN1 plainQ) d1 d2

/-! ## Axiom audit -/

#print axioms build_redStep
#print axioms build_convJoin
#print axioms build_stepAppFn
#print axioms build_headBeta
#print axioms build_headUnfold
#print axioms build_stepEta
#print axioms build_stepLam
#print axioms build_stepTall
#print axioms build_whnfStep
#print axioms open_closeFresh
#print axioms closeFresh_plain
#print axioms toTp_injective
#print axioms toTm_injective
#print axioms derive_headStep
#print axioms derive_step
#print axioms derive_reduces
#print axioms derive_conv

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelCompleteness
