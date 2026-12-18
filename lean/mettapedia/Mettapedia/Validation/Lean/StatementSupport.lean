module

public import Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
public import Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding

/-!
# Withdrawal and the ordered support of a public MM0 question

The source of a question fixes the required names. Traverse the history
from latest to earliest, as in the public statement builder. A selected
block contributes its constants *and* its computation rules. This file
concerns equality of the ordered hypotheses after deletion, not logical
equivalence of proofs or admissibility of a revised history.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.StatementSupport

open Mettapedia.Languages.MM0.LeanLogic ArenaStatement WorldHypBridge List
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON

abbrev History := List AdmittedEntry

private theorem larger {ns ms : List Lean.Name} (le : ns ⊆ ms) (xs : History) :
    collectCitedDeclRev ns xs <+ collectCitedDeclRev ms xs := by
  induction xs generalizing ns ms with
  | nil => exact .slnil
  | cons e xs ih =>
    rw [collectCitedDeclRev,collectCitedDeclRev]
    have more : ns ⊆ e.depRefs ++ ms :=
      fun _ h => List.mem_append_right _ (le h)
    split
    · rename_i hit
      obtain ⟨p,hp,hn⟩ := List.any_eq_true.mp hit
      have found : e.consts.any (fun q => ms.contains q.1) = true :=
        List.any_eq_true.mpr ⟨p,hp,List.contains_iff_mem.mpr (le (List.contains_iff_mem.mp hn))⟩
      rw [ite_eq_left found]
      apply List.Sublist.cons_cons
      apply ih
      intro c hc
      exact (List.mem_append.mp hc).elim (List.mem_append_left _) (fun h => more h)
    · split
      · exact .cons _ (ih more)
      · exact ih le

private theorem subsequence (ns : List Lean.Name) {xs ys : History} (sub : xs <+ ys) :
    collectCitedDeclRev ns xs <+ collectCitedDeclRev ns ys := by
  induction sub generalizing ns with
  | slnil => exact .slnil
  | cons e h ih =>
    rw [collectCitedDeclRev]
    split
    · exact .cons _ ((ih ns).trans (larger (fun _ hw => List.mem_append_right _ hw) _))
    · exact ih ns
  | cons_cons e h ih =>
    rw [collectCitedDeclRev,collectCitedDeclRev]
    split
    · exact .cons_cons _ (ih _)
    · exact ih _

private theorem contained (ns : List Lean.Name) (xs : History) :
    collectCitedDeclRev ns xs <+ xs := by
  induction xs generalizing ns with
  | nil => exact .slnil
  | cons e xs ih =>
    rw [collectCitedDeclRev]
    split
    · exact .cons_cons _ (ih _)
    · exact .cons _ (ih _)

private theorem again (ns : List Lean.Name) (xs : History) :
    collectCitedDeclRev ns (collectCitedDeclRev ns xs) = collectCitedDeclRev ns xs := by
  induction xs generalizing ns with
  | nil => rfl
  | cons e xs ih =>
    conv => lhs; arg 2; rw [collectCitedDeclRev]
    conv => rhs; rw [collectCitedDeclRev]
    split
    · rename_i h
      rw [collectCitedDeclRev,ite_eq_left h,ih]
    · exact ih _

/-- Every selected block contributes a fact, so deleting a selected block
strictly shortens the list of hypotheses, even in a history with repeats. -/
private theorem contributes {xs : History} {ns : List Lean.Name} {e : AdmittedEntry}
    (used : e ∈ collectCitedDeclRev ns xs) : 0 < e.facts.length := by
  induction xs generalizing ns with
  | nil => cases used
  | cons b xs ih =>
    rw [collectCitedDeclRev] at used
    split at used
    · rename_i selected
      rcases List.mem_cons.mp used with rfl | later
      · obtain ⟨p,hp,_⟩ := List.any_eq_true.mp selected
        have nz := List.length_pos_of_mem hp
        simp only [AdmittedEntry.facts, List.length_append, List.length_map]
        omega
      · exact ih later
    · exact ih used

private theorem eq_of_same_facts {xs ys : History} (sub : xs <+ ys)
    (nonempty : ∀ e ∈ ys, 0 < e.facts.length)
    (size : (xs.flatMap AdmittedEntry.facts).length =
      (ys.flatMap AdmittedEntry.facts).length) : xs = ys := by
  induction sub with
  | slnil => rfl
  | cons e h ih =>
    have le := (h.flatMap AdmittedEntry.facts).length_le
    have pos := nonempty e List.mem_cons_self
    rw [List.flatMap_cons, List.length_append] at size
    omega
  | cons_cons e h ih =>
    simp only [List.flatMap_cons, List.length_append, Nat.add_right_inj] at size
    exact congrArg (e :: ·) (ih (fun b hb => nonempty b (List.mem_cons_of_mem _ hb)) size)

def selected (ns : List Lean.Name) (hist : History) : History :=
  (collectCitedDeclRev ns hist.reverse).reverse

def hypotheses (ns : List Lean.Name) (hist : History) :=
  (selected ns hist).flatMap AdmittedEntry.facts

theorem selected_le (ns : List Lean.Name) (hist : History) : selected ns hist <+ hist := by
  simpa only [selected,List.reverse_reverse] using (contained ns hist.reverse).reverse

theorem selected_mono (ns : List Lean.Name) {xs ys : History} (sub : xs <+ ys) :
    selected ns xs <+ selected ns ys := (subsequence ns sub.reverse).reverse

theorem selected_idem (ns : List Lean.Name) (hist : History) :
    selected ns (selected ns hist) = selected ns hist := by
  simp only [selected,List.reverse_reverse,again]

/-- Among arbitrary deletions, including a single occurrence of a
repeated entry, the selected ordered sublist is the least one preserving
the entire public hypothesis list. -/
theorem least (ns : List Lean.Name) {xs hist : History} (sub : xs <+ hist) :
    hypotheses ns xs = hypotheses ns hist ↔ selected ns hist <+ xs := by
  have within := selected_mono ns sub
  constructor
  · intro facts
    have same := eq_of_same_facts within
      (fun _ h => contributes (List.mem_reverse.mp h)) (congrArg List.length facts)
    rw [← same]
    exact selected_le ns xs
  · intro included
    have back := selected_mono ns included
    rw [selected_idem] at back
    have same := within.eq_of_length (Nat.le_antisymm within.length_le back.length_le)
    exact congrArg (List.flatMap AdmittedEntry.facts) same

theorem hypotheses_iff (keep : AdmittedEntry → Bool) (ns : List Lean.Name)
    (hist : History) :
    hypotheses ns (hist.filter keep) = hypotheses ns hist ↔
      ∀ e ∈ selected ns hist, keep e = true := by
  rw [least ns List.filter_sublist]
  constructor
  · intro sub e used
    exact (List.mem_filter.mp (sub.subset used)).2
  · intro all
    exact List.sublist_filter_iff.mpr ⟨_,selected_le ns hist,(List.filter_eq_self.mpr all).symm⟩

open Mettapedia.Languages.MM0.Kernel Mettapedia.Languages.MM0.Formats.MMB
open ProofEncoding

/-- Private lemmas can intervene, but a given post-library stream can
realize at most one ordered list of public claims. -/
theorem post_unique {allowed : Array Bool} {terms : List TermEntry} {entries : List ThmEntry}
    {src : List Decode.DecodedStatement} {xs ys : List TheoremDecl}
    (a : matchesPostLibrary allowed terms entries src xs = true)
    (b : matchesPostLibrary allowed terms entries src ys = true) : xs = ys := by
  induction entries generalizing allowed src xs ys with
  | nil =>
    cases src <;> cases xs <;> cases ys <;> simp_all [matchesPostLibrary]
  | cons e es ih =>
    cases src with
    | nil => simp [matchesPostLibrary] at a
    | cons h t =>
      unfold matchesPostLibrary at a b
      split at a <;> try contradiction
      rename_i kind
      rw [ite_eq_right kind] at b
      split at a <;> try contradiction
      rename_i valid
      rw [ite_eq_right valid] at b
      split at a
      · rename_i localLemma
        rw [ite_eq_left localLemma] at b
        simp only [Bool.and_eq_true] at a b
        exact ih a.2 b.2
      · rename_i pub
        rw [ite_eq_right pub] at b
        cases xs <;> cases ys <;> simp only [Bool.and_eq_true,beq_iff_eq] at a b
        all_goals first | contradiction |
          exact congr (congrArg List.cons (Option.some.inj (a.1.symm.trans b.1))) (ih a.2 b.2)

theorem file_unique {theory : Theory} {base : Nat} {bytes : ByteArray}
    {xs ys : List TheoremDecl} {u v : Tables × List Decode.DecodedStatement}
    (a : readExport? theory base bytes xs = some u)
    (b : readExport? theory base bytes ys = some v) : xs = ys := by
  unfold readExport? at a b
  obtain ⟨⟨t,src⟩,decoded,left⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨⟨t',src'⟩,decoded',right⟩ := Option.bind_eq_some_iff.mp b
  cases Option.some.inj (decoded.symm.trans decoded')
  dsimp only at left right
  split at left <;> try contradiction
  split at right <;> try contradiction
  rename_i h₁ h₂
  simp only [verifyExport,Bool.and_eq_true] at h₁ h₂
  exact post_unique h₁.1.2 h₂.1.2

abbrev Context := List (Lean.Name × Lean4Lean.VConstant)

def closed (env : Context) := ∀ p ∈ env, p.2.type.ClosedN 0

private theorem cited_injective {a b : Context}
    (ca : closed a) (cb : closed b)
    (same : a.map (fun p => worldHas p.1 p.2) = b.map (fun p => worldHas p.1 p.2)) :
    a = b := by
  induction a generalizing b with
  | nil => simpa using same.symm
  | cons x xs ih =>
    cases b with
    | nil => cases same
    | cons y ys =>
      obtain ⟨eq,tail⟩ := List.cons.inj same
      obtain ⟨name,info⟩ := worldHas_injective (ca _ List.mem_cons_self)
        (cb _ List.mem_cons_self) eq
      exact congr (congrArg List.cons (Prod.ext name info))
        (ih (fun _ h => ca _ (List.mem_cons_of_mem _ h))
          (fun _ h => cb _ (List.mem_cons_of_mem _ h)) tail)

/-- A declaration's visible data in the theorem-only presentation. The
declaration name enters the context for later rows, not its own row. -/
def observation (env : Context) (d : ArenaTheorem) :=
  (d.levelParams.length, d.value, d.type, citedTypeAdmitted env d, citedAdmitted env d)

def observations (env : Context) : List ArenaTheorem →
    List (Nat × Lean4Lean.VExpr × Lean4Lean.VExpr × Context × Context)
  | [] => []
  | d :: ds => observation env d ::
      observations (env ++ [(d.name,d.constantInfo)]) ds

private theorem step_iff {e f : Context} (he : closed e) (hf : closed f)
    {d d' : ArenaTheorem} {s s' : PublicStatement}
    (l : mkPublicStatement e d = .ok s) (r : mkPublicStatement f d' = .ok s') :
    publicTheoremDecls [s] = publicTheoremDecls [s'] ↔ observation e d = observation f d' := by
  unfold mkPublicStatement at l r
  split at l <;> cases l
  split at r <;> cases r
  simp only [publicTheoremDecls, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons.injEq, TheoremDecl.mk.injEq, observation, Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨⟨_,types,_⟩,_,facts,concl⟩
    obtain ⟨n,value,ty⟩ := statementConclusion_injective concl
    exact ⟨n,value,ty,
      cited_injective (fun _ h => he _ (citedTypeAdmitted_mem h))
        (fun _ h => hf _ (citedTypeAdmitted_mem h)) types,
      cited_injective (fun _ h => he _ (citedAdmitted_mem h))
        (fun _ h => hf _ (citedAdmitted_mem h)) facts⟩
  · rintro ⟨n,value,ty,types,facts⟩
    rw [types,facts]
    simp [statementBound, statementFormationBound, statementFormation, statementConclusion,
      n,value,ty]

private theorem unfold_cons {env : Context} {seen : List String} {d : ArenaTheorem}
    {ds : List ArenaTheorem} {ss : List PublicStatement}
    (built : buildStatementsAux env seen (d :: ds) = .ok ss) :
    ∃ row tail, ss = row :: tail ∧ mkPublicStatement env d = .ok row ∧
      buildStatementsAux (env ++ [(d.name,d.constantInfo)])
        (row.formationLabel :: row.label :: seen) ds = .ok tail := by
  rw [buildStatementsAux] at built
  split at built <;> try contradiction
  rename_i row formed
  split at built <;> try contradiction
  split at built <;> try contradiction
  rename_i tail rest
  cases built
  exact ⟨row,tail,rfl,formed,rest⟩

private theorem next_closed {e : Context} (he : closed e) (d : ArenaTheorem) :
    closed (e ++ [(d.name,d.constantInfo)]) := by
  intro p h
  rcases List.mem_append.mp h with old | new
  · exact he _ old
  · rw [List.mem_singleton.mp new]
    exact d.typeClosed

/-- No common prefix is assumed. The independently selected type and
value dependencies are recovered in order from the binary obligations. -/
theorem history_iff {e f : Context} (he : closed e) (hf : closed f)
    {xs ys : List ArenaTheorem} {ls rs : List String} {ss ts : List PublicStatement}
    (left : buildStatementsAux e ls xs = .ok ss)
    (right : buildStatementsAux f rs ys = .ok ts) :
    publicTheoremDecls ss = publicTheoremDecls ts ↔ observations e xs = observations f ys := by
  induction xs generalizing ys e f ls rs ss ts with
  | nil =>
    cases left
    cases ys with
    | nil => cases right; simp [observations]
    | cons d ds =>
      obtain ⟨s,t,rfl,_⟩ := unfold_cons right
      simp [publicTheoremDecls, observations]
  | cons d ds ih =>
    obtain ⟨s,t,rfl,l,ls'⟩ := unfold_cons left
    cases ys with
    | nil => cases right; simp [publicTheoremDecls, observations]
    | cons a rest =>
      obtain ⟨u,v,rfl,r,rs'⟩ := unfold_cons right
      rw [observations,observations,List.cons.injEq,← step_iff he hf l r,
          ← ih (next_closed he d) (next_closed hf a) ls' rs']
      simp only [publicTheoremDecls,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.cons_append,List.nil_append,List.cons.injEq,and_true,and_assoc]

/-- A fixed accepted file can be reused exactly on the same sequence of
observations. The hypotheses fix the theory and the library boundary. -/
theorem replay_history_iff {theory : Theory} {base : Nat} {bytes : ByteArray}
    {xs ys : List ArenaTheorem} {ss ts : List PublicStatement}
    (a : buildStatements xs = .ok ss) (b : buildStatements ys = .ok ts)
    {r : Tables × List Decode.DecodedStatement}
    (ok : readExport? theory base bytes (publicTheoremDecls ss) = some r) :
    (∃ u, readExport? theory base bytes (publicTheoremDecls ts) = some u) ↔
      observations [] xs = observations [] ys := by
  have empty : closed [] := fun _ h => by cases h
  rw [← history_iff empty empty (ls := []) (rs := []) a b]
  exact ⟨fun ⟨_,h⟩ => file_unique ok h, fun h => ⟨r,h ▸ ok⟩⟩

private theorem last_observation (e : Context) (xs : List ArenaTheorem) (d d' : ArenaTheorem) :
    observations e (xs ++ [d]) = observations e (xs ++ [d']) ↔
      d.levelParams.length = d'.levelParams.length ∧ d.value = d'.value ∧ d.type = d'.type := by
  induction xs generalizing e with
  | nil =>
    simp only [List.nil_append,observations,List.cons.injEq,and_true,observation,Prod.mk.injEq]
    constructor
    · exact fun ⟨n,v,t,_⟩ => ⟨n,v,t⟩
    · rintro ⟨n,v,t⟩
      exact ⟨n,v,t,by simp [citedTypeAdmitted,t],by simp [citedAdmitted,v,t]⟩
  | cons a xs ih =>
    simp only [List.cons_append,observations,List.cons.injEq,true_and,ih]

/-- Exact cross-replay criterion for a changed final theorem, with a
fixed reader, library and accepted proof. Both source lists must form
valid public statements; nothing asserts completeness of proof search. -/
theorem replay_final_iff {theory : Theory} {base : Nat} {bytes : ByteArray}
    {earlier : List ArenaTheorem} {d d' : ArenaTheorem} {ss ss' : List PublicStatement}
    (a : buildStatements (earlier ++ [d]) = .ok ss)
    (b : buildStatements (earlier ++ [d']) = .ok ss')
    {r : Tables × List Decode.DecodedStatement}
    (ok : readExport? theory base bytes (publicTheoremDecls ss) = some r) :
    (∃ u, readExport? theory base bytes (publicTheoremDecls ss') = some u) ↔
      d.levelParams.length = d'.levelParams.length ∧ d.value = d'.value ∧ d.type = d'.type := by
  rw [replay_history_iff a b ok,last_observation]

namespace Controls

def echoProof (name : Lean.Name) : ArenaTheorem where
  name := name
  levelParams := []
  type := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
  value := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
  typeClosed := by simp [Lean4Lean.VExpr.ClosedN]
  valueClosed := by simp [Lean4Lean.VExpr.ClosedN]

def byRef (name dependency : Lean.Name) : ArenaTheorem :=
  { name := name, levelParams := [], type := (echoProof name).type,
    typeClosed := (echoProof name).typeClosed, value := .const dependency [],
    valueClosed := by simp [Lean4Lean.VExpr.ClosedN] }

/-- A fresh final label can change the name in an answer without
changing the two claim conclusions. An inlined proof has the very
same type, but no longer asks for the same value judgment. -/
theorem citation :
    let d := byRef `second `first
    let renamed := byRef `third `first
    let inlineProof := echoProof `second
    d.name ≠ renamed.name ∧
    statementConclusion d = statementConclusion renamed ∧
    statementFormation d = statementFormation inlineProof ∧
    statementConclusion d ≠ statementConclusion inlineProof ∧
    statementConclusion d ≠ statementConclusion (byRef `second `changed) := by
  refine ⟨?_,rfl,rfl,?_,?_⟩
  · intro h
    have e : "second" = "third" := (Lean.Name.str.inj h).2
    contradiction
  · intro eq
    cases (statementConclusion_injective eq).2.1
  · intro eq
    have wrong := (statementConclusion_injective eq).2.1
    have e : "first" = "changed" := (Lean.Name.str.inj (Lean4Lean.VExpr.const.inj wrong).1).2
    contradiction

def initial : AdmittedEntry := ⟨[(`initial,(echoProof `initial).constantInfo)],[]⟩
def link : AdmittedEntry :=
  ⟨[(`family,⟨0,.const `initial []⟩),(`build,⟨0,.const `family []⟩)],[]⟩
def unused : AdmittedEntry := ⟨[(`unused,(echoProof `unused).constantInfo)],[]⟩

/-- The selected constructor brings both members of its own block
and the earlier type cited only by its sibling. -/
theorem sibling :
    let hist := [initial,unused,link]
    selected [`build] hist = [initial,link] ∧
    hypotheses [`build] [initial,link] = hypotheses [`build] hist ∧
    hypotheses [`build] [unused,link] ≠ hypotheses [`build] hist := by
  simp [selected,hypotheses,initial,link,unused,echoProof,ArenaTheorem.constantInfo,
    collectCitedDeclRev,AdmittedEntry.depRefs,constRefs, AdmittedEntry.facts,
    Lean.Name.str.injEq]

end Controls

end Mettapedia.Validation.Lean.StatementSupport
