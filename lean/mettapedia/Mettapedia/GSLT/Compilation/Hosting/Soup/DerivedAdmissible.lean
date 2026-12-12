module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.BagLaws
public import Mettapedia.GSLT.Compilation.Hosting.Soup.FirstOrder
public import Mettapedia.GSLT.Compilation.Hosting.Soup.SpecializationLaws

/-!
# Accepted and derived: admissible, hence hosted

Over a lexicon of a first-order signature (`FirstOrder`: every argument binds nothing) whose formers have distinct
names, with no dropped quote, and whose sorts all have closed terms, **every presentation the recognizer accepts
derives to an admissible presentation** (`derive_admissible`), so the soup compiler hosts its soup semantics
(`derive_hosts`).

* **Taken members** (`readFrom_takes`): a taken member is read as a former applied to arguments or as a bare unknown
  of the soup sort. The former is not the bag or the unit: the recognizer refuses such a member
  (`recognize_takes`, `Refusal.takesNonMember`), and formers have distinct names. The derivation specializes every
  bare unknown at the formers of members (`memberHeads`), so every taken member of the derived presentation is
  headed (`specializeAll_headed`).
* **Made members** (`readFrom_bound`): an unknown a made member mentions is found in the frame, which holds the
  unknowns where they first stand in the taken members; in a first-order signature that position is rigid. So the
  reaction as read is determined (`Presentation.determines_of_rigid`), and so is each of its specializations
  (`Presentation.determines_of_instance`).
* **The same soup semantics** (`soupSource_specializations`, `derive_soupSource`): when every member is headed by a
  former of the list, the specializations react on soups exactly as the reactions read.
* **A bare taken unknown is never admissible** (`Presentation.not_admissible_of_bare`): an instance at the unit takes
  no member.
* The term signature of a first-order presentation meets every condition (`termLexicon_admissible`); prefix CCS
  over it is admissible through the theorem (`ccsPrefixTerm_admissible`). The examples with a rule that takes a bare
  unknown are in `PrefixCCSAdmissible`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Reflection (ReflectionProfile)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)

variable {S : Signature}

/-! ## Lists computed in a monad -/

/-- What a list computed in `Option` holds. -/
theorem option_mapM_some {α β : Type} (f : α → Option β) : ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
    (∀ b ∈ l', ∃ a ∈ l, f a = some b) ∧ (∀ a ∈ l, ∃ b ∈ l', f a = some b)
  | [], l', h => by
      simp only [List.mapM_nil] at h
      cases h
      exact ⟨fun _ inside => absurd inside List.not_mem_nil, fun _ inside => absurd inside List.not_mem_nil⟩
  | a :: l, l', h => by
      rw [List.mapM_cons] at h
      cases hf : f a with
      | none => simp [hf] at h
      | some b =>
          cases hl : l.mapM f with
          | none => simp [hf, hl] at h
          | some bs =>
              simp only [hf, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
              subst h
              obtain ⟨back, forth⟩ := option_mapM_some f hl
              refine ⟨fun c inside => ?_, fun c inside => ?_⟩
              · rcases List.mem_cons.mp inside with rfl | inside
                · exact ⟨a, List.mem_cons_self, hf⟩
                · obtain ⟨d, member, image⟩ := back c inside
                  exact ⟨d, List.mem_cons_of_mem _ member, image⟩
              · rcases List.mem_cons.mp inside with rfl | inside
                · exact ⟨b, List.mem_cons_self, hf⟩
                · obtain ⟨d, member, image⟩ := forth c inside
                  exact ⟨d, List.mem_cons_of_mem _ member, image⟩

/-- What a list computed in `Except` holds comes from the list. -/
theorem except_mapM_ok {ε α β : Type} (f : α → Except ε β) : ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' →
    ∀ b ∈ l', ∃ a ∈ l, f a = .ok b
  | [], l', h, b, inside => by
      simp only [List.mapM_nil] at h
      cases h
      exact absurd inside List.not_mem_nil
  | a :: l, l', h, b, inside => by
      rw [List.mapM_cons] at h
      cases hf : f a with
      | error e => simp [hf] at h; cases h
      | ok c =>
          cases hl : l.mapM f with
          | error e => simp [hf, hl] at h; cases h
          | ok cs =>
              simp only [hf, hl] at h
              cases h
              rcases List.mem_cons.mp inside with rfl | inside
              · exact ⟨a, List.mem_cons_self, hf⟩
              · obtain ⟨d, member, image⟩ := except_mapM_ok f hl b inside
                exact ⟨d, List.mem_cons_of_mem _ member, image⟩

/-! ## What the recognizer checks of taken members -/

/-- Every check of a list that passes passes. -/
theorem firstError_ok : ∀ {l : List (Except Refusal Unit)}, firstError l = .ok () → ∀ e ∈ l, e = .ok ()
  | [], _, _, inside => absurd inside List.not_mem_nil
  | .error _ :: _, h, _, _ => by simp [firstError] at h
  | .ok () :: rest, h, e, inside => by
      rcases List.mem_cons.mp inside with rfl | inside
      · rfl
      · exact firstError_ok (l := rest) h e inside

theorem memberOccurrences_takes {L : LanguageDef} {soupSort bag unit rule : String} {take : List Pattern}
    {occurrences : List Occurrence} (h : memberOccurrences L soupSort bag unit rule take = .ok occurrences) :
    firstError (take.map (takenHead bag unit rule)) = .ok () := by
  unfold memberOccurrences at h
  split at h
  · cases h
  · assumption

theorem reactionOf_takes {L : LanguageDef} {soupSort bag unit : String} {congruent : Bool} {r : RewriteRule}
    {read : ReactionShape × List Occurrence} (h : reactionOf L soupSort bag unit congruent r = .ok (some read)) :
    ∀ p ∈ read.1.take, takenHead bag unit read.1.rule p = .ok () := by
  unfold reactionOf at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i occurrences found
        split at h
        · cases h
        · cases h
          intro p inside
          exact firstError_ok (memberOccurrences_takes found) _ (List.mem_map_of_mem inside)

/-- **No taken member of an accepted presentation is headed by the bag or its unit.** -/
theorem recognize_takes {L : LanguageDef} {shape : Shape} (accepted : recognize L = .ok shape) :
    ∀ x ∈ shape.reactions, ∀ p ∈ x.take, takenHead shape.bag shape.unit x.rule p = .ok () := by
  unfold recognize at accepted
  split at accepted
  · cases accepted
  · rename_i soupSort bag unit _
    dsimp only at accepted
    split at accepted
    · cases accepted
    · rename_i read readEq
      split at accepted
      · cases accepted
      · split at accepted
        · cases accepted
        · cases accepted
          intro x inside p taken
          simp only [List.mem_map, List.mem_filterMap, id] at inside
          obtain ⟨⟨x', occurrences⟩, ⟨y, member, rfl⟩, rfl⟩ := inside
          obtain ⟨r, -, hr⟩ := except_mapM_ok _ readEq _ member
          exact reactionOf_takes hr p taken
  · cases accepted

/-! ## Typed members -/

section Typing

variable {V : Type} (D : V → MetaArity S)

/-- A term and its move to an equal context and sort have the same reading. -/
theorem termCongr {Γ Γ' : Ctx S} {s s' : S.Srt} (hΓ : Γ = Γ') (hs : s = s') {e : Term (signature S D) Γ s}
    {e' : Term (signature S D) Γ' s'} (he : HEq e e') {β : Type}
    (f : {Γ : Ctx S} → {s : S.Srt} → Term (signature S D) Γ s → β) : f e = f e' := by
  subst hΓ hs
  cases he
  rfl

theorem mentionedArgs_selfArgs_nil (ps : Ctx S) (empty : ps = []) :
    mentionedArgs (selfArgs (T := signature S D) ps) = [] := by
  subst empty
  rfl

variable [DecidableEq S.Srt]

theorem retype_some {Γ Δ : Ctx S} {s t : S.Srt} {e : Term (signature S D) Γ s} {e' : Term (signature S D) Δ t}
    (h : retype D e = some e') : Γ = Δ ∧ s = t ∧ HEq e e' := by
  unfold retype at h
  split at h
  · split at h
    · rename_i hΓ hs
      subst hΓ hs
      cases h
      exact ⟨rfl, rfl, (cast_heq _ _).symm⟩
    · cases h
  · cases h

variable (index : String → Option V)

mutual
/-- **In a first-order signature an unknown is rigid where it stands in a typed member.** -/
theorem rigid_of_sites (firstOrder : ∀ (s : S.Srt) (o : S.Op s), ∀ a ∈ S.arity o, a.1 = []) :
    ∀ (s : S.Srt) (r : Raw S) (t : Term (signature S D) [] s),
    typed D index [] s r = some t → ∀ y ∈ sites [] s r, ∀ i, index y.1 = some i → i ∈ rigidUnknowns t
  | s, .unknown x [], t, h, y, inside, i, found => by
      simp only [sites, List.mem_singleton] at inside
      subst inside
      simp only [typed, found] at h
      obtain ⟨hΓ, hs, he⟩ := retype_some D h
      rw [← termCongr D hΓ hs he rigidUnknowns]
      show i ∈ (if (D i).1.isEmpty && (D i).1.isEmpty then [i] else [])
      simp [hΓ]
  | _, .unknown _ (_ :: _), _, _, y, inside, _, _ => by simp [sites] at inside
  | s, .former s' o args, t, h, y, inside, i, found => by
      simp only [sites] at inside
      simp only [typed] at h
      split at h
      · rename_i args' typedArgsEq
        obtain ⟨-, hs, he⟩ := retype_some D h
        subst hs
        cases he
        exact rigidArgs_of_sites firstOrder (S.arity o) args args' typedArgsEq (firstOrder _ o) y inside i found
      · cases h
  | _, .abstraction _, _, _, y, inside, _, _ => by simp [sites] at inside

theorem rigidArgs_of_sites (firstOrder : ∀ (s : S.Srt) (o : S.Op s), ∀ a ∈ S.arity o, a.1 = []) :
    ∀ (as : List (List S.Srt × S.Srt)) (rs : List (Raw S))
    (args : Args (signature S D) as []), typedArgs D index [] as rs = some args → (∀ a ∈ as, a.1 = []) →
      ∀ y ∈ argSites [] as rs, ∀ i, index y.1 = some i → i ∈ rigidUnknownsArgs args
  | [], rs, _, _, _, y, inside, _, _ => by cases rs <;> simp [argSites] at inside
  | ([], _) :: _, [], _, h, _, _, _, _, _ => by simp [typedArgs] at h
  | ([], s) :: as, r :: rs, args, h, flat, y, inside, i, found => by
      simp only [typedArgs] at h
      split at h
      · rename_i head tail headEq tailEq
        cases h
        simp only [argSites, List.mem_append] at inside
        simp only [rigidUnknownsArgs, List.mem_append]
        rcases inside with inside | inside
        · exact .inl (rigid_of_sites firstOrder s r head headEq y inside i found)
        · exact .inr (rigidArgs_of_sites firstOrder as rs tail tailEq (fun a member => flat a (List.mem_cons_of_mem _ member))
            y inside i found)
      · cases h
  | (_ :: _, _) :: _, _, _, _, flat, _, _, _, _ => absurd (flat _ List.mem_cons_self) (List.cons_ne_nil _ _)
end

mutual
/-- **Every unknown a typed member mentions is the index of a name.** -/
theorem mentioned_indexed (firstOrder : ∀ (s : S.Srt) (o : S.Op s), ∀ a ∈ S.arity o, a.1 = []) :
    ∀ (s : S.Srt) (r : Raw S) (t : Term (signature S D) [] s),
    typed D index [] s r = some t → ∀ i ∈ mentioned t, ∃ x, index x = some i
  | s, .unknown x [], t, h, i, inside => by
      simp only [typed] at h
      split at h
      · rename_i j found
        obtain ⟨hΓ, hs, he⟩ := retype_some D h
        rw [← termCongr D hΓ hs he mentioned] at inside
        have only : mentioned (generator D j) = [j] := by
          show j :: mentionedArgs (selfArgs (T := signature S D) (D j).1) = [j]
          rw [mentionedArgs_selfArgs_nil D _ hΓ]
        rw [only, List.mem_singleton] at inside
        exact ⟨x, inside ▸ found⟩
      · cases h
  | s, .unknown x (a :: as), t, h, i, inside => by
      simp only [typed] at h
      split at h
      · rename_i j found
        split at h
        · rename_i args argsEq
          obtain ⟨-, hs, he⟩ := retype_some D h
          rw [← termCongr D rfl hs he mentioned] at inside
          simp only [mentioned, List.mem_cons] at inside
          rcases inside with rfl | inside
          · exact ⟨x, found⟩
          · exact mentionedArgs_indexed firstOrder _ (a :: as) args argsEq
              (fun b member => by obtain ⟨_, -, rfl⟩ := List.mem_map.mp member; rfl) i inside
        · cases h
      · cases h
  | s, .former s' o args, t, h, i, inside => by
      simp only [typed] at h
      split at h
      · rename_i args' typedArgsEq
        obtain ⟨-, hs, he⟩ := retype_some D h
        subst hs
        cases he
        simp only [mentioned] at inside
        exact mentionedArgs_indexed firstOrder (S.arity o) args args' typedArgsEq (firstOrder _ o) i inside
      · cases h
  | _, .abstraction _, _, h, _, _ => by simp [typed] at h

theorem mentionedArgs_indexed (firstOrder : ∀ (s : S.Srt) (o : S.Op s), ∀ a ∈ S.arity o, a.1 = []) :
    ∀ (as : List (List S.Srt × S.Srt)) (rs : List (Raw S))
    (args : Args (signature S D) as []), typedArgs D index [] as rs = some args → (∀ a ∈ as, a.1 = []) →
      ∀ i ∈ mentionedArgs args, ∃ x, index x = some i
  | [], [], args, h, _, i, inside => by
      simp only [typedArgs] at h
      cases h
      simp [mentionedArgs] at inside
  | [], _ :: _, _, h, _, _, _ => by simp [typedArgs] at h
  | ([], _) :: _, [], _, h, _, _, _ => by simp [typedArgs] at h
  | ([], s) :: as, r :: rs, args, h, flat, i, inside => by
      simp only [typedArgs] at h
      split at h
      · rename_i head tail headEq tailEq
        cases h
        simp only [mentionedArgs, List.mem_append] at inside
        rcases inside with inside | inside
        · exact mentioned_indexed firstOrder s r head headEq i inside
        · exact mentionedArgs_indexed firstOrder as rs tail tailEq (fun a member => flat a (List.mem_cons_of_mem _ member)) i
            inside
      · cases h
  | (_ :: _, _) :: _, _, _, _, flat, _, _ => absurd (flat _ List.mem_cons_self) (List.cons_ne_nil _ _)
end

end Typing

/-! ## Frames -/

/-- **Every unknown of a frame stands at a site of a taken member.** -/
theorem mem_frameOf {proc : S.Srt} {take : List (Raw S)} {y : String × MetaArity S} (inside : y ∈ frameOf proc take) :
    ∃ r ∈ take, y ∈ sites [] proc r := by
  unfold frameOf at inside
  have keep : ∀ (l seen : List (String × MetaArity S)),
      y ∈ l.foldl (fun seen site => if seen.any (·.1 == site.1) then seen else seen ++ [site]) seen →
        y ∈ seen ∨ y ∈ l := by
    intro l
    induction l with
    | nil => exact fun seen h => .inl h
    | cons a l ih =>
        intro seen h
        rw [List.foldl_cons] at h
        rcases ih _ h with h | h
        · split at h
          · exact .inl h
          · rcases List.mem_append.mp h with h | h
            · exact .inl h
            · exact .inr (List.mem_singleton.mp h ▸ List.mem_cons_self)
        · exact .inr (List.mem_cons_of_mem _ h)
  rcases keep _ [] inside with h | h
  · exact absurd h List.not_mem_nil
  · exact List.mem_flatMap.mp h

/-- The unknown `indexIn` finds has the name looked for. -/
theorem indexIn_name {l : List (String × MetaArity S)} {x : String} {i : Fin l.length} (found : indexIn l x = some i) :
    (l.get i).1 = x := by
  unfold indexIn at found
  simpa using List.find?_some found

/-! ## What the derivation reads -/

section Reading

variable [DecidableEq S.Srt] (X : Lexicon S)

/-- **Every unknown of a made member is rigid in a taken member**, in a first-order signature. -/
theorem readFrom_bound (firstOrder : ∀ (s : S.Srt) (o : S.Op s), ∀ a ∈ S.arity o, a.1 = [])
    {twins : List TwinPair} {reflective : Bool} {proc : S.Srt} {x : ReactionShape} {r : ReadReaction S proc}
    (read : readFrom X twins reflective proc x = some r) :
    ∀ u ∈ r.make, ∀ i ∈ mentioned u, ∃ t ∈ r.take, i ∈ rigidUnknowns t := by
  unfold readFrom at read
  split at read
  · rename_i take make takeEq makeEq
    dsimp only at read
    split at read
    · rename_i take' make' typedTake typedMake
      cases read
      intro u inside i mentionedIn
      obtain ⟨m, -, typedM⟩ := (option_mapM_some _ typedMake).1 u inside
      obtain ⟨x, found⟩ := mentioned_indexed _ _ firstOrder _ _ _ typedM i mentionedIn
      obtain ⟨raw, rawIn, site⟩ := mem_frameOf (List.get_mem _ i)
      obtain ⟨t, tIn, typedT⟩ := (option_mapM_some _ typedTake).2 raw rawIn
      refine ⟨t, tIn, rigid_of_sites _ _ firstOrder _ _ _ typedT _ site i ?_⟩
      rw [indexIn_name found]
      exact found
    · cases read
  · cases read

/-- **A taken member is read as a bare unknown of the soup sort or as a former applied to arguments**, when the
lexicon has no dropped quote. -/
theorem typed_take_cases (noDrop : X.dropQuote = none) {twins : List TwinPair} {reflective : Bool} {p : Pattern}
    {r : Raw S} (raw : toRaw X twins reflective p = some r) {V : Type} {D : V → MetaArity S}
    {index : String → Option V} {proc : S.Srt} {t : Term (signature S D) [] proc}
    (typedT : typed D index [] proc r = some t) :
    (∃ i, bareOf t = some i ∧ D i = ([], proc)) ∨
      ∃ c args o args', p = .apply c args ∧ X.former c = some ⟨proc, o⟩ ∧
        t = Term.op (S := signature S D) (.inl o) args' := by
  cases p with
  | fvar x =>
      simp only [toRaw, Option.some.injEq] at raw
      subst raw
      simp only [typed] at typedT
      split at typedT
      · rename_i i _
        obtain ⟨hΓ, hs, he⟩ := retype_some D typedT
        exact .inl ⟨i, (termCongr D hΓ hs he bareOf).symm, Prod.ext hΓ hs⟩
      · cases typedT
  | apply c args =>
      simp only [toRaw] at raw
      split at raw
      · exfalso
        rename_i pair _
        unfold dropped at raw
        split at raw
        · split at raw
          · rw [noDrop] at raw
            simp at raw
          · cases raw
        · cases raw
      · split at raw
        · rename_i s o former
          obtain ⟨rs, -, rfl⟩ := Option.map_eq_some_iff.mp raw
          simp only [typed] at typedT
          split at typedT
          · rename_i args' _
            obtain ⟨-, hs, he⟩ := retype_some D typedT
            subst hs
            cases he
            exact .inr ⟨c, args, o, args', rfl, former, rfl⟩
          · cases typedT
        · cases raw
  | lambda _ body =>
      simp only [toRaw] at raw
      obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp raw
      simp [typed] at typedT
  | subst q arg =>
      cases q with
      | fvar x =>
          simp only [toRaw] at raw
          unfold substituted at raw
          split at raw
          · split at raw
            · rename_i hdrop _
              rw [noDrop] at hdrop
              cases hdrop
            · cases raw
          · cases raw
      | _ => simp [toRaw] at raw
  | _ => simp [toRaw] at raw

/-- The bag and the unit of the derived bag former are the lexicon's formers of the presentation's bag and unit. -/
theorem formerFrom_formers {shape : Shape} {B : BagFormer S} (h : formerFrom X shape = some B) :
    X.former shape.bag = some ⟨B.proc, B.bag⟩ ∧ X.former shape.unit = some ⟨B.proc, B.unit⟩ := by
  unfold formerFrom at h
  split at h
  · rename_i proc sb bag su unit _ bagEq unitEq
    split at h
    · rename_i hb
      split at h
      · rename_i hu
        dsimp only at h
        split at h
        · split at h
          · split at h
            · split at h
              · cases h
                subst hb hu
                exact ⟨bagEq, unitEq⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

variable (injective : ∀ c c' v, X.former c = some v → X.former c' = some v → c = c')

include injective in
/-- **No former of a member is the bag or the unit.** -/
theorem memberHeads_ne {L : LanguageDef} {shape : Shape} {B : BagFormer S} (former : formerFrom X shape = some B) :
    ∀ o ∈ memberHeads X L shape B.proc, o ≠ B.bag ∧ o ≠ B.unit := by
  intro o inside
  obtain ⟨bagFormer, unitFormer⟩ := formerFrom_formers X former
  simp only [memberHeads, List.mem_filterMap] at inside
  obtain ⟨g, -, hg⟩ := inside
  split at hg
  · cases hg
  · rename_i labels
    split at hg
    · rename_i s o₀ found
      split at hg
      · rename_i hs
        cases hg
        subst hs
        refine ⟨fun same => ?_, fun same => ?_⟩
        · subst same
          have := injective _ _ _ found bagFormer
          simp [this] at labels
        · subst same
          have := injective _ _ _ found unitFormer
          simp [this] at labels
      · cases hg
    · cases hg

include injective in
/-- **Every taken member is read headed or as a bare unknown of the soup sort**, when the recognizer passed it. -/
theorem readFrom_takes (noDrop : X.dropQuote = none) {twins : List TwinPair} {reflective : Bool} {B : BagFormer S}
    {shape : Shape} (former : formerFrom X shape = some B) {x : ReactionShape}
    (checked : ∀ p ∈ x.take, takenHead shape.bag shape.unit x.rule p = .ok ()) {r : ReadReaction S B.proc}
    (read : readFrom X twins reflective B.proc x = some r) :
    ∀ t ∈ r.take, B.Headed t ∨ ∃ i, bareOf t = some i ∧ r.arity i = ([], B.proc) := by
  obtain ⟨bagFormer, unitFormer⟩ := formerFrom_formers X former
  unfold readFrom at read
  split at read
  · rename_i take make takeEq makeEq
    dsimp only at read
    split at read
    · rename_i take' make' typedTake typedMake
      cases read
      intro t inside
      obtain ⟨raw, rawIn, typedT⟩ := (option_mapM_some _ typedTake).1 t inside
      obtain ⟨p, pIn, rawEq⟩ := (option_mapM_some _ takeEq).1 raw rawIn
      rcases typed_take_cases X noDrop rawEq typedT with bare | ⟨c, args, o, args', rfl, found, rfl⟩
      · exact .inr bare
      · have passed := checked _ pIn
        simp only [takenHead] at passed
        split at passed
        · cases passed
        · rename_i labels
          refine .inl ⟨o, args', rfl, fun same => ?_, fun same => ?_⟩
          · subst same
            have := injective _ _ _ found bagFormer
            simp [this] at labels
          · subst same
            have := injective _ _ _ found unitFormer
            simp [this] at labels
    · cases read
  · cases read

/-- The similarity of the term model is syntactic. -/
theorem syntactic_isSyntactic (S : Signature) : (syntactic S).Syntactic := fun _ _ same => same

/-! ## Accepted and derived: admissible -/

include injective in
/-- **Every accepted presentation derives to an admissible presentation**, over a lexicon of a first-order signature
whose formers have distinct names, with no dropped quote, and whose sorts all have closed terms. -/
theorem derive_admissible (firstOrder : ∀ (s : S.Srt) (o : S.Op s), ∀ a ∈ S.arity o, a.1 = [])
    (noDrop : X.dropQuote = none) (inhabited : ∀ s : S.Srt, Nonempty (ClosedTerm S s)) {L : LanguageDef}
    {shape : Shape} (accepted : verdict L = .accepted shape) {profile : ReflectionProfile} {P : Presentation S}
    (derived : derive X L profile (syntactic S) = some P) : P.Admissible := by
  have recognized := recognize_of_accepted accepted
  unfold derive readAll at derived
  rw [recognized] at derived
  dsimp only at derived
  split at derived
  · cases derived
  · rename_i B former
    simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_apply] at derived
    obtain ⟨reads, readsEq, rfl⟩ := derived
    refine (Presentation.respectsBag_of_syntactic _ (syntactic_isSyntactic S)).admissible inhabited ?_ ?_
    · intro y member h t taken
      obtain ⟨r, rIn, yIn⟩ := List.mem_flatMap.mp member
      obtain ⟨x, xIn, readX⟩ := (option_mapM_some _ readsEq).1 r rIn
      exact (specializeAll_headed B _ (memberHeads_ne X injective former) _ r.arity r.take r.make r.spelling
        (readFrom_takes X injective noDrop former (recognize_takes recognized x xIn) readX)
        List.countP_le_length y yIn t taken).isMember h
    · intro y member
      obtain ⟨r, rIn, yIn⟩ := List.mem_flatMap.mp member
      obtain ⟨x, xIn, readX⟩ := (option_mapM_some _ readsEq).1 r rIn
      obtain ⟨σ, onTake, onMake⟩ := specializeAll_instance _ _ _ _ _ _ y yIn
      have determined := Presentation.determines_of_rigid
        (⟨B, reads.flatMap (ReadReaction.specializations (memberHeads X L shape B.proc)), syntactic S⟩ :
          Presentation S) (syntactic_isSyntactic S) r.reaction (readFrom_bound X firstOrder readX)
      exact Presentation.determines_of_instance _ (x := r.reaction) σ onTake onMake determined

include injective in
/-- **The soup compiler hosts every state of the soup semantics of every accepted presentation.** -/
theorem derive_hosts (firstOrder : ∀ (s : S.Srt) (o : S.Op s), ∀ a ∈ S.arity o, a.1 = [])
    (noDrop : X.dropQuote = none) (inhabited : ∀ s : S.Srt, Nonempty (ClosedTerm S s)) {L : LanguageDef}
    {shape : Shape} (accepted : verdict L = .accepted shape) {profile : ReflectionProfile} {P : Presentation S}
    (derived : derive X L profile (syntactic S) = some P) (a : (soupSource P).Term) :
    ∃ t, (soupHosting P (derive_admissible X injective firstOrder noDrop inhabited accepted derived)).related a t :=
  hosts_every_state P _ a

end Reading

/-! ## The same soup semantics -/

/-- **The specializations react on soups as the reactions read**, when every member is headed by a former of the
list and the similarity is syntactic. -/
theorem soupSource_specializations [DecidableEq S.Srt] (B : BagFormer S) (heads : List (S.Op B.proc))
    (K : Similarity S) (syntacticK : K.Syntactic)
    (complete : ∀ v : ClosedTerm S B.proc, B.IsMember v →
      ∃ o ∈ heads, ∃ args, v = Term.op (S := signature S (noUnknowns S)) (.inl o) args)
    (reads : List (ReadReaction S B.proc)) :
    soupSource ⟨B, reads.flatMap (ReadReaction.specializations heads), K⟩ =
      soupSource ⟨B, reads.map ReadReaction.reaction, K⟩ := by
  let Q : Presentation S := ⟨B, reads.map ReadReaction.reaction, K⟩
  have same : ∀ u w : ClosedTerm S B.proc,
      (⟨B, reads.flatMap (ReadReaction.specializations heads), K⟩ : Presentation S).Reacts (Q.soup u) (Q.soup w) ↔
        Q.Reacts (Q.soup u) (Q.soup w) := by
    intro u w
    constructor
    · intro reacts
      refine Q.reacts_of_instances _ (fun y member => ?_) reacts
      obtain ⟨r, rIn, yIn⟩ := List.mem_flatMap.mp member
      obtain ⟨σ, onTake, onMake⟩ := specializeAll_instance _ _ _ _ _ _ y yIn
      exact ⟨r.reaction, List.mem_map_of_mem rIn, σ, onTake, onMake⟩
    · intro reacts
      generalize hA : Q.soup u = A at reacts
      generalize hA' : Q.soup w = A' at reacts
      obtain ⟨x, member, h, rest⟩ := reacts
      obtain ⟨r, rIn, rfl⟩ := List.mem_map.mp member
      have members : ∀ t ∈ r.take, B.IsMember (instantiate h t) := by
        intro t taken
        have inSoup : Q.classOf (instantiate h t) ∈ Q.soup u := by
          rw [hA]
          exact Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem taken)))
        obtain ⟨m, mIn, sameClass⟩ := Multiset.mem_map.mp inSoup
        rw [← Q.similar_eq syntacticK (Q.classOf_eq_iff.mp sameClass)]
        exact B.isMember_of_mem_members mIn
      obtain ⟨y, yIn, h', onTake, onMake⟩ :=
        specializeAll_covers B heads complete _ r.arity r.take r.make r.spelling h members
      have taken : (⟨B, reads.flatMap (ReadReaction.specializations heads), K⟩ : Presentation S).takenClasses y h' =
          Q.takenClasses r.reaction h := by
        simp only [Presentation.takenClasses]
        congr 1
        have e := congrArg (List.map Q.classOf) onTake
        simp only [List.map_map] at e
        exact e
      have made : (⟨B, reads.flatMap (ReadReaction.specializations heads), K⟩ : Presentation S).madeSoup y h' =
          Q.madeSoup r.reaction h := by
        simp only [Presentation.madeSoup]
        congr 1
        have e := congrArg (List.map Q.soup) onMake
        simp only [List.map_map] at e
        exact e
      have step := Presentation.Reacts.mk (P := ⟨B, reads.flatMap (ReadReaction.specializations heads), K⟩) y
        (List.mem_flatMap.mpr ⟨r, rIn, yIn⟩) h' rest
      rw [taken, made] at step
      exact step
  have theories : soupTheory ⟨B, reads.flatMap (ReadReaction.specializations heads), K⟩ = soupTheory Q := by
    unfold soupTheory
    congr 1
    funext u w
    exact propext (same u w)
  exact congrArg quotientTheory theories

/-- **The derived presentation has the soup semantics of the presentation as read**, when every member is headed
by a former of a member. -/
theorem derive_soupSource [DecidableEq S.Srt] (X : Lexicon S) {L : LanguageDef} {profile : ReflectionProfile}
    {shape : Shape} (accepted : verdict L = .accepted shape)
    (complete : ∀ B : BagFormer S, formerFrom X shape = some B → ∀ v : ClosedTerm S B.proc, B.IsMember v →
      ∃ o ∈ memberHeads X L shape B.proc, ∃ args, v = Term.op (S := signature S (noUnknowns S)) (.inl o) args)
    {P Q : Presentation S} (derived : derive X L profile (syntactic S) = some P)
    (read : readPresentation X L profile (syntactic S) = some Q) : soupSource P = soupSource Q := by
  have recognized := recognize_of_accepted accepted
  unfold derive readAll at derived
  unfold readPresentation readAll at read
  rw [recognized] at derived read
  dsimp only at derived read
  split at derived
  · cases derived
  · rename_i B former
    rw [former] at read
    simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_apply] at derived read
    obtain ⟨reads, readsEq, rfl⟩ := derived
    obtain ⟨reads', readsEq', rfl⟩ := read
    rw [readsEq] at readsEq'
    cases readsEq'
    exact soupSource_specializations B _ _ (syntactic_isSyntactic S) (complete B former) reads

/-! ## A bare taken unknown is never admissible -/

/-- A closed term at any context. -/
def weaken {T : Signature} {Δ : Ctx T} {s : T.Srt} (t : Term T [] s) : Term T Δ s :=
  rename (S := T) (Γ := []) (Δ := Δ) (fun _ var => by cases var) t

/-- **A presentation with a reaction that takes a bare unknown of the soup sort is not admissible**: its instance at
the unit takes no member. -/
theorem Presentation.not_admissible_of_bare (P : Presentation S) {x : Reaction S P.former.proc}
    (member : x ∈ P.reactions) {t : Term (signature S x.frame.arity) [] P.former.proc} (taken : t ∈ x.take)
    {i : x.frame.Names} (bare : bareOf t = some i) (e : x.frame.arity i = ([], P.former.proc)) :
    ¬ P.Admissible := by
  intro admissible
  classical
  let h : Grounding S x.frame := fun v =>
    if same : v = i then same ▸ toArity (T := signature S (noUnknowns S)) (x.frame.arity i) e P.former.unitT
    else weaken (Classical.choice (admissible.inhabited (x.frame.arity v).2))
  have atUnit : instantiate h t = P.former.unitT := by
    rw [instantiate_bare t e bare]
    simp only [h, dite_true, fromArity_toArity]
  exact (admissible.takes_members x member h t taken).1 atUnit

/-- Whether a reaction takes a bare unknown of the soup sort. -/
def takesBare [DecidableEq S.Srt] (B : BagFormer S) (x : Reaction S B.proc) : Bool :=
  x.take.any fun t => match bareOf t with
    | some i => decide (x.frame.arity i = ([], B.proc))
    | none => false

theorem takesBare_spec [DecidableEq S.Srt] {B : BagFormer S} {x : Reaction S B.proc} (takes : takesBare B x = true) :
    ∃ t ∈ x.take, ∃ i, bareOf t = some i ∧ x.frame.arity i = ([], B.proc) := by
  obtain ⟨t, taken, found⟩ := List.any_eq_true.mp takes
  refine ⟨t, taken, ?_⟩
  split at found
  · rename_i i bare
    exact ⟨i, bare, of_decide_eq_true found⟩
  · cases found

/-! ## The term signature of a first-order presentation -/

section TermSignature

variable (L : LanguageDef) (shape : Shape)

/-- **The term signature is first-order.** -/
theorem termSignature_firstOrder (s : (termSignature L shape).Srt) (o : (termSignature L shape).Op s) :
    ∀ a ∈ (termSignature L shape).arity o, a.1 = [] := by
  obtain ⟨_ | t, hs⟩ := s
  · change Bool at o
    cases o
    · exact fun a inside => absurd inside List.not_mem_nil
    · intro a inside
      rcases List.mem_cons.mp inside with rfl | inside
      · rfl
      · obtain rfl := List.mem_singleton.mp inside
        rfl
  · intro a inside
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp inside
    rfl

/-- The label of a former of the term signature. -/
def termLabel : (Σ s : (termSignature L shape).Srt, (termSignature L shape).Op s) → Option String
  | ⟨⟨some _, _⟩, o⟩ => some o.1
  | ⟨⟨none, _⟩, _⟩ => none

theorem termLabel_termFormer {c : String} {v : Σ s : (termSignature L shape).Srt, (termSignature L shape).Op s}
    (h : termFormer L shape c = some v) : termLabel L shape v = some c := by
  unfold termFormer at h
  split at h
  · split at h
    · cases h
      rfl
    · cases h
  · cases h

/-- **The formers of the term lexicon have distinct names.** -/
theorem termLexicon_injective : ∀ c c' v, (termLexicon L shape).former c = some v →
    (termLexicon L shape).former c' = some v → c = c' := fun _ _ _ first second =>
  Option.some.inj ((termLabel_termFormer L shape first).symm.trans (termLabel_termFormer L shape second))

/-- **Every presentation the recognizer accepts derives, over its term signature, to an admissible presentation.** -/
theorem termLexicon_admissible {profile : ReflectionProfile} (accepted : verdict L = .accepted shape)
    {P : Presentation (termSignature L shape)} (derived : derive (termLexicon L shape) L profile (syntactic _) = some P) :
    P.Admissible :=
  derive_admissible _ (termLexicon_injective L shape) (termSignature_firstOrder L shape) rfl
    (termSignature_inhabited L shape) accepted derived

end TermSignature

/-! ## Examples -/

/-- Prefix CCS derived over its term signature. -/
def ccsPrefixTerm : Presentation (termSignature ccsPrefix ccsPrefixShape) :=
  (derive (termLexicon ccsPrefix ccsPrefixShape) ccsPrefix ReflectionProfile.empty (syntactic _)).get
    (by decide +kernel)

/-- **Positive**: prefix CCS over its term signature is admissible, through the theorem. -/
theorem ccsPrefixTerm_admissible : ccsPrefixTerm.Admissible :=
  termLexicon_admissible ccsPrefix ccsPrefixShape ccsPrefix_accepted (Option.some_get _).symm

#print axioms recognize_takes
#print axioms rigid_of_sites
#print axioms mentioned_indexed
#print axioms readFrom_bound
#print axioms readFrom_takes
#print axioms derive_admissible
#print axioms derive_hosts
#print axioms soupSource_specializations
#print axioms derive_soupSource
#print axioms Presentation.not_admissible_of_bare
#print axioms termLexicon_admissible
#print axioms ccsPrefixTerm_admissible

end Mettapedia.GSLT.Compilation.Hosting.Soup
