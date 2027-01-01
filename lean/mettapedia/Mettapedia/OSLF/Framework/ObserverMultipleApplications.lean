module

public import Mettapedia.OSLF.Framework.ObserverMultipleBinders

/-!
# Exact multi-binder application via generated MeTTaIL rules

Inverting the linear match identifies each argument and the body.
The scoped rule applier lifts each argument over the remaining prefix,
and uses the captured body at exactly the depth where it was matched.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Many

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {opened bags : List String} {arities : List ℕ}

theorem captures {name : String} {names : List String} (h : name ∈ names) :
    captureDepthList name 0 (names.map Pattern.fvar) = some 0 := by
  induction names with
  | nil => cases h
  | cons x xs ih =>
    by_cases e : x = name
    · simp [captureDepthList,captureDepth,e]
    · have mem := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      simp [captureDepthList,captureDepth,e,ih mem]

theorem port_capture (f : Field) (n : ℕ) {key : String} (h : key ∈ ports n) :
    captureDepth key 0 (application f n).left = some 0 := by
  have ne : bodyKey ≠ key := fun eq => bodyKey_fresh n (eq.symm ▸ h)
  simp [application,invoke,Site.store,captureDepth,captureDepthList,ne,captures h]

theorem body_capture (f : Field) (n : ℕ) :
    captureDepth bodyKey 0 (application f n).left = some n := by
  simp [application,invoke,Site.store,captureDepth,captureDepthList]

theorem wrapped_body (f : Field) (n : ℕ) (names : List String) (body : Pattern) :
    matchPattern (f.site.store (.multiLambda n f.names (.fvar bodyKey)))
      (f.site.store (.multiLambda n names body)) = matchPattern (.fvar bodyKey) body := by
  simp only [Site.store, matchPattern, beq_self_eq_true, List.length_cons,List.length_nil,
    Bool.and_self, ↓reduceIte, Bag.unary]

theorem exact_matches (f : Field) (n : ℕ) (names : List String) (body : Pattern)
    (xs : List Pattern) (len : xs.length = n) :
    matchPattern (application f n).left
      (invoke f n (f.site.store (.multiLambda n names body)) xs) =
      matchArgs ((argVars (n+1)).map Pattern.fvar) (body :: xs) := by
  unfold application invoke
  rw [matchPattern]
  have e : ((f.site.store (.multiLambda n f.names (.fvar bodyKey)) ::
      (ports n).map Pattern.fvar).length ==
      (f.site.store (.multiLambda n names body) :: xs).length) = true := by
    simp [ports_length,len]
  simp only [beq_self_eq_true,e,Bool.and_self,↓reduceIte]
  rw [← keys n, List.map_cons, matchArgs, matchArgs, wrapped_body]

theorem apply_aux (f : Field) (n d : ℕ) (body : Pattern) (b : Bindings)
    (head : (bodyKey,body) ∈ b) (nodup : (b.map Prod.fst).Nodup)
    (keys : List String) (xs : List Pattern) (len : keys.length = xs.length)
    (inside : keys ⊆ ports n) (depth : d + keys.length = n)
    (rows : ∀ pair ∈ keys.zip xs, pair ∈ b) :
    applyBindingsScoped (application f n).left b d (syntaxBody keys) =
      instantiate body d xs := by
  induction keys generalizing xs d with
  | nil =>
    cases xs with
    | nil =>
      have same : d = n := by simpa using depth
      have read := LinearMatch.find?_of_mem_of_nodup b nodup head
      simp only [syntaxBody, instantiate, applyBindingsScoped, read, body_capture, same,
        Nat.sub_self, liftBVars_zero]
    | cons => contradiction
  | cons k ks ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have member := rows (k,y) (by simp)
      have read := LinearMatch.find?_of_mem_of_nodup b nodup member
      have captured := port_capture f n (inside (List.mem_cons_self ..))
      have tail := ih (d+1) ys (by simpa using len)
        (fun _ h => inside (List.mem_cons_of_mem _ h))
        (by simp only [List.length_cons] at depth; omega)
        (fun pair h => rows _ (List.mem_cons_of_mem _ h))
      simp only [syntaxBody,instantiate,applyBindingsScoped,read,captured,Nat.sub_zero,tail]

theorem delivered {f : Field} {n : ℕ} {names : List String} {body : Pattern}
    {xs : List Pattern} {b : Bindings} (len : xs.length = n)
    (matched : b ∈ matchPattern (application f n).left
      (invoke f n (f.site.store (.multiLambda n names body)) xs)) :
    applyRuleBindings (application f n) b = instantiate body 0 xs := by
  rw [exact_matches _ _ _ _ _ len] at matched
  obtain ⟨_,nodup,pairs⟩ := LinearMatch.matchArgsRel_fvars_inversion
    (argVars (n+1)) (body :: xs) b (matchArgs_iff_matchArgsRel.mp matched) (argVars_nodup _)
  rw [← keys, List.zip_cons_cons] at pairs
  exact apply_aux f n 0 body b (pairs _ (List.mem_cons_self ..)) nodup (ports n) xs
    ((ports_length _).trans len.symm) (fun _ h => h) (by simp [ports_length])
    (fun p h => pairs p (List.mem_cons_of_mem _ h))

theorem application_iff {f : Field} {n : ℕ} (clear : Isolated lang (label f n) (application f n))
    (names : List String) (body : Pattern) (xs : List Pattern) (len : xs.length = n)
    (result : Pattern) :
    Step base lang (invoke f n (f.site.store (.multiLambda n names body)) xs) result ↔
      result = instantiate body 0 xs := by
  refine (isolated_iff (base := base) clear rfl
    (f.site.store (.multiLambda n names body) :: xs) result).trans ?_
  constructor
  · rintro ⟨b,h,e⟩
    exact e.symm.trans (delivered (names := names) len h)
  · rintro rfl
    obtain ⟨b,hm,_⟩ := LinearMatch.matchArgs_fvars (argVars (n+1)) (body :: xs)
      (argVars_nodup _) (by simp [argVars_length,len])
    rw [← exact_matches f n names body xs len] at hm
    exact ⟨_,hm,delivered len hm⟩

end Many

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

