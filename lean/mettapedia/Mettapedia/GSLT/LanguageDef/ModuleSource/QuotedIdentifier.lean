module

public import Mathlib.Data.List.Basic

/-! # Delimited identifiers in module source

A guillemet pair delimits one label. The closing delimiter is reserved.
The payload may contain punctuation or an opening delimiter.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedIdentifier

def render (label : String) : String := String.ofList ('«' :: label.toList ++ ['»'])

def decode (token : String) : Option String := do
  let '«' :: rest := token.toList | none
  let '»' :: backwards := rest.reverse | none
  if '»' ∈ backwards then none else some (String.ofList backwards.reverse)

theorem decode_render (label : String) (allowed : '»' ∉ label.toList) :
    decode (render label) = some label := by simp [decode, render, allowed]

theorem decode_sound {token label : String} (accepted : decode token = some label) :
    render label = token ∧ '»' ∉ label.toList := by
  unfold decode at accepted
  cases chars : token.toList with
  | nil => simp [chars] at accepted
  | cons first rest =>
    by_cases starts : first = '«'
    · subst first
      cases rev : rest.reverse with
      | nil => simp [chars, rev] at accepted
      | cons last back =>
        by_cases ends : last = '»'
        · subst last
          by_cases extra : '»' ∈ back
          · simp [chars, rev, extra] at accepted
          · simp [chars, rev, extra] at accepted
            subst label
            have restEq := congrArg List.reverse rev
            simp at restEq
            exact ⟨String.toList_inj.mp (by simp [render, chars, restEq]), by simpa using extra⟩
        · simp [chars, rev, ends] at accepted
    · simp [chars, starts] at accepted

example : decode "«a:b»" = some "a:b" := by decide
example : decode "«a»b»" = none := by decide

end Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedIdentifier
