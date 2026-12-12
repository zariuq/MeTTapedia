module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

@[expose] public section

/-!
# Function sections of an installed HE stack

The installed source stack is kept in nearest-first order. A function
delimiter separates adjacent runs of chains. Splitting at those delimiters
has an exact inverse and retains the marked atom of every saved parent.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Entry (Value Status)

inductive Sections where
  | outside (chains : List Chain)
  | function (chains : List Chain) (status : Status) (scope : List String) (outer : Sections)

def Sections.frames : Sections → List WrapperFrame
  | .outside chains => chains.map WrapperFrame.chain
  | .function chains status scope outer => chains.map WrapperFrame.chain ++ .function status scope :: outer.frames

def Sections.pushChain (chain : Chain) : Sections → Sections
  | .outside chains => .outside (chain :: chains)
  | .function chains status scope outer => .function (chain :: chains) status scope outer

def Sections.split : List WrapperFrame → Sections
  | [] => .outside []
  | .chain saved :: rest => (Sections.split rest).pushChain saved
  | .function status scope :: rest => .function [] status scope (Sections.split rest)

@[simp] theorem Sections.frames_pushChain (chain : Chain) (sections : Sections) :
    (sections.pushChain chain).frames = .chain chain :: sections.frames := by cases sections <;> rfl

@[simp] theorem Sections.frames_split (frames : List WrapperFrame) : (Sections.split frames).frames = frames := by
  induction frames with
  | nil => rfl
  | cons first rest ih =>
    cases first with
    | chain chain =>
      change ((Sections.split rest).pushChain chain).frames = _
      rw [frames_pushChain,ih]
    | function status scope =>
      change WrapperFrame.function status scope :: (Sections.split rest).frames = _
      rw [ih]

@[simp] theorem Sections.split_frames (sections : Sections) : Sections.split sections.frames = sections := by
  induction sections with
  | outside chains =>
    induction chains with
    | nil => rfl
    | cons chain rest ih =>
      change (Sections.split (Sections.outside rest).frames).pushChain chain = _
      rw [ih]
      rfl
  | function chains status scope outer ih =>
    induction chains with
    | nil =>
      change Sections.function [] status scope (Sections.split outer.frames) = _
      rw [ih]
    | cons chain rest smaller =>
      change (Sections.split (Sections.function rest status scope outer).frames).pushChain chain = _
      rw [smaller]
      rfl

def Sections.firstFrame : Sections → Option WrapperFrame
  | .outside [] => none
  | .outside (first :: _) | .function (first :: _) _ _ _ => some (.chain first)
  | .function [] status names _ => some (.function status names)

theorem Sections.first_frame_exact (sections : Sections) : sections.firstFrame = sections.frames.head? := by
  cases sections with
  | outside chains => cases chains <;> rfl
  | function chains _ _ _ => cases chains <;> rfl

def Sections.savedParent (outside : Option SavedParent) (sections : Sections) : Option SavedParent :=
  (sections.firstFrame.map fun frame => .fixed frame.savedAtom).or outside

theorem Sections.saved_parent_of_split (outside : Option SavedParent) (frames : List WrapperFrame) :
    (Sections.split frames).savedParent outside = (frames.head?.map fun frame => .fixed frame.savedAtom).or outside := by
  simp only [savedParent,first_frame_exact,frames_split]

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

end
