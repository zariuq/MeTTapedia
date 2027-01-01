module

public import Mettapedia.Languages.ProcessCalculi.OrientedRho.Module
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews

import all Mettapedia.Languages.ProcessCalculi.OrientedRho.Module
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # The core read from the authored oriented-process module

The first certificate checks the full selected language. The second runs
core lowering on those checked rows, preserving their order and bindings.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 8000000

namespace Mettapedia.Languages.ProcessCalculi.OrientedRho.CoreView

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def authored : LanguageDef.Source := module_language_view% _root_.OrientedRho.language.toOption

open Mettapedia.GSLT.LanguageDef.ModuleSource

private def represented : LanguageDef.Source :=
  module_language_view% ((withEntry _root_.OrientedRho.library _root_.OrientedRho.module CheckedViews.rows).toOption)

private theorem represented_read :
    (withEntry _root_.OrientedRho.library _root_.OrientedRho.module CheckedViews.rows).toOption = some represented := by
  decide +kernel

private theorem represented_sorted : CheckedViews.readOutput represented = some (authored,[]) := by decide +kernel

theorem authored_loaded : _root_.OrientedRho.language.toOption = some authored :=
  (CheckedViews.of_rows represented_read represented_sorted).1

private theorem selected : OrientedRho.language = authored := by
  unfold OrientedRho.language
  cases h : _root_.OrientedRho.language with
  | error e => have known := authored_loaded; rw [h] at known; contradiction
  | ok l =>
    have known := authored_loaded
    rw [h] at known
    exact Option.some.inj known

def language : LanguageDef.Source := module_language_view% (authored.toCore.toOption.map (·.language))

theorem lowered : authored.toCore.toOption.map (·.language) = some language := by decide +kernel

theorem core_loaded : OrientedRho.core = some language := by
  unfold OrientedRho.core
  rw [selected]
  cases h : authored.toCore with
  | error e => have known := lowered; rw [h] at known; contradiction
  | ok c => have known := lowered; rw [h] at known; exact known

end Mettapedia.Languages.ProcessCalculi.OrientedRho.CoreView


end
