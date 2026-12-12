module

public import Mettapedia.Languages.GF
public import Mettapedia.Languages.IMP
public import Mettapedia.Languages.KIF
public import Mettapedia.Languages.Lean
public import Mettapedia.Languages.HOLLight
public import Mettapedia.Languages.MM0
public import Mettapedia.Languages.MM0Lite
public import Mettapedia.Languages.MeTTa
public import Mettapedia.Languages.Metamath
public import Mettapedia.Languages.TPTP
public import Mettapedia.Languages.MinskyLite
public import Mettapedia.Languages.PartrecMachine
public import Mettapedia.Languages.TuringMachine
public import Mettapedia.Languages.ChoicePoints
public import Mettapedia.Languages.OSLFNTTReadout
public import Mettapedia.Languages.ProcessCalculi
public import Mettapedia.Languages.Prolog

/-!
# Languages

Subject entry point for language definitions, interpreters, and translation
bridges used by MeTTapedia.

This module gathers the existing language-family hubs rather than importing
individual implementation files directly.
-/

@[expose] public section
