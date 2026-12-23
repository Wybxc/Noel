import Noel.HeapLang.Syntax
import Noel.HeapLang.Semantics
import Noel.HeapLang.Model
import Noel.HeapLang.Notation
import Noel.HeapLang.PrimitiveLaws
import Noel.HeapLang.Adequacy
import Noel.HeapLang.Tactics
import Noel.HeapLang.Modify
import Noel.Carol.Atomic
import Noel.Carol.Storage
import Noel.Program.Invariant

/-! The complete HeapLang verification interface. Open `Noel.HeapLang`
for the heap notation and tactics. The language-independent modules have
no dependency on this instance. -/
