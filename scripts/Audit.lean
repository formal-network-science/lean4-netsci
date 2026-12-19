module

public meta import Lean.Elab.Command
-- One `import all` line per module of the library, so that the proofs are visible to the axiom
-- check (the module system hides them from a plain `import`). Generate the lines with
--   (echo NetworkScience.lean; find NetworkScience -name '*.lean') | sort | sed 's/\.lean$//; s#/#.#g; s/^/import all /'
import all NetworkScience

/-!
# Axiom audit of the library `NetworkScience`

`lake env lean scripts/Audit.lean` (in `NetworkScience/`, or `lake env lean NetworkScience/scripts/Audit.lean`
from a project that requires `NetworkScience`) checks that every declaration of the library, private
and auxiliary ones included, depends only on Lean's standard axioms `propext`, `Classical.choice` and
`Quot.sound` (a `sorry` would show up as the axiom `sorryAx`), and lists the axioms of its main
theorems. Declarations of the library in Mathlib's namespaces are covered too: the check goes through
modules, not namespaces.
-/

open Lean Elab Command

namespace NetSciAudit

/-- The main theorems of the library, with a short label. -/
meta def mainResults : List (String × Name) := []

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_netsci" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let mut rows : Array String := #["| Result | Lean | Axioms |", "| --- | --- | --- |"]
  for (label, n) in mainResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    rows := rows.push s!"| {label} | `{n}` | {", ".intercalate (axs.toList.map toString)} |"
  let mut count := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`NetworkScience).isPrefixOf m then
      for c in d.constNames do
        count := count + 1
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  logInfo ((if mainResults.isEmpty then "" else "\n".intercalate rows.toList ++ "\n\n") ++
    s!"Checked {count} declarations of NetworkScience: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end NetSciAudit

#audit_netsci
