module

public meta import Lean.Elab.Command
-- One `import all` line per module of the library, so that the proofs are visible to the axiom
-- check (the module system hides them from a plain `import`). Generate the lines with
--   (echo NetworkScience.lean; find NetworkScience -name '*.lean') | sort | sed 's/\.lean$//; s#/#.#g; s/^/import all /'
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic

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
meta def mainResults : List (String × Name) := [
  ("The handshake lemma", ``NetworkScience.Multigraph.sum_degree),
  ("A multigraph from its adjacency counts", ``NetworkScience.Multigraph.adj_ofAdj),
  ("A multigraph as the multiset of its edges", ``NetworkScience.Multigraph.equivMultiset),
  ("The degrees of a simple graph", ``NetworkScience.Multigraph.degree_ofSimpleGraph),
  ("The sizes of merged blocks", ``NetworkScience.blockSize_comp),
  ("The degrees of the blocks", ``NetworkScience.Multigraph.sum_blockDegree),
  ("The quotient's adjacency counts are the block counts",
    ``NetworkScience.Multigraph.adj_quotient),
  ("Taking quotients composes", ``NetworkScience.Multigraph.quotient_quotient),
  ("The block counts of merged blocks", ``NetworkScience.Multigraph.blockEdges_comp),
  ("Directed quotients compose", ``NetworkScience.Multigraph.Directed.quotient_quotient),
  ("The pairings of a finite set", ``Equiv.Perm.card_isPairing),
  ("The pairings with given class-pair counts", ``Equiv.Perm.card_isPairing_classPairCount),
  ("The Dirichlet integral over the simplex", ``MeasureTheory.integral_lowerSimplex_rpow),
  ("The moments of the Dirichlet law", ``ProbabilityTheory.integral_prod_pow_dirichletMeasure),
  ("Sums of independent Poisson variables", ``ProbabilityTheory.map_sum_pi_poissonMeasure),
  ("The splitting of a Poisson number of draws",
    ``ProbabilityTheory.poissonMeasure_bind_multinomialMeasure),
  ("The maps with given fibre sizes", ``Fintype.natCard_card_fiber_eq_multinomial),
  ("Switchings join the simple graphs with the same degrees",
    ``SimpleGraph.reflTransGen_switchStep),
  ("Irreducibility as reachability", ``Matrix.isIrreducible_iff_transGen),
  ("The dyads of an array are independent", ``Fintype.sum_prod_dyads),
  ("The likelihood equations of a finite exponential family",
    ``FiniteExpFamily.forall_prob_le_iff),
  ("The maximum likelihood estimate exists", ``FiniteExpFamily.exists_forall_prob_le),
  ("Generalized iterative scaling converges", ``GeneralizedIterativeScaling.exists_tendsto),
  ("The chi-squared law", ``ProbabilityTheory.pi_gaussianReal_map_sum_sq),
  ("The traces of a random subset on disjoint sets are independent",
    ``ProbabilityTheory.iIndepFun_inter_setBernoulli),
  ("The block counts of a configuration", ``NetworkScience.Multigraph.blockEdges_ofPairing),
  ("King's count of the configurations of a multigraph",
    ``NetworkScience.Multigraph.card_isPairing_ofPairing_eq)]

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
