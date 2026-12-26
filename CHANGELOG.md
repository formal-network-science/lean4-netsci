# Changelog

## 0.5.0

General mathematics that formalized papers had each in a copy of their own.

Modules:

- `NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum`: products over the pairs `i < j`, and
  sums over the arrays with a constant diagonal of a product over their dyads.
- `NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling`: the convergence of the iterative
  scaling of Darroch and Ratcliff (1972), for constraints with a nonnegative solution.
- `NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching`: the switchings of two edges, and
  the theorem that they join any two simple graphs with the same degrees (Petersen 1891, Hakimi 1962,
  Taylor 1981).
- `NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge`: reachability after one more edge.
- `NetworkScience.ForMathlib.Data.Multiset.MapEq`: multisets with equal images under related maps.
- `NetworkScience.ForMathlib.Data.Nat.DigitsUnique`: a sum of powers of a base determines its digits.
- `NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible`: the positive entries of the powers of
  a nonnegative matrix, and irreducibility as reachability in the graph of its positive entries.
- `NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum`: the points of the spectrum have
  eigenvectors, stated for `Matrix.mulVec`.
- `NetworkScience.ForMathlib.Order.EventuallyConst`: sequences that stop changing.
- `NetworkScience.ForMathlib.Probability.Binomial`: the mean and the variance of a binomial variable.
- `NetworkScience.ForMathlib.Probability.ChiSquared`: the law of the sum of the squares of independent
  standard normal variables.
- `NetworkScience.ForMathlib.Probability.FiniteExponentialFamily`: finite exponential families with
  linear constraints, their likelihood equations, and the existence and uniqueness of the maximum
  likelihood estimate.
- `NetworkScience.ForMathlib.Probability.SetBernoulli`: random subsets with independent elements,
  their traces on disjoint sets, and their increasing events.

Additions to modules:

- `NetworkScience.ForMathlib.Combinatorics.ClassCount`: the numbers of the maps with given fibre
  sizes (`Fintype.natCard_card_fiber_eq_multinomial`), also in each class of the domain
  (`Fintype.natCard_card_fiber_fiber_eq_prod_multinomial`), and the permutations that relate them.
- `NetworkScience.ForMathlib.Combinatorics.Pairing`: `Equiv.Perm.isPairing_iff_forall` and
  `Equiv.Perm.IsPairing.apply_apply`.

## 0.4.0

Removed: `NetworkScience.Count.Basic`, `NetworkScience.Count.SimpleGraphs`,
`NetworkScience.Count.Multigraphs`, `NetworkScience.Count.Directed` and
`NetworkScience.Count.Configurations`, the numbers of graphs and configurations with given block
counts, which only papers on the stochastic block model use. They are in lean4-netsci-sbm, with the
same names, as `NetSciSbm.Count.Basic`, `NetSciSbm.Count.SimpleGraphs`,
`NetSciSbm.Count.Multigraphs`, `NetSciSbm.Count.Directed` and `NetSciSbm.Count.Configurations`.

## 0.3.0

Modules:

- `NetworkScience.Count.Basic`, `NetworkScience.Count.SimpleGraphs`,
  `NetworkScience.Count.Multigraphs`, `NetworkScience.Count.Directed` and
  `NetworkScience.Count.Configurations`: the numbers of simple graphs, multigraphs, digraphs (with
  and without self-loops), directed multigraphs and configurations of half-edges with given block
  counts, Peixoto (2012), Eqs. (1)–(2), (8), (22)–(23), (27) and (37)–(39), from the formalization
  of that paper, restated for `Multigraph`, `SimpleGraph`, `Digraph` and `Multigraph.Directed`.
- `NetworkScience.ForMathlib.Algebra.BigOperators.Sym2`: `Fintype.prod_sym2_eq`, a product over the
  unordered pairs of a linearly ordered finite type.

From lean4-sbm's `Sbm.Common.Basic`, with the same names:

- `NetworkScience.ForMathlib.Combinatorics.ClassCount`: the subsets and multisets of a finite set
  with given numbers of elements in each class.
- `NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs`: sums and products over pairs of
  indices of `Fin n`.
- `NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet`: the Dirichlet integral over the
  simplex, and the Dirichlet law `ProbabilityTheory.dirichletMeasure` with its moments.
- `NetworkScience.ForMathlib.Probability.Poisson`: the mean of the Poisson distribution, and sums
  of independent Poisson variables.
- `NetworkScience.ForMathlib.Probability.PoissonSplitting`: the splitting of a Poisson number of
  independent draws into independent Poisson counts.

## 0.2.0

Modules:

- `NetworkScience.Partition.Basic`: partitions into labelled blocks, `blockSize`, and the sizes of
  merged blocks.
- `NetworkScience.Multigraph.Basic`: `Multigraph`, its adjacency counts (a self-loop counted twice),
  degrees and number of edges, the handshake lemma, `Multigraph.ofAdj`, `Multigraph.equivMultiset`
  and `Multigraph.ofSimpleGraph`.
- `NetworkScience.Multigraph.Blocks`: the block counts `blockEdges` and `blockDegree`, and
  `Multigraph.quotient`, with the composition of quotients.
- `NetworkScience.Multigraph.Directed`: `Multigraph.Directed`, its degrees, block counts and
  quotients, `ofDigraph` and `equivMultiset`.
- `NetworkScience.ForMathlib.Combinatorics.Pairing`: the pairings of a finite set
  (`Equiv.Perm.IsPairing`), counted by the classes of their pairs, from lean4-sbm's
  `Sbm.Common.Basic.Combinatorics.Pairing`, with the same names.
- `NetworkScience.Multigraph.Configuration`: the multigraph of a pairing of half-edges
  (`Multigraph.ofPairing`), its block counts, and King's count of the configurations of a
  multigraph.

## 0.1.0

The root module `NetworkScience`, with no modules under it, and what the collection shares beyond
Lean: the registry, the foundations, the conventions, the workflow, the templates of a paper's
repository and the tools.
