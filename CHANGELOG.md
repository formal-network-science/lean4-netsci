# Changelog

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
