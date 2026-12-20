# Changelog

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
