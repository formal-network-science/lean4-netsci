module

public import NetworkScience.Count.Basic
public import NetworkScience.Count.Configurations
public import NetworkScience.Count.Directed
public import NetworkScience.Count.Multigraphs
public import NetworkScience.Count.SimpleGraphs
public import NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
public import NetworkScience.ForMathlib.Combinatorics.ClassCount
public import NetworkScience.ForMathlib.Combinatorics.Pairing
public import NetworkScience.Multigraph.Basic
public import NetworkScience.Multigraph.Blocks
public import NetworkScience.Multigraph.Configuration
public import NetworkScience.Multigraph.Directed
public import NetworkScience.Partition.Basic

/-! # Network science

The definitions and results that the repositories of the collection share: what the papers of
several hubs use, or what textbooks state, each acknowledged to its source. A result that only the
papers of one hub use belongs in that hub's library, and one that only one paper uses stays in that
paper's repository (docs/CONVENTIONS.md, Section 4).

Every module of the library is under `NetworkScience/`, and this module imports each of them. Its
declarations are in the namespace `NetworkScience`, and in Mathlib's namespaces for the general
mathematics of `NetworkScience/ForMathlib/`, which imports only Mathlib.

* `NetworkScience.Partition`: partitions of the vertices into labelled blocks, and the sizes of
  the blocks.
* `NetworkScience.Multigraph`: multigraphs with parallel edges and self-loops, their adjacency
  counts and degrees, their block counts and their quotients by a partition, directed multigraphs,
  and the multigraphs of the configuration model, made by pairing half-edges.
* `NetworkScience.Count`: the numbers of simple graphs, multigraphs, directed graphs and
  configurations of half-edges with given block counts (Peixoto 2012).
* `NetworkScience.ForMathlib.Combinatorics.Pairing`: the pairings of a finite set, counted by the
  classes of their pairs.
* `NetworkScience.ForMathlib.Combinatorics.ClassCount`: the subsets and multisets of a finite set
  with given numbers of elements in each class.
* `NetworkScience.ForMathlib.Algebra.BigOperators.Sym2`: a product over the unordered pairs of a
  linearly ordered finite type. -/
