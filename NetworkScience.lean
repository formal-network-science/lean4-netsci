module

public import NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
public import NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
public import NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
public import NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
public import NetworkScience.ForMathlib.Combinatorics.ClassCount
public import NetworkScience.ForMathlib.Combinatorics.Pairing
public import NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
public import NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
public import NetworkScience.ForMathlib.Data.Multiset.MapEq
public import NetworkScience.ForMathlib.Data.Nat.DigitsUnique
public import NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
public import NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
public import NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
public import NetworkScience.ForMathlib.Order.EventuallyConst
public import NetworkScience.ForMathlib.Probability.Binomial
public import NetworkScience.ForMathlib.Probability.ChiSquared
public import NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
public import NetworkScience.ForMathlib.Probability.Poisson
public import NetworkScience.ForMathlib.Probability.PoissonSplitting
public import NetworkScience.ForMathlib.Probability.SetBernoulli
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
* `NetworkScience.ForMathlib`: general mathematics, in Mathlib's namespaces or in one named after
  the topic:
  * algebra and order: sums and products over pairs of indices, over unordered pairs and over the
    dyads of an array, the digits of a number, multisets with equal images, and sequences that stop
    changing;
  * combinatorics: the pairings of a finite set counted by the classes of their pairs, the maps,
    subsets and multisets with given numbers of elements in each class, the switchings that join the
    simple graphs with the same degrees, and reachability after one more edge;
  * matrices: the eigenvectors of the points of the spectrum, and the positive entries of the powers
    of a nonnegative matrix;
  * probability and statistics: the Dirichlet, Poisson, binomial and chi-squared laws, random
    subsets with independent elements, finite exponential families and their maximum likelihood
    estimates, and generalized iterative scaling. -/
