# NetworkScience

The root library of the collection: the definitions and results that the repositories of several
hubs use, or that textbooks state, each acknowledged to its source. Each goes to the lowest node of
the tree above every repository that uses it ([conventions](../docs/CONVENTIONS.md), Section 4): a
result that one paper uses stays in that paper's repository, and one that only the papers of one hub
use goes to that hub's library.

It has no modules yet. [`collection/foundations.toml`](../collection/foundations.toml) lists the
shared mathematics that the papers need, and where each part belongs.

Its modules will be `NetworkScience.*`, each in the directory of its area, which
[`scripts/layers.toml`](../scripts/layers.toml) lists with the areas it may import;
[`NetworkScience.lean`](../NetworkScience.lean) imports them all. Their declarations go in the
namespace `NetworkScience`, and in Mathlib's namespaces for general mathematics (`ForMathlib/`,
which imports only Mathlib).
