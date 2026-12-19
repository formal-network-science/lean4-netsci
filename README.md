# NetworkScience: network science, in Lean 4

[![CI](https://github.com/formal-network-science/lean4-netsci/actions/workflows/ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-netsci/actions/workflows/ci.yml)

`NetworkScience` is a Lean 4 library of mathematical network science on top of Mathlib. It holds the
definitions and general results that the formalizations of the collection share, each acknowledged
to its source. It does not formalize any one paper as a whole: a formalization of a paper belongs in
a project that depends on this library.

Its declarations live in the namespace `NetworkScience`. The general results of
[`NetworkScience/ForMathlib/`](NetworkScience) use Mathlib's namespaces. Every declaration depends
only on Lean's standard axioms; there is no `sorry`.

## The collection

This library is the root of a collection of Lean formalizations, one paper per repository or
several papers on one topic in a shared repository, arranged as a graph: the root and the hubs form
a tree, and each library is under the hub of its family's papers, or under each hub that has them.
Each node holds a library of what the repositories below it share: this one, what every repository
shares; each hub, what its papers share; a library, what only the papers of one family of methods
share. A repository requires the libraries of the root and of its hub, and those it uses. A
definition or result goes to the lowest node above every repository that uses it. The hubs under the
root are of two kinds: hubs of inference, one for each structure that is inferred from a network
(its communities), and hubs of theory, one for each kind of general result (the generation of
networks); a paper is with its method, unless its result is general
([conventions](docs/CONVENTIONS.md), Section 1). The papers on the stochastic block model, on
inferring communities with it and on generating networks from it, share the repository lean4-sbm,
in the catalog of community detection. The site
[formal-network-science.github.io](https://formal-network-science.github.io/) draws the hubs, with
the libraries under them and every entry of the hubs' catalogs.

<!-- BEGIN collection:graph -->
<!-- END collection:graph -->

<!-- BEGIN collection:tree -->
<!-- END collection:tree -->

The papers, with their status, are in the hubs' catalogs. This repository also holds what the
collection shares beyond Lean: the [conventions](docs/CONVENTIONS.md) that every repository follows,
the [workflow](docs/WORKFLOW.md) from a catalog entry to a finished formalization, the registry of the
repositories ([`collection/repos.toml`](collection/repos.toml)), the shared foundations
([`collection/foundations.toml`](collection/foundations.toml)), and the tools:
[`scripts/new_paper.py`](scripts/new_paper.py) starts a paper's repository, and
[`scripts/status.py`](scripts/status.py) checks the collection and generates the tables of this README
and of the hubs'. Every repository is on one release of Lean and Mathlib and requires each library of
the collection at one commit, the train:

<!-- BEGIN collection:train -->
<!-- END collection:train -->

## Using it

Require it in the project's `lakefile.toml`:

```toml
[[require]]
name = "NetworkScience"
git = "https://github.com/formal-network-science/lean4-netsci"
rev = "main"            # or a commit hash
```

and import only the modules you use. Lake builds only the imported modules and the modules they
import. No module imports all of Mathlib: each imports the Mathlib modules that it uses.
`import NetworkScience` imports every module. The library is on Lean `v4.37.0-rc1` and the Mathlib
release of the same name. Module paths and names that change are listed in the
[changelog](CHANGELOG.md).

## Contents

The library has no modules yet. Its modules go under [`NetworkScience/`](NetworkScience), one
directory for each area, which [`scripts/layers.toml`](scripts/layers.toml) lists with the areas it
may import; in each directory, `Defs` has the definitions when there is such a module, and the other
modules have the theory. The foundations below say what the papers of the hubs need, and where each
part belongs.

## The collection's repositories

<!-- BEGIN collection:repositories -->
<!-- END collection:repositories -->

## Foundations

What the papers of the hubs share, and where it is or will be: in a family's library when only the
papers of one family need it, in a hub's library when only the papers of that hub need it, in this
library otherwise.

<!-- BEGIN collection:foundations -->
<!-- END collection:foundations -->

## Checks

`lake build`, then `lake env lean scripts/Audit.lean`, which checks that every declaration
(private and auxiliary ones included) depends only on `propext`, `Classical.choice` and
`Quot.sound`. CI runs both, and checks that the audit imports every module.

`python3 scripts/check_layers.py` checks that the library's areas, in
[`scripts/layers.toml`](scripts/layers.toml), import one another without a cycle, so that each area
could become a Lake package of its own. CI runs it.

## Credits

- Maintainer: The-Anh Vu-Le.
- Repository, conventions and tools: Claude Opus 5.5 (`claude-opus-5-5`, Anthropic), in Claude
  Code, after those of the collection
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).
- Review: no person has reviewed the proofs; Lean's kernel checks them.

## License

Apache-2.0: [LICENSE](LICENSE).
