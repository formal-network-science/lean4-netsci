# Conventions of the collection

These rules apply to every repository of the collection of Lean formalizations rooted at
lean4-netsci. An agent that formalizes a paper of the collection with the
formalize-math-paper skill reads them first. Where these rules and the skill's defaults differ,
these rules apply. The skill's rules on statements, faithful proofs, cited results, permissions,
credit and honest reporting apply unchanged.

## Contents

1. The graph of repositories
2. Names
3. Layout of a paper's repository, and of a hub
4. Where code goes
5. Versions: the train
6. Requiring another repository
7. Private files
8. Publishing
9. When a paper is done

## 1. The graph of repositories

The collection is a graph of repositories with no cycle. The root and the hubs form a tree: each
hub is under the root, or under one hub, of which it is a sub-hub. A library is under one hub or
several, and each paper is under its hub. Each node that holds a Lean library holds what the
repositories below it share:

| Node | Repository | Library | Holds |
| --- | --- | --- | --- |
| Root | [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) | `NetworkScience` | general network science, which every repository shares, and the mathematics it needs; also the registry, the foundations, these conventions, the workflow and the tools |
| Hub of methods | [lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection) | `NetSciCommunityDetection` | what the papers on the methods that detect the communities of a network share; their catalog |
| Hub of methods | [lean4-netsci-network-generation](https://github.com/formal-network-science/lean4-netsci-network-generation) | `NetSciNetworkGeneration` | what the papers on the methods that generate networks, and on the models they sample, share; their catalog |
| Hub of methods | [lean4-netsci-centrality](https://github.com/formal-network-science/lean4-netsci-centrality) | `NetSciCentrality` | what the papers on the methods that rank the vertices of a network and measure their importance share; their catalog |
| Hub of methods | [lean4-netsci-representation-learning](https://github.com/formal-network-science/lean4-netsci-representation-learning) | `NetSciRepresentationLearning` | what the papers on the methods that learn representations of vertices and graphs: node embeddings and graph neural networks share; their catalog |
| Hub of methods | [lean4-netsci-alignment](https://github.com/formal-network-science/lean4-netsci-alignment) | `NetSciAlignment` | what the papers on the methods that match the vertices of networks and compare graphs share; their catalog |
| Hub of methods | [lean4-netsci-reconstruction](https://github.com/formal-network-science/lean4-netsci-reconstruction) | `NetSciReconstruction` | what the papers on the methods that infer the edges of a network from data and predict its links share; their catalog |
| Hub of methods | [lean4-netsci-anomaly-detection](https://github.com/formal-network-science/lean4-netsci-anomaly-detection) | `NetSciAnomalyDetection` | what the papers on the methods that find what departs from the rest of a network, and when a network changes, share; their catalog |
| Hub of methods | [lean4-netsci-connectivity](https://github.com/formal-network-science/lean4-netsci-connectivity) | `NetSciConnectivity` | what the papers on the methods that raise or lower the connectivity of a network by changes of its edges and vertices share; their catalog |
| Hub of methods | [lean4-netsci-dense-subgraphs](https://github.com/formal-network-science/lean4-netsci-dense-subgraphs) | `NetSciDenseSubgraphs` | what the papers on the methods that find dense and cohesive subgraphs share; their catalog |
| Hub of methods | [lean4-netsci-sampling](https://github.com/formal-network-science/lean4-netsci-sampling) | `NetSciSampling` | what the papers on the methods that sample a network and estimate its properties from the sample share; their catalog |
| Hub of methods | [lean4-netsci-reduction](https://github.com/formal-network-science/lean4-netsci-reduction) | `NetSciReduction` | what the papers on the methods that replace a network by a smaller one that keeps its main properties share; their catalog |
| Hub of methods | [lean4-netsci-signed-networks](https://github.com/formal-network-science/lean4-netsci-signed-networks) | `NetSciSignedNetworks` | what the papers on the methods for networks with positive and negative edges, their balance and their partition, share; their catalog |
| Hub of theory | [lean4-netsci-graph-theory](https://github.com/formal-network-science/lean4-netsci-graph-theory) | `NetSciGraphTheory` | what the papers on graph theory: the structure of graphs, connectivity and cuts, degree sequences and the counting of graphs share; their catalog |
| Hub of theory | [lean4-netsci-random-graphs](https://github.com/formal-network-science/lean4-netsci-random-graphs) | `NetSciRandomGraphs` | what the papers on random graphs: the probability of random graph models, their thresholds, the giant component and graph limits share; their catalog |
| Hub of theory | [lean4-netsci-spectral](https://github.com/formal-network-science/lean4-netsci-spectral) | `NetSciSpectral` | what the papers on spectral graph theory: the spectra of graphs and of their operators, Cheeger inequalities and expansion share; their catalog |
| Hub of theory | [lean4-netsci-statistics](https://github.com/formal-network-science/lean4-netsci-statistics) | `NetSciStatistics` | what the papers on the statistics of networks: identifiability, consistency, detectability thresholds and minimax rates of network models share; their catalog |
| Library under one hub or several | `lean4-netsci-<family>` | `<Family>` (Section 2) | what only the papers of one family of methods share |
| Paper | `lean4-<id>` | `<Root>` (Section 3) | one paper of a hub's catalog |

The hubs under the root are of two kinds: hubs of methods, one for each task that methods perform on
networks (detecting communities, generating networks, ranking vertices), and hubs of theory, one for each kind of
general result (graph theory, random graphs, spectral graph theory, the statistics of networks). A
paper whose contribution is a method is in the hub of the task it serves, with the method's
objective, the limits of that objective (the resolution limit of modularity) and the algorithms that
compute it. A paper whose contribution is a theorem of the kind of a hub of theory is in that hub,
also when it is about one model: the detectability thresholds, the consistency and the rates of
recovery of the stochastic block model are in the statistics of networks, and the modularity of the
graphs that ABCD generates is in random graphs. The stochastic block model as a method of inference
is in community detection, and the generators built on it (EC-SBM, RECCS) are in network
generation. The registry gives
each hub under the root its `kind`, `method` or `theory`; a sub-hub is of its hub's kind, and a
library states none. Each paper has one entry in all the catalogs, whichever hubs use its results.

The catalogs are for papers about networks and graphs. A paper about something more general, such
as a theory of communication, a method of sampling or the perturbation of eigenvalues, is not in
them, however much their papers cite it. Its formalization, when there is one, is a repository
outside the collection, to which the rules of this document do not apply; Section 4 says how a
paper uses its results. A paper is in a catalog for what it proves, or for a definition, a model or
an algorithm that it introduces. A comparison of existing methods, a study of data, and a shorter
version of a paper that a catalog lists are not in them.

A hub may have sub-hubs: hubs under it, each with its catalog, for a part of its field whose papers
share more than the rest of the field does. A library is a repository with a library and no
catalog, for what only the papers of one family of methods share. A hub's library is required by
every paper of the hub, and each paper's audit reads all of it: what the other papers of the hub do
not use goes to a library, so that they neither build nor audit it. A library is under the hub of
its family's papers, or, for a family whose papers are in several catalogs, under each of those
hubs, never under one hub and a hub above it. Its papers stay in their hubs' catalogs, in their
families, and name the library in `uses`. The registry,
[`collection/repos.toml`](../collection/repos.toml), lists the root, the hubs and the
libraries, each with its `parents` (for a hub, the root or the hub above it; for a library, its hub
or hubs) and, for a library, the families it serves (`families`), and the repositories that need a
note; each hub's `catalog/papers.toml` lists its papers. The nodes above a paper are its hub, the
hubs above that one, the root, and the libraries it uses with the nodes above them.

What may require what:

- A paper's repository requires, always, at the train's pins (Section 5), the root library and the
  libraries of the hubs above it. It also requires the libraries it uses, of other hubs or under
  its hub (`uses` in its catalog entry): a paper of the stochastic block model requires
  `NetworkScience` and `NetSciCommunityDetection`, and the library of a family whose code it uses,
  if it names one in `uses`. It requires too the repositories of the papers whose results its proofs use
  (`builds_on`), in any hub.
- A hub's library, or a library under one hub, requires the root library and the libraries of the
  hubs above it. A library under several hubs requires the root library and, of the libraries of
  the hubs above it, those that its code imports: requiring them all would make each of its papers
  require the libraries of hubs it is not in. Each may require another hub's library, or a paper's
  repository that is not below it.
- No library requires a repository below it: a hub cannot require its own papers, its sub-hubs or
  its libraries, a library cannot require the papers that use it, and nothing can require the
  root's dependents.
- Requirements never form a cycle. `scripts/status.py check` checks the pins, that each repository
  requires the libraries that this section asks of it, that no library requires a repository below
  it, and the module names.

## 2. Names

- **Repository** `lean4-<id>`, where `<id>` is the paper's id in its hub's catalog: the method's
  name in lower case when the paper names one (`louvain`, `ec-sbm`), otherwise first author and
  year (`karrer2011`), with a keyword when two papers would share it (`peixoto2014-hierarchical`).
  Ids are unique across all hubs. Each paper has a repository of its own: papers on one topic do
  not share one, and what they share goes to the lowest node above them (Section 4).
- **Root** `<Root>`, the catalog's `root`: the Lake package, and the directory that holds the
  repository's code. It is the method's name when the paper names one (`Louvain`), otherwise first
  author and year (`Newman2004`), with the id's keyword when there is one (`Newman2004Modularity`).
  The root follows the id: a repository whose id changes takes the root of its new id, and its
  code, its namespaces and its Palomar submission follow. No two repositories share a root. A hub's
  package names its library (`NetSciCommunityDetection`).
- **Library.** A library's repository is `lean4-netsci-<family>`, after the family it serves
  (`lean4-netsci-belief-propagation`). Its package, which names its library, is the family's name
  in upper camel case (`BeliefPropagation`), with the prefix `NetSci` when that name is the root of
  a paper's repository (a library of the family of the Louvain method would be `NetSciLouvain`,
  since `Louvain` is the root of lean4-louvain).
- **Paper** `<Paper>`: the name of the paper's directories (`palomar/<Paper>/`, `docs/<Paper>/`),
  of its namespace and of its Palomar submission. It is the root, unless the entry states another
  in the optional field `paper`, when the maintainer wants another name.
- **Uniqueness.** A `paper` that an entry states is a capitalized Lean identifier, unique among the
  papers of all hubs, and is not the root of another repository: the modules `<Paper>.Challenge`
  and `<Paper>.Solution` would otherwise be under that root. It may be its own repository's root,
  which is the default. `scripts/status.py check` checks all of this.
- **Namespaces.** The paper's library is in the namespace `<Paper>`, the Challenge's theorems in
  `<Paper>Challenge`, the results the paper cites in `External.<Src>`, and general mathematics in
  Mathlib's namespaces. Namespaces do not follow directories (the skill's
  `references/lean-project.md`, Section 2).
- **Modules.** Every module of a repository is in its root's directory, `<Root>/`, except the
  modules of its Palomar submissions: `<P>.Challenge` and `<P>.Solution`, in `palomar/<P>/`, where
  `<P>` is the paper's `<Paper>` (by default the root, so that these names are under the root too)
  or the name of an addition with a Challenge of its own, which follows the rules of `paper`. No
  repository has a top-level `Basic`, `External`, `Challenge`, `Solution`, `MainResults` or `Defs`:
  Lean module names are global, and the repositories of the collection import one another.
- **Labels.** Docstrings carry the paper's TeX labels as the skill says
  (``**Theorem 1.2** (`thm:main`).``). A result of another repository restated in
  `<Root>/External/` carries the label of its row in that repository's routes file,
  prefixed with that repository's id (``(`karrer2011:eq:4`)``), so that it cannot collide with this
  paper's labels.

## 3. Layout of a paper's repository, and of a hub

A paper's repository has the skill's layout (`references/lean-project.md`, Sections 2 and 3), with
the root `<Root>` for the skill's `ProjectName` and the paper `<Paper>` for its `PaperName`, which
is the root unless the entry names another. `scripts/new_paper.py` creates the files marked
*scaffold*, and the links to the private files (Section 7); the skill writes the rest.

```text
README.md                         scaffold: a stub; rewritten in the skill's Phase 8
LICENSE                           scaffold: Apache-2.0
lakefile.toml, lean-toolchain,    scaffold: on the train (Section 5), with the libraries below
  lake-manifest.json
.gitignore                        scaffold: ignores .lake and the private files (Section 7)
<Root>/Basic/                     general mathematics, in Mathlib's namespaces; scaffold: README.md
<Root>/External/<Src>/            cited results, namespace External.<Src>, each with a README.md;
                                  scaffold: <Root>/External/README.md
<Root>/Defs.lean                  scaffold: every definition the Challenge uses, between the sync
                                  markers
<Root>/<Section>/…                the paper's library, in the namespace <Paper>, by section
palomar/<Paper>/Challenge.lean    scaffold: module <Paper>.Challenge, the statements of record, in
                                  the namespace <Paper>Challenge; imports only Mathlib
palomar/<Paper>/Solution.lean     scaffold: module <Paper>.Solution, their proofs; the library's
                                  entry point
palomar/<Paper>/comparator.json   "challenge_module": "<Paper>.Challenge",
                                  "solution_module": "<Paper>.Solution"
palomar/<Paper>/formalization.yaml
docs/<Paper>/                     REPORT.md, CREDITS.md, paper_routes.tsv, route_differences.tsv,
                                  numerics/ if any
scripts/                          Audit.lean and the skill's other tools
.github/workflows/                lean_action_ci.yml (scaffold: it builds; the skill adds its
                                  checks); palomar_preflight_<paper>.yml (the skill's Phase 9)
```

For example, the repository of Louvain (Blondel et al. 2008), as a paper of its own, would have
`Louvain/Basic/`, `Louvain/External/`, `Louvain/Defs.lean`, `Louvain/<Section>/`,
`palomar/Louvain/` (the modules `Louvain.Challenge` and `Louvain.Solution`) and `docs/Louvain/`,
with the library in the namespace `Louvain` and the Challenge's theorems in `LouvainChallenge`.

The lakefile has two libraries, both default targets: `<Root>` (`globs = ["<Root>.+"]`), then
`Palomar` (`srcDir = "palomar"`, `roots = ["<Paper>.Challenge", "<Paper>.Solution"]`). `Palomar`
is declared last: Lake gives a module to the last library whose patterns match it, and the glob
`<Root>.+` matches `<Root>.Challenge` and `<Root>.Solution` too. Declared first, `Palomar` loses
them, and `lake build <Paper>.Solution`, as Comparator runs it, looks for them in `<Root>/` and
fails. `scripts/status.py check` fails on a library declared after `Palomar` whose patterns match
one of its modules. Lake also fails on a glob whose directory, or a root whose file, does not
exist: the scaffold creates each.

The skill's layering holds, and is checked in review: `<Root>/Basic/` imports only Mathlib;
`<Root>/External/` imports Mathlib, `<Root>/Basic/` and the libraries this repository requires;
the paper's library imports anything below it, and nothing in `Basic/` or `External/` imports it;
`<Root>/Defs.lean` and the Challenge import only Mathlib. Where the skill's tools and CI name
`ProjectName` and `PaperName`, use `<Root>` and `<Paper>`.

The audit, `scripts/Audit.lean`, imports with `import all` every module of `<Root>/` and the
Solution of each submission, never a Challenge. It covers the repositories that this one requires
too (its `import all` lines include their modules, and CI builds their libraries first), so that one
run checks every axiom that a result depends on.

Every repository of a paper has this layout, with no exception. To bring a repository to it, move
its files with `git mv` and rename its modules by their exact names.

A hub has its library under `<Package>/` (with a README that says what is there and why), its
catalog `catalog/papers.toml`, its README (whose tables `scripts/status.py` generates from the
catalog), and, for a field with formalized papers, an overview of the field in `docs/`. A library
has the same but the catalog, and a README written by hand, which names its family, the hubs it is
under and the papers that use it. Neither holds a paper, so none of a paper's files: no Palomar
submission, routes or audit of a paper. In its library, general mathematics is in
`<Package>/ForMathlib/`, in Mathlib's namespaces, and imports only Mathlib, the libraries above and
`ForMathlib/` itself; the results of a cited source are in `<Package>/External/<Src>/`, in the
namespace `External.<Src>`, each with a README; and the rest is in the namespace of the package
(`NetSciCommunityDetection`) or in the root's (`NetworkScience`), which a
declaration keeps when it moves up to the root or down from it, never in a paper's.

## 4. Where code goes

The rule: **a definition or result goes to the lowest node above every repository that uses it.**
The nodes above a repository are those of Section 1: for a paper, its hub, the hubs above that one,
the root, and the libraries it uses with the nodes above them. A family's library is above each
paper of the family, in whichever hub, once the paper uses it: what only the papers of one family
use goes to that family's library, not to the root, even when those papers are in several
catalogs.

Who uses it counts the papers to come: a node keeps what a family of another hub's catalog needs
(`needed_by` in `collection/foundations.toml`), so that code does not move down only to move back
up when that family's first paper starts.

| What | Where |
| --- | --- |
| A result of this paper | this repository |
| What two papers or more of one family use, in one hub or in several, when the family has a library | that library; the papers name it in `uses` |
| What two papers or more of one hub use, or papers of a hub and of its sub-hubs | the library of the lowest hub above all of them |
| What papers of hubs that have no hub above them all use, with no family library above them all, or a definition or result that textbooks state | the root library, `NetworkScience`, acknowledged to its source |
| General mathematics | `<Root>/Basic/` while one repository uses it; once two do, `NetworkScience/ForMathlib/`, or the `ForMathlib/` of a family's library when only that family's papers use it; later Mathlib |
| A result of a source outside the catalogs that the paper cites | `<Root>/External/<Src>/`, unless a repository of the collection formalizes it already: then require that repository and prove this statement from its theorem. A repository outside the collection that formalizes it (`vltanh/lean4-shannon1948`) serves the same way, required by hand at a commit, when its Lean and Mathlib are the train's |
| A result of a paper of a catalog whose repository does not exist yet | `<Root>/External/<Src>/` (or the `External/<Src>/` of the lowest node above its users), stated in the source's terms and proved (the skill's Stage 2). Note it in that paper's entry (`covered_by`), so that its repository starts from it |
| A result of a paper of a catalog that is formalized, on the train | require its repository (Section 6) |

A paper's theorem that several repositories use is a foundation (the number of simple graphs with
given degrees and edge counts between blocks, which the likelihoods of the stochastic block model
and the samplers of graphs with given degrees both use): it goes to its home
like any other shared result, acknowledged to the paper, and the paper's own repository imports it
and reports it as formalized there. When a second repository needs something that lives lower, move
it up: to the lowest node above both, under that node's names, leaving deprecated aliases for the
old names. Code also moves down, when a node holds what only the repositories below one node under
it use and no family of another catalog needs: it keeps its names, so that its users change only
their imports, and the node it leaves deletes it in the same train move, since no alias can point
down (docs/WORKFLOW.md, Section 6). A library for a family is created when the papers of one
family, in one hub or in several, share code that the other papers of their hubs do not use. The
maintainer decides (Section 8).

Before defining anything, search Mathlib, the root library, the libraries of the hubs and the
libraries above this repository, and the repositories that this one requires, in their pinned
sources under `.lake/packages`. Do not define a second version of a notion the collection has. When
the paper's definition differs, state the paper's in its own terms and prove the bridge (the skill's
principle "Representation choices need bridges"). [`collection/foundations.toml`](../collection/foundations.toml) lists what the libraries
hold and lack, and where each missing foundation belongs. Building a foundation that several papers
need is worth proposing to the maintainer in its home from the start, rather than inside one
paper's repository. The maintainer decides.

The Challenge is the exception to reuse: Palomar accepts only Lean, Mathlib, Tau Ceti and CSLib in a
Challenge's imports. So `<Root>/Defs.lean` restates in Mathlib's vocabulary every definition that
the Challenge needs, between the sync markers, even those that a library of the collection has, and
the library proves that the two agree.

## 5. Versions: the train

Repositories that require one another must share one Lean and one Mathlib release, and one commit
of each library of the collection: the root's, the hubs' and the libraries'. The train is the
`[train]` table of the registry: the Lean and Mathlib release, and in `[train.pins]` the commit of
each library (`NetworkScience`, `NetSciCommunityDetection`, `NetSciNetworkGeneration`, …).

- A new repository uses the train, not the newest Lean release (which the skill's Phase 0 would
  otherwise choose). It gets the train from `scripts/new_paper.py`.
- A paper's repository is created when its formalization starts, not before
  (docs/WORKFLOW.md, Section 2): every repository moves with the train, and one that waits for its
  turn would move each time with nothing in it.
- Requirements are pinned by full commit hash (Mathlib by its release tag). To move one pin, run
  `lake update <Package>` alone, so that Mathlib's pin does not move.
- A library's commits that change no Lean file (its catalog, its documents) do not move its pin.
- No repository leaves the train alone. The train moves as a whole: the root first, then each hub,
  a hub before its sub-hubs, then each library after its hubs and after every library it requires
  (docs/WORKFLOW.md, Section 7).

## 6. Requiring another repository

- Require a paper's repository at the `commit` of its catalog entry, at which it builds and passes
  its audit. While both are local and unpublished, require it by that commit anyway: the scaffold
  seeds `.lake/packages` with a local clone, and the repositories are then pushed upstream first.
- Each result of the other repository that this paper's proofs use is stated in
  `<Root>/External/<Src>/`, in its source's terms, and proved from the other repository's
  theorem, as the skill does for a package it requires (`references/separate-packages.md`,
  Section 4). The report counts it as a cited result, proved, and names the repository and the
  theorem.
- Use what the repositories that this one requires state already: when one of them restates a
  source's result in `External.<Src>`, prove from that restatement instead of restating it again.
  `External.<Src>` is one namespace across the collection, so two restatements under one name stop
  the two repositories from being imported together.
- Its row in `docs/<Paper>/paper_routes.tsv` has `proved = 0` and the prefixed label of Section 2.
- When this paper's `builds_on` changes, update its hub's catalog.

## 7. Private files

Every repository of the collection is public-facing: the root, the hubs, the libraries and the
papers'. What the skill keeps out of git is private, and stays outside the repository:

| Path in the repository | Holds |
| --- | --- |
| `notes/` | the working notes: the Phase 0 configuration, the inventory, the run log, the TeX source, the follow-up papers (the skill's Phase 8), drafts and scratch |
| `.vscode/` | the editor's settings |
| `CLAUDE.md` | the agent's instructions for the repository |

Each is a symbolic link to a private location, ignored by the repository's `.gitignore` with no
trailing slash (`/notes`, not `/notes/`: a pattern with one does not match a link). The skill's
untracked `notes/` is this folder.

- Never commit them, and never put notes on a branch: visibility applies to every branch.
- Nothing committed (code, comments, documents, commit messages, pull request descriptions) says
  where the private files are kept, says what they hold, or quotes them.
- Plans and decisions that are not public yet, and repositories that are private, belong with the
  private files, not in the registry or a catalog. The tools merge a private overlay for local
  checks; the READMEs, which are public, are generated without it.

## 8. Publishing

Repositories are created in the GitHub organization
[formal-network-science](https://github.com/formal-network-science), whose profile
(`profile/README.md` in its repository `.github`) lists the root, the hubs and the libraries: a new
hub or library is added there. Its site, <https://formal-network-science.vltanh.me/> (repository
`formal-network-science.github.io`), reads the registry and the hubs' catalogs from GitHub, so a
change to their fields is a change to the site.
Creating a repository, pushing, changing its visibility, opening or closing pull requests, running
Palomar's preflight and submitting to Palomar each need the maintainer's explicit permission, and
permission for one is not permission for another (the skill's Rules). Push in the order of the
requirements, upstream first, so that every pinned commit exists when a repository that requires it
is pushed. Each paper is a Palomar submission of its own.

A repository's description on GitHub has one of these forms, with no count of anything:

- a hub: `<its title> in Lean 4: a hub of <methods or theory>, with its shared library <Package>
  and its catalog of papers` (a sub-hub: `a sub-hub of <its hub>`);
- a library under one hub: `<its title> in Lean 4: a library under <its hub>, <Package>, for what
  only some of its papers share`; under several hubs: `<its title> in Lean 4: a library under <its
  hubs>, <Package>, for what only the papers of one family in them share`;
- a paper: `Lean 4 formalization of <the authors in full> (<year>), "<the paper's title>"`, with `,
  in progress,` after `formalization` while it is.

The README of a paper opens the same way: its first sentence names the authors in full, the year, the
title in quotes and the venue, and says that it is a Lean 4 formalization.

## 9. When a paper is done

When the skill's completion gates are met:

1. In its hub's catalog, set the entry to `status = "formalized"` with `commit = "<full hash>"`,
   correct its citation, and complete its `builds_on`. Update `covered_by` of the papers whose
   results it formalized in passing.
2. Run `python3 scripts/status.py readme --write` and `python3 scripts/status.py check` here, and
   commit the hub.
3. What another paper will need moves to its home (Section 4).
4. Repositories that formalized this paper's results in their `<Root>/External/` may now require
   it instead. This is optional: what they prove is already proved.
