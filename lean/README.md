# The free-period converse no-pumping theorem

See [the paper](https://doi.org/10.5281/zenodo.25169471), Section 2.1, Theorem 2.1.

The [sole comparison](RegistryChallenge.lean) covers finite words of positive-duration holds. For conservative generators with strictly positive transition matrices at all positive times and arbitrary linear outputs, Lean proves periodic probability existence and uniqueness, constructs a stationary reference probability and a normalized Poisson potential, and identifies the affine hull through its direction space. At most r+1 holds suffice, where r is the dimension of the least common invariant space containing the reference probability.

The [guide](WHAT_TO_READ.md) explains the free-period proof and the 26 supporting declarations. Four supporting applications use explicit input structures. The comparison excludes prescribed periods, general measurable protocols, the separate scalar reformulation, convex synthesis and the other applications.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder. The solution and supporting library have none. The command checks axiom dependencies for 27 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
