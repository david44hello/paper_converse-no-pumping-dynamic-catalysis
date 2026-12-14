# The free-period converse no-pumping theorem

Which linear constraints on average output survive every periodic switching sequence? **It suffices to test words with at most r+1 holds**, where r is the dimension of the smallest subspace containing a reference equilibrium and invariant under all the generators.

Lean proves the free-period part of [Theorem 2.1](https://doi.org/10.5281/zenodo.25169471) for finite-state continuous-time dynamics with linear vector outputs. The generators conserve mass, and their exponential transition matrices have strictly positive entries at every positive time. Every nonempty word has a unique periodic probability state.

The theorem constructs a stationary reference probability and a normalized Poisson potential. For every vector x in the invariant space, form Cᵤx − mass(x)c − H(Qᵤx). Here mass(x) is the sum of the coordinates, c is the static mean, H is the potential, and Cᵤ and Qᵤ are the output map and generator at setting u. These residuals span exactly the directions of the affine hull of the period averages. The same directions arise using only the short words above.

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

This comparison allows the total period to vary. The fixed-period refinement, the separate scalar reformulation, convex synthesis, replica hierarchy and catalytic applications are outside the comparison. The [supporting library](lean/DynamicCatalysis/Paper/Statements.lean) includes separate deductions under explicit hypotheses.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
