# The Integrity Economy of the Cleaner Wrasse

Code for my DESE71019 Modelling and Simulation coursework (Imperial College London, 2026/27).

The report asks why businesses go corrupt and what keeps them honest. It explores the question with a game-theoretic model of a colony of cleaner wrasse (*Labroides dimidiatus*), the reef fish that run "cleaning stations" for client fish and are tempted to cheat them. The model uses evolutionary game theory (replicator dynamics) and is analysed with dynamical-systems tools: fixed points and their stability, bifurcations, hysteresis, ensembles and a chaos test. It is built up in four levels of increasing complexity.

## Files

| File | What it is |
|---|---|
| `CleanerWrasse.nb` | The Mathematica notebook.|
| `CleanerWrasse.wl` | The same code as plain text|
| `figures/` | The figures used in the report, as exported by the notebook. |

## Structure of the notebook

0. Shared definitions: the figure registry, the plot style, and the solvers (the module's RKF45, RK4 and Euler, plus an `NDSolve` wrapper).
1. Numerical methods check: accuracy, cost and conservation tests against problems with known answers.
2. Systems diagram.
3. Level 1: one colony, three competing forces (satiation, scarcity, audience); non-dimensionalisation, fixed points, hysteresis; interactive `Manipulate` version.
4. Level 2: who the customer is (residents, visitors, predators).
5. Level 3: three strategies (honest, cheat, tactful); proof that no cycles can occur, vertex stability, regime map.
6. Level 4: client numbers respond to the colony; slow–fast phase portrait, hysteresis in transparency, seasons and the chaos test.
7. Interventions (transparency, competition) and ensembles (1,000 parameter draws; random initial conditions); interactive `Manipulate` version of Level 4.
8. Export of all figures.

Every analytic result (fixed points, thresholds, eigenvalues) is checked against simulation in the cell that computes it.

