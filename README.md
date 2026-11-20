# ReLU quadrature by model counting

Lean 4 formalization of Theorem 1 (`thm:quadrature`) and Lemma 2 (`lem:circuit`)
from the [quadrature manuscript](relu_quadrature_benchmark/relu_quadrature.tex).
The paper's [Python implementation and examples](relu_quadrature_benchmark/)
are included. This repository contains only the quadrature project.

The two main results are
[`quadrature_by_one_count`](ReLUQuadrature/Frozen/Quadrature.lean)
and [`exact_grid_circuit`](ReLUQuadrature/Frozen/ExactCircuit.lean).
They include the source's uniform construction and runtime claims. The exact
counting oracle and its cost bounds remain explicit assumptions, as in the
paper. All Lean proof files compile without `sorry` or custom axioms; the two
main theorem closures use only `propext`, `Classical.choice`, and `Quot.sound`.

## At a glance

| Measure | Count |
| --- | ---: |
| Lean files | 379 |
| Non-comment Lean code lines | 37,231 |
| Theorem declarations, including helper lemmas | 2,023 |
| Definitions (`def`) | 947 |
| Structures and inductive types | 78 |

These counts cover all tracked `.lean` files, including the root import file.
The declaration counts include public and private declarations; all proof
lemmas in this project use Lean's `theorem` keyword.

## Build and verify

Requires Linux or WSL, Git, Bash, `flock`, elan, and Python 3.12 or later.
Lean 4.36.0 and Mathlib are pinned by `lean-toolchain` and
`lake-manifest.json`.

```sh
lake exe cache get
./scripts/verify
python3 scripts/relu_quadrature_tests.py
```

`./scripts/build` builds the full library. The verifier builds it, then checks
the axiom closures of both main theorems. The Python script independently
checks the supplied examples and bounded arithmetic, circuit, and CNF cases.
The native `pyganak` counter was unavailable in the development environment;
these checks are not a universal formal proof of Python execution.

```lean
import ReLUQuadrature
#check Autoformalization.ReLUQuadrature.quadrature_by_one_count
#check Autoformalization.ReLUQuadrature.exact_grid_circuit
```

No project-wide license for the proofs or manuscript has been specified.
