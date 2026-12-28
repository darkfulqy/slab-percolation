# Exact finite checks

Run the three scripts listed in the [root README](../README.md) without Python optimization flags. Each uses integer or rational arithmetic and writes a small JSON file. Assertions check the finite examples.

- [slab_factor.py](slab_factor.py) tests the partition-function comparison on five graphs with 141,312 edge configurations and 300 parameter choices in total. Twenty comparisons also use direct spin summation.
- [quadratic.py](quadratic.py) tests the conditional second moment, the direction of Jensen's inequality and the disjoint-box comparison on two three-site columns, over 26,952 joint states.
- [cuts.py](cuts.py) tests 24,417 minimal cuts of five small grid boxes, including the square-adjacency condition used in the counting proof.

The units differ across the tests. None of them checks a thermodynamic limit.
