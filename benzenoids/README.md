# Reproducing the finite bounds

## Verification

Run the following commands in this directory. The first uses Python 3.10+ and its standard library only. It checks the explicit witnesses, the gate profiles, the wing matching polynomial, representative cases of the general formula and every stored P13 repeat.

```sh
python3 verify.py
```

To regenerate the census with two different algorithms, use a C++17 compiler and a POSIX shell. The script compiles into a temporary directory, compares both tables with the stored one, and compares the first implementation's entire list of repeated P13 keys with the stored list. A failed comparison exits with a nonzero status.

```sh
sh check.sh
```

To repeat the check against the [publisher's original ZIP](https://mdpi-res.com/d_attachment/mathematics/mathematics-14-03777/article_deploy/mathematics-14-03777-s001.zip), pass the unmodified archive as an argument to either command. The source archive is not redistributed. The code checks its SHA-256, reads the four text files directly and reconstructs the graphs from their carbon-only SMILES. All 2,220 polynomial comparisons for P03, P04, P05, P06 and P13 agree, including the 333 seven-ring records. This is a check of the source's full list, including its non-simply-connected cell sets.

```sh
python3 verify.py /path/to/supp_mat.zip
```

## Audit trail

- `census.cpp` uses symmetry reduction after each extension, Euler's formula for holes, scaled integer coordinates for corners and breadth-first distances.
- `independent.cpp` generates fixed polyhexes by Redelmeier growth, reduces by permutations and inversion of cube coordinates, flood-fills the complement, merges corners by disjoint sets and uses Floyd-Warshall distances.
- `census.txt` lists h, all free polyhexes, simply connected shapes, catacondensed shapes and distinct polynomial counts in both classes. The reference totals are [A000228](https://oeis.org/A000228), [A018190](https://oeis.org/A018190) and [A038142](https://oeis.org/A038142). Exact vector keys preserve multiplicities.
- `ties.txt` contains h, a within-layer P13 class ID, a representative shape and a second shape with the same P13. Each shape is a concatenation of axial cell coordinates. The independent Python path represents each corner by its three incident lattice cells. It compares all four distance signatures and uses a vertex-deletion recurrence to compute all matching coefficients.


## Related work

The proof guide discusses [the definitions and prior results](lean/family/README.md#scope-review-and-precedence). See the [preprint](https://www.alphaxiv.org/abs/2612.distance-polynomials-benzenoid-graphs) for the mathematical argument connecting cell enumeration to graph isomorphism.
