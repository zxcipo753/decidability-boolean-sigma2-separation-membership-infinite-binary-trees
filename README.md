# Decidability of $\mathcal{B}(\Sigma_2[<])$ Separation and Membership for Regular Languages of Infinite Binary Trees

Qian Peng and Peiwei Wu · December 30, 2026  
Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

Given regular languages $P$ and $N$ of full infinite binary trees, can a finite Boolean combination of existential–universal sentences accept every tree in $P$ and reject every tree in $N$? The paper gives a decision procedure and constructs a formula whenever one exists. Taking $N$ to be the complement of $P$ gives a membership test and a defining formula in the positive case.

The input parity or Rabin automata can distinguish the left and right children. The formulas use letter predicates, equality and strict ancestry.

## Reading the proof

- Section 1 gives four trees on which both directed separation tests fail, although two Boolean coordinates suffice.
- Sections 2–4 turn nonseparability into the existence of a finite table. Each row records two run requirements and a bound on finite patterns. Maximal simultaneous demands synchronize the cuts. Alternating chains force a pair with the same theory.
- Sections 5–6 fold the strongly connected components of a finite tree grammar and test for missing displays by a positive cost WMSO formula on one tree. Equation (12) reduces each side of a row to a published domination decision.
- Section 7 gives a 27-row certificate for the even and odd depths of a unique red point. Section 8 explains what the program checks.

The [companion preprint](https://github.com/zxcipo753/decidability-sigma2-separation-membership-infinite-binary-trees) by Q. Peng and P. Wu, *Decidability of Sigma_2[<] Separation, Membership, and Covering for Regular Languages of Infinite Binary Trees* (December 2026, commit [f8f9cc6](https://github.com/zxcipo753/decidability-sigma2-separation-membership-infinite-binary-trees/commit/f8f9cc675aeed8a2157662b4658323f481acedd0)), treats directed separation for $\Sigma_2[<]$ and $\Pi_2[<]$, finite $\Sigma_2[<]$ covering, and $\Delta_2[<]$ membership. The Boolean decision proof here is self-contained apart from published results.

## Reproduction

From the repository root, verify the distributed files before rebuilding the PDF.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

Run the finite checks with Python 3 and its standard library.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

The program computes fixed-budget comparisons on regular unfoldings, checks finite cuts and maximal positive demands, and tests grammar folding, finite displays and the parity example. The general algorithm and its termination are proved in the paper. The program does not implement a general separation solver.

Build the paper with [Tectonic](https://tectonic-typesetting.github.io/). To preserve the distributed PDF and its checksum, write the new build to a separate directory.

```sh
mkdir -p ../build
tectonic -X compile main.tex --outdir ../build
```

## License

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
