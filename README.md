# Deciding $\mathcal{B}(\Sigma_2[<])$ Covering and Separation for Regular Languages of Infinite Binary Trees

Qian Peng and Peiwei Wu · December 30, 2026  
Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

## What the algorithm decides

Given a regular language $P$ of full infinite binary trees and a finite list $N_1,\ldots,N_\ell$ of regular languages, can finitely many Boolean combinations of existential–universal tests cover $P$ if each member must miss at least one $N_i$? The avoided index may depend on the member. The input parity or Rabin automata may distinguish left from right. The tests use only letters, equality and strict ancestry.

The algorithm decides this question and synthesizes a cover with the fewest members, which can be chosen pairwise disjoint. With no negatives, only the empty family is eligible, so the answer is yes exactly when $P$ is empty. With one negative, the union of a cover separates $P$ from that negative. Using the complement of $P$ gives membership and synthesis of a defining formula.

**v1.1.0** extends the separation and membership result to arbitrary finite lists of negatives, with a common table for all the input automata. The proof also gives minimum-cardinality synthesis by testing sublists. The [original release](https://doi.org/10.5281/zenodo.25808183) was titled *Decidability of $\mathcal{B}(\Sigma_2[<])$ Separation and Membership for Regular Languages of Infinite Binary Trees*.

## Reading the proof

- Section 1 gives two covering instances with identical pairwise separation answers and different covering answers. For every block budget $b$, a separate four-tree example uses a modified cone at depth $d$ with $2^d>b$. These witnesses rule out a single existential–universal separator in either direction at that budget. The same two Boolean coordinates work for all budgets.
- Sections 2–4 show that covering fails exactly when, for each budget, some truth vector is shared by all the languages. The vector and its representatives may depend on the budget. Each table row records one run requirement per language and a bound on finite patterns. Maximizing demands jointly aligns the cuts. A constant stretch of a cyclic chain visits every language.
- Sections 5–6 construct finite displays by folding tree grammars. Testing a row uses weak cost monadic logic on one tree at a time. A search for a passing table and a search for formulas decide covering. At most $2^\ell$ calls to this decision procedure suffice to minimize the number of members.
- Section 7 gives a 27-row certificate for the even and odd depths of a unique red point, with forbidden lists generated from patterns of at most three vertices. Section 8 describes the scope of the checks.

The [companion paper by Peng and Wu](https://doi.org/10.5281/zenodo.25807303) treats directed separation, finite $\Sigma_2[<]$ covering and $\Delta_2[<]$ membership. Its same-level reduction goes from directed separation to specially constructed Boolean instances. Its fixed-budget comparison, marked-depth lower bound, witness cuts, finite menu of continuations and cost tests motivate the present construction. Here simultaneous cut choices and pattern bounds support a cycle of runs for arbitrary Boolean covering inputs. The proof uses no decision result from the companion paper.

## Reproduction

The five-file source checkout includes the manuscript, program, README and citation metadata. The finite checks need only Python 3 and its standard library. Run them from this directory.

~~~sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
~~~

The program compares the minimum-cover construction with direct enumeration on three vectors for all 37,448 instances with zero to four negatives. It also checks the two red-point examples on infinite regular unfoldings, monotone chains, cuts, maximal demands, grammar folding and displays. The parity example has 646 join executions on 608 distinct `(k, parity, row, start, n, at)` inputs. One numerical row serves both the red terminal and a context, accounting for the repeated executions. The separate long-gap check includes the sharp counting threshold. The program compares both parity bounds with their forbidden lists and the fixed points over all depths on 2,780 terms through size four.

These are finite regression checks. The paper proves the infinite-tree algorithm and its termination. The program does not implement a general covering solver or the cost-automata decision procedures.

A complete release archive also contains `main.pdf` and `SHA256SUMS.txt`. In that archive, check the distributed files before rebuilding. This step does not apply to a source-only checkout.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
~~~

To build from either distribution, compile the self-contained source with [Tectonic](https://tectonic-typesetting.github.io/) in a separate output directory so that the distributed files stay unchanged.

~~~sh
mkdir -p ../build
tectonic -X compile main.tex --outdir ../build
~~~

## License

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
