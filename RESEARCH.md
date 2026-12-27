# Erdős #120 — the similarity problem

## Target (27 December 2026)

For each infinite $A\subseteq\mathbb R$, is there a Lebesgue measurable
set $E$ of positive measure such that for every $s\ne0$ and every $x$
some $a\in A$ satisfies $x+sa\notin E$? A counterexample would require
one infinite $A$ such that every positive-measure set contains a copy.
The prize listed is $100. The general question is open.

- [Erdős Problem a Day](https://erdosproblemaday.com/problem/120),
  [teorth](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml),
  [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/120.lean).
- [Geometric case, exposition](https://arxiv.org/abs/2611.02454)
  and [Jiang and Xi](https://arxiv.org/abs/2610.11449) for adjacent
  ratios bounded below. A finite tree routes each spatial point to one
  leaf. The covering test counts the dilations distinguishable at the
  resolutions of a single child subtree.
- [Kovač](https://hexagonmath.org/2610.00176v1) and
  [Kawane](https://erdosproblemaday.com/submission/farazx) treat
  certain supergeometric blocks. The criterion involving
  $o(m\log\log m)$ logarithmic span fails on $a_j=2^{-2^j}$.
- [Kulkarni and Mora Cuéllar](https://arxiv.org/abs/2611.15734)
  restrict exceptional dilations. The target quantifies over all of them.
  A [27 December submission](https://erdosproblemaday.com/submission/wbsvsh)
  treats sets with common gap scales, such as symmetric Cantor sets.

- [Ganz, 21 December](https://hexagonmath.org/2612.05234v1) treats sums of
  two arbitrary infinite sets. A row-dependent frequency is chosen among
  finitely many labels. The shifts within rows must agree across rows.
  If an infinite sequence were universal, applying universality a second
  time at row centers would generally give *different* dilations in
  different rows. Section 7 makes clear where the common shifts enter.

## Digit experiment and the failed covering argument

Take $b\ge 2$ integral. Let $N_i$ be strictly increasing positive integers
with distinct positive differences. Put $a_i=b^{-2N_i}$ for $i\ge0$.
The motivating example is $b=2$, $N_i=2^i$. In $[0,1]$, observe the
first $m$ values of $\lfloor z/a_i\rfloor\bmod b$. The frequency $1/a_i$
sees the common shift $t$ at $z+t a_i$. I tried to exploit this diagonal
by assigning decisions at these frequencies. The following obstruction
allows an arbitrary predicate on the whole observed word.

**Finite observations, infinite copy.** If the predicate accepts more
than half of the $b^m$ words, some accepted $z\in[0,1]$ and one
$1\le t<2$ have $z+t a_i$ accepted in $[0,1]$ for every $i\ge0$.
This is a limit on the choice of tests. A general measurable set can
depend on additional digits. The full question in either direction
remains open here.

1. An accepted word $x$ is viable if for every $i<m$ there is an
   accepted $y_i$ agreeing before $i$ with digit $x_i+1\bmod b$ at $i$.
   Map a nonviable word to the rejected word obtained by incrementing
   one failed digit. This map is injective. For two equal images made
   at $i<j$, the second original word would supply the missing completion
   at $i$. At equal indices invert the increment. Thus at least
   $2\,\#A-b^m$ accepted words are viable for an accepted list $A$.
2. For *any* such $x,y_i$, take

   $$z=\sum_{k<m}x_k a_k,\qquad
     t=1+\sum_{j<k<m}((y_j(k)-x_k)\bmod b)\,a_k/a_j.$$

   In row $i$, the second sum contributes to position $N_l$ exactly
   when $N_i+N_k-N_j=N_l$. By distinct positive differences this
   requires $i=j$ and $l=k$. The term $a_i$ increments the diagonal.
   Later rows $i\ge m$ leave the observed word unchanged. In each of
   the three expansions of $z+a_i+(t-1)a_i$, earlier slots contribute
   multiples of $b$ at the inspected slot. The later ones contribute
   strictly less than $(b-1)/(b^2-1)\le1/3$, so there is no carry.
3. Lean 4.36.0 and Mathlib v4.36.0. Run `lake exe cache get` and
   `lake build`. The declarations `stalled_bound`, `powers_two`, `steer`
   and `copy_in_mask` compile with only the three standard axioms.
   The [first independent review](https://app.devin.ai/sessions/cd06f5f0d8d34ccc84c830dd4b3af630)
   checked the finite theorem and identified a related result on the
   interpolation step. [Hare and Ramsey, Prop. 2](https://doi.org/10.4064/cm130-1-4)
   give a Kronecker approximation bound for the powers of an integer.
   Applying it to the powers of $b^2$ gives the common multiplier for
   the single-increment version. The reviewer also proposed the exact
   threshold below and supplied the compact counterexample.

Run `python3 experiments/phase_words.py` for the exact arithmetic
check. In base 2 with four observed slots the script enumerates all
65,536 acceptance rules and constructs 183,600 witnesses (one per
viable accepted center word for each rule). The largest list having
no viable word has size 8. This computation tests the explicit
construction. The counting bound does not assert necessity for a real
copy with arbitrary carries.

## The sharp threshold for normalized copies

In the same setting, require an accepted center and all rows in the mask,
with $1\le t<2$. The largest size of a list avoiding this is

$$F_m=(b^m-(b\bmod 3)^m)/3.$$

The formal statement is `Erdos120.sharp_threshold`. For $b\ge3$, the
two possible diagonal increments are 1 and 2. A prefix with an accepted
completion for one of the two choices at each index can be realized
simultaneously. The new proof interpolates the center as well as the
multiplier using half-open real intervals. The unit gap between two
levels can occur at most once. If a jump of 2 is needed just before
such a gap, use $14/9\le t<17/9$ and fractional parts in $[0,1/9)$ and
$[4/9,7/9)$ for jumps 1 and 2 respectively. Otherwise use
$4/3\le t<5/3$ and $[0,1/3),[2/3,7/9)$. A fractional part below $7/9$
leaves room for all later rows. In base two, moving the sparse center
up by $\delta=a_m/6$ and taking $t=2-\delta$ keeps every word.

In the prefix tree, a first digit with both successors empty needs two
distinct empty digits. The remaining occupied digits must have avoiding
suffixes. If there are $u$ such isolated digits the bound is
$u b^{m-1}+(b-3u)F_{m-1}$. It is attained by accepting all suffixes at
$0,3,\ldots,3\lfloor b/3\rfloor-3$ and recursing on the last
$b\bmod3$ digits. The selected digit stays below $b$ after either
increment, preventing a carry into an earlier slot.

The [second independent review](https://app.devin.ai/sessions/7d9b7e8042674447b94ab7f696949364)
checked both directions of the threshold and both auxiliary obstructions.
It supplied the literal formulation and scope tests. The center condition
is automatic. The rows converge to $z$ from above, so every observed
floor eventually agrees with the one at $z$, simultaneously since $m$
is finite. See `Revision120.maximum_without_center`. Positive levels
matter. Taking $N_i=2^i-1$, $b=2$ and accepting just the one-digit word
1 gives the singleton mask $\{1\}$, contradicting the formula if zero
levels are permitted. A negative multiplier also invalidates the argument
forcing membership of the center. Both checks are in `Contrastes120`.

All 16 main axiom queries and 10 in the two supplements returned only
`propext`, `Classical.choice` and `Quot.sound`. The full replay
`lake env leanchecker --fresh Erdos120` passed independently twice.
An earlier invocation with several modules together exited with code 139.
The individual replays succeeded. No cause was established for that crash.

The exact arithmetic check `python3 experiments/two_digits.py` eliminates
the fractional part of a scaled center from the floor constraints and
searches accepted lists without using the prefix criterion. For $m=2$
and $N_i=2^i$ the maxima are $0,3,5,7$ in bases $2,3,4,5$.

The independent review supplied `experiments/masks.cpp`. The run with
undefined-behavior checks reproduced the reviewer's exact output. With
three observed ternary digits, all $2^{27}$ masks are tested per pattern.
The initial levels $(1,2,4,8)$ and $(1,3,4,8)$ each have 15 maximizers
of size nine. The consecutive levels $(1,2,3,4)$ have 36 maximizers of
the same size even though 1,176 of 5,832 row prescriptions fail with
the specified tail. This finite observation leaves open how repeated
differences affect the maximum in general.

A [previous obstruction for the doubly exponential pattern](https://isitsolved.com/journal/2611.00203/erdos-120-for-the-doubly-exponential-pattern-restricted)
concerns periodic dyadic holes with summable densities and polynomial
complexity at small scales. Priority for the finite formula is unestablished.

## Where the extension fails

1. A correction at $N_k-N_j$ affects other rows at $N_i+N_k-N_j$.
   Reading such positions can duplicate a difference. At levels
   $1,2,3$ in base eight accept a word $pqr$ when $p\in\{1,2\}$
   implies $q=0$, and $q\in\{1,2\}$ implies $r=2$. The list has a
   majority and $000$ has separate accepted completions. For any
   center displaying $000$, the two rows at the first two levels would
   force two residues 0 and 2 from the same shift, with a difference
   of at most one before reduction. The formal result
   `Collision.obstructed` concerns these centers only. The same mask admits
   $z=195/4096$ and $t=1$ by `Contrastes120.collision_has_copy`.
   The necessity of distinct differences for the global maximum is open.
2. With $b=2$ and $N_i=2^i$, the compact set
   $([0,63]\cup[160,167]\cup[192,255])/256$ has measure $133/256$.
   For every real center and $1\le t<2$ one of rows 0, 1 and 3 lies
   outside it. This follows by checking the 27 interval choices,
   formalized in `NormalizedCounterexample.majority_counterexample`.
   The untrimmed example $[0,1/4)\cup[5/8,21/32)\cup[3/4,1)$
   has measure $17/32$ and excludes $z,z+t/16,z+t/4$ simultaneously.
   Both sets have interior and admit arbitrarily small copies. The compact
   example admits the whole sequence at $z=0$, $t=1/2$. Its first three
   rows also fit with $z=-1/256$, $t=1$.
3. `Contrastes120.small_scales` proves that **every** nonempty mask under
   these hypotheses admits all sufficiently small positive multipliers
   at one center. A finite mask cannot witness full avoidance.

## Next step

The mask theorem bounds what a particular test can achieve for a
fixed range of dilations. To settle the full problem by exclusion,
one would need to block every center across scale ranges at a total
cost compatible with keeping positive measure. In particular, repeating
the compact example on independent digit blocks retains at most
$(133/256)^k$ after $k$ copies of the restriction. A viable alternative
would require a summable sequence of deletion costs or a proof that the
deletions overlap sufficiently. This is the obstruction to this approach.
