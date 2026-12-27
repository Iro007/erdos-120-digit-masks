# Normalized copies in finite digit masks

Ignacio Rosales · December 2026 · Lean 4.36.0

A restricted extremal problem motivated by [Erdős #120](https://erdosproblemaday.com/problem/120).
**The full similarity problem remains open.** It asks for a positive-measure
set avoiding all nonconstant affine copies of an arbitrary given infinite set.
Here the pattern, the observations defining the set, and the range of scales
are specified. Every nonempty mask below admits the whole pattern at all
sufficiently small positive scales.

## The maximum

Fix integers $b\ge 2$ and $m\ge 0$. Take strictly increasing positive integers
$N_0,N_1,\ldots$ with all positive differences distinct, for example $N_i=2^i$.
Put $a_i=b^{-2N_i}$. For any set $A\subseteq\{0,\dots,b-1\}^m$ define

$$
M(A)=\left\{u\in[0,1]:
 (\lfloor u/a_k\rfloor\bmod b)_{0\le k<m}\in A\right\}.
$$

**Theorem.** The maximum number of accepted words $|A|$ such that there
are no $z\in\mathbb R$ and $t\in[1,2)$ with $z+t a_i\in M(A)$ for every
$i\ge0$ is

$$
F_m=\frac{b^m-(b\bmod 3)^m}{3}.
$$

One multiplier works for the entire infinite pattern. The maximum is zero
in base two. In base five at length two it is seven. At length zero it is
zero, using the convention $0^0=1$.

The literal Lean statement is [`Revision120.maximum_without_center`](Revision120.lean).
It uses integer floors, an arbitrary set of words and `IsGreatest`. The two
clauses in [`Erdos120.sharp_threshold`](Erdos120/Extremal.lean) also give
an explicit extremal set and prove exact divisibility.

## Proof

**The center.** If all the translated points belong to the mask, their
limit $z$ lies in $[0,1]$. For each $k<m$ the floor at that slot is
eventually constant and equal to its value at $z$ because the points
approach from the right. One index suffices for all $m$ slots. Hence
$z\in M(A)$, including when $z$ is a cell boundary.

**Base two.** For any $x\in A$, write $c=\sum_{k<m}x_k a_k$ and take
$\delta=a_m/6$, $z=c+\delta$, $t=2-\delta$. At slot $k$, the earlier
digits contribute even integers, and the tail contributes less than
$1/3$. The term $2a_i/a_k$ is an even integer for $i\le k$ and at most
$1/2$ otherwise. The remaining correction $\delta(1-a_i)/a_k$ lies
between zero and $1/6$. The digit therefore stays equal to $x_k$.
The bounds $c<1/3$, $\delta\le1/24$ and $a_i\le1/4$ put all the points
in $[0,1]$. See [Upper](Erdos120/Upper.lean).

**A sufficient condition for $b\ge3$.** Suppose $x\in A$ has, for
each $i<m$, an accepted word $y_i$ agreeing before $i$ and increasing
digit $i$ by $h_i\in\{1,2\}$ modulo $b$. Its suffix is unrestricted.
We realize all $y_i$ simultaneously, and all rows $i\ge m$ display $x$.

For the interpolation step let $B=b^2$. To prescribe $B^L u$ in an
arc of width $w$ modulo $b$ at finitely many distinct positive integer
levels, start with an interval of length $r$ for $u$. It suffices that
$rB^{L_1}\ge b$ and $w_j B^{L_{j+1}-L_j}\ge b$ at consecutive sorted
levels. Indeed, solve the later constraints inside a lift of the first
arc divided by $B^{L_1}$. Then translate by a multiple of $b/B^{L_1}$
into the initial interval. This preserves all constraints since the
ratios are integers. Induct from the empty list, using half-open
intervals throughout. See [Interpolation](Erdos120/Interpolation.lean).

For the center prescribe $B^{N_k}z$ modulo $b$ to be $x_k+f_k$ with
$0\le z<1/3$. Use these intervals.

| Condition | $t$ | $f_k$ for $h_k=1$ | $f_k$ for $h_k=2$ |
| --- | --- | --- | --- |
| A step of 2 just before an observed unit gap | $[14/9,17/9)$ | $[0,1/9)$ | $[4/9,7/9)$ |
| Otherwise | $[4/3,5/3)$ | $[0,1/3)$ | $[2/3,7/9)$ |

There is at most one unit gap. It receives width $1/3$ at its lower
end. Elsewhere $1/9$ suffices for a gap of at least two. The first
constraint fits since $B/3\ge b$. Every entry satisfies $0\le f_k+t-h_k<1$.
For each $i<k<m$, prescribe $B^{N_k-N_i}t$ modulo $b$ in the unit arc
starting at $y_i(k)-B^{N_k}z$. These levels are distinct, so the same
lemma supplies one $t$ in the indicated interval. This realizes the
suffixes. Earlier slots $k<i$ stay fixed because $f_k<7/9$ and the
increment is less than $2/9$. This also covers the infinite tail.
All points are below $1/3+2/9$. See [Mixed](Erdos120/Mixed.lean).

**Counting.** An avoiding set lacks this sufficient condition. At
the root of its prefix tree let $u$ denote the number of occupied
digits whose next two cyclic successors are both empty, and $s$ the
number of other occupied digits. The $u$ pairs of holes are disjoint,
so $s+3u\le b$. Each of the $s$ subtrees lacks the same condition on
its suffixes, since a successful suffix could use an occupied successor
to obtain the missing first step. At length zero the empty word alone
would satisfy the condition. Induction thus bounds the size at length
$m+1$ by

$$
u b^m+s F_m\le b F_m+u(b\bmod 3)^m
\le b F_m+\lfloor b/3\rfloor(b\bmod3)^m=F_{m+1}.
$$

See [Tree](Erdos120/Tree.lean).

**Sharpness.** Split the digits into consecutive triples starting at zero
and a remainder of size $b\bmod3$. Accept precisely when the first digit
outside the remainder exists and starts a triple. The size satisfies
$L_0=0$ and $L_{m+1}=\lfloor b/3\rfloor b^m+(b\bmod3)L_m$, hence $L_m=F_m$.
From any accepted center translate at that first digit. The floor increases
by one or two, remaining in the same triple. Its quotient upon division
by $b$ stays fixed, so all earlier floors are unchanged. The translated word
is rejected. This argument uses just strict increase for the level spacing.
See [Extremal](Erdos120/Extremal.lean).

## Scope and checks

- [Contrastes120](Contrastes120.lean) proves the small-scale assertion,
  tests zero levels and negative multipliers, and checks the boundaries
  of two failed extensions.
- [Collision](Erdos120/Collision.lean) exhibits a failure of prescribing
  rows from one center word when level differences repeat. Other centers
  in that example admit copies.
- [NormalizedCounterexample](Erdos120/NormalizedCounterexample.lean)
  gives a compact set of measure $133/256$ avoiding the normalized
  binary example $N_i=2^i$. A multiplier of $1/2$ works there.
- [Research log](RESEARCH.md) gives the literature, first attempts and
  remaining issues. The phase interpolation is related to work by
  [Hare and Ramsey](https://doi.org/10.4064/cm130-1-4). Priority for the
  precise finite threshold is unestablished.

## Reproduce

With Elan, Git and Python 3.10 or later, run from the project root

```sh
lake exe cache get
lake build
lake env leanchecker --fresh Erdos120
lake env leanchecker Revision120
lake env leanchecker Contrastes120
python3 experiments/phase_words.py
python3 experiments/two_digits.py
```

The build prints the axiom dependencies. The first Python script tests
the single-increment construction. The second eliminates the real variables
by rational inequalities for $m=2$, $N_i=2^i$ in bases two through five.
Both use only the standard library.

The independent C++17 check also enumerates all $2^{27}$ masks for
three ternary observations in each of three level configurations.
Run it with GCC from the project root.

```sh
g++ -O2 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all -std=c++17 experiments/masks.cpp -o masks_checked
./masks_checked
```

The `missing` column counts failed row prescriptions with a fixed tail.
Only the distinct-difference examples with $b\ge3$ require this count
to vanish. In all three ternary runs the observed maximum is nine.

AI-assisted research and formalization with Devin. Independent AI review
contributed the compact example, the threshold proposal, the literal
translation and scope checks. External mathematical review is welcome.
