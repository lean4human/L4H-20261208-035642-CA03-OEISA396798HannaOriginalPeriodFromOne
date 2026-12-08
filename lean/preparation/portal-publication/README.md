# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s original modulo 8 conjecture for OEIS A396798 from n = 1

## Original statement

    Let $A(X)$ be the unique ordinary formal power series in $\mathbb Z[[X]]$ with $A(0)=0$ satisfying
    $$A=X+A^{\circ 4}\cdot A^{\circ 5}.$$
    For each $n\ge 1$, write $a(n)=[X^n]A$. Do the residues $a(1),a(2),a(3),\ldots$ modulo $8$ repeat the block $1,1,5,5$ from $n=1$? Thus for every $n\ge 1$ the proposed residue is $1$ if $(n-1)\bmod 4$ is $0$ or $1$, and $5$ if it is $2$ or $3$.

## Source or original work

    Paul D. Hanna, OEIS A396798 (2026). OEIS A396798, revision #3 (16 June 2026), COMMENTS, first conjecture. Revision #13 records the change from n ≥ 1 to n ≥ 2. The defining series and composition convention are in %F and (1.a).

## Definitions and assumptions

    The series is formal and its coefficients are integers. The index $n$ ranges over the positive integers. Define $A^{\circ 0}=X$ and $A^{\circ(k+1)}=A^{\circ k}\circ A$ for every integer $k\ge 0$. The dot denotes the ordinary Cauchy product of series.
